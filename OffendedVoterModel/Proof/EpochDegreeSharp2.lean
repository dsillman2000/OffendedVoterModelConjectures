module

public import OffendedVoterModel.Proof.EpochDegreeDuhamelBound

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Sharpened L8 `μ φ` bound and stopped epoch drift control via Duhamel `W` bound

Replaces the coarse `ℓ¹–ℓ∞` bound on `W_v = (E_A φ)_v` in `EpochDegreeSharp.lean` with the
Duhamel bound `abs_Wcoord_le_duhamel` and uses the coordinatewise `μ φ` martingale bound `tμc`,
assembling the sharpened `StoppedEpochDriftControl` whose `Δd` closes the Gronwall.
-/

private lemma eps_le_edgeDensity_of_not_sparse_sharp2 {N : ℕ} {ε : ℝ} {s : State N}
    (hN : 2 ≤ N) (hns : ¬ Sparse N ε s) :
    ε ≤ edgeDensity N s := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hns
  unfold edgeDensity
  exact (le_div_iff₀ hCpos).mpr hge

private lemma edgeDensity_le_one_sharp2 {N : ℕ} (s : State N) :
    edgeDensity N s ≤ 1 := by
  unfold edgeDensity
  by_cases hC : Nat.choose N 2 = 0
  · simp [hC]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC))]
    have hcard : s.edges.card ≤ Nat.choose N 2 := by
      have h1 : s.edges.card = s.toSimpleGraph.edgeFinset.card := by
        congr 1
        ext e
        refine Sym2.ind (fun u v => ?_) e
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rfl
      rw [h1]
      simpa using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := s.toSimpleGraph))
    exact_mod_cast hcard

private lemma not_stop_earlier_of_not_stop {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {n : ℕ} (hn : n ≤ L)
    (hns : ¬ bootstrapStop q ε η γ γt N (ω ⟨n, by omega⟩)) :
    ∀ k : ℕ, (hkn : k ≤ n) → ¬ bootstrapStop q ε η γ γt N (ω ⟨k, by omega⟩) := by
  intro k hkn hstopk
  have hstay : ∀ m : ℕ, k ≤ m → (hmL : m ≤ L) → ω ⟨m, by omega⟩ = ω ⟨k, by omega⟩ := by
    intro m hkm hmL
    induction m with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ m ih =>
      by_cases hkm' : k = m + 1
      · subst hkm'; rfl
      · have hkm'' : k ≤ m := by omega
        have heq := ih hkm'' (by omega)
        have hstep := pathPMF_step_mem_support
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) hsupp ⟨m, by omega⟩
        have hcast : (⟨m, by omega⟩ : Fin L).castSucc = ⟨m, by omega⟩ := rfl
        have hsucc : (⟨m, by omega⟩ : Fin L).succ = ⟨m + 1, by omega⟩ := rfl
        rw [hcast, hsucc, heq] at hstep
        rw [stoppedStep_of_stop q hq0 hq1 hstopk, PMF.mem_support_pure_iff] at hstep
        exact hstep
  have heq := hstay n hkn hn
  rw [heq] at hns
  exact hns hstopk

private lemma sum_pow_le_inv_sharp2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ k : Fin m, r ^ k.1) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k) m, geom_sum_eq (ne_of_lt hr1)]
  rw [show (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) by
    field_simp [h1r.ne', sub_ne_zero.mpr (ne_of_lt hr1)]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 m]) h1r.le

private lemma sum_gated_inv_discCard_Wcoord_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η) / 16) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (ω : Fin (L + 1) → State N) (v : Fin N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η))
    {δμ : ℝ} (hδμ : δμ ≤ η * (1 - η) / 16)
    (hμstab : ∀ k : Fin (L + 1), |stateMeanSpin (ω k) - stateMeanSpin s0| ≤ δμ)
    {tW : ℝ} (htW0 : 0 ≤ tW)
    (hMW : ∀ u : Fin N, ∀ n : ℕ, (hn : n ≤ L) → |∑ k : Fin n,
        (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
          (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
           else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) u)| ≤ tW) :
    (∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
        else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) v|)
      ≤ 32 * (2 + γt) / (ε * q * η * (1 - η))
        + 32 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
            (ε * (N : ℝ) * η * (1 - η))
        + 512 * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
        + 8 * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hηprod : 0 < η * (1 - η) := mul_pos hη0 h1η
  have hγ_le : γ ≤ η * (1 - η) := by linarith
  -- Check if any step is non-stopped; if all are stopped, LHS = 0 ≤ RHS.
  by_cases hstop0 : bootstrapStop q ε η γ γt N (ω 0)
  · have hall : ∀ n : Fin L, bootstrapStop q ε η γ γt N (ω n.castSucc) := by
      intro n
      by_contra hns
      have h0 := not_stop_earlier_of_not_stop hq0 hq1 s0 ω hsupp (by omega : n.1 ≤ L) hns 0
        (Nat.zero_le _)
      exact h0 hstop0
    have hzero : (∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
        else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) v|) = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      simp [hall n]
    rw [hzero]
    positivity
  -- Now `¬ bootstrapStop ... (ω 0)` holds, so `ω 0 = s0` is a good graph.
  have hω0 : ω 0 = s0 := OffendedVoterModel.Foundations.Probability.pathPMF_support_zero _ L s0 hsupp
  have hgood0 : GoodGraph N γ γt (ω 0) :=
    not_not.mp fun h => hstop0 (Or.inr (Or.inr (Or.inr h)))
  have hW0_le : |Wcoord (ω 0) v| ≤ 2 * (2 + γt) * (N : ℝ) := by
    have hphi_norm : ‖statePhiVec (ω 0)‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      intro j
      simpa [Real.norm_eq_abs] using abs_statePhiVec_le (ω 0) hNpos_nat j
    have hmul := abs_mulVec_adjPerturb_le hgood0 v (statePhiVec (ω 0))
    have hp0_le : edgeDensity N (ω 0) ≤ 1 := edgeDensity_le_one_sharp2 (ω 0)
    have hp0_nn : 0 ≤ edgeDensity N (ω 0) := by unfold edgeDensity; positivity
    calc |Wcoord (ω 0) v|
        = |((adjPerturb (ω 0)) *ᵥ statePhiVec (ω 0)) v| := rfl
      _ ≤ (2 + γt) * edgeDensity N (ω 0) * (N : ℝ) * ‖statePhiVec (ω 0)‖ := hmul
      _ ≤ (2 + γt) * 1 * (N : ℝ) * 2 := by gcongr
      _ = 2 * (2 + γt) * (N : ℝ) := by ring
  -- Bounds on `lam0 = lambdaRate0 q s0` and `ρ = 1 - lam0 / 4`.
  have hA_ge : 2 * η * (1 - η) ≤ 1 - (stateMeanSpin s0) ^ 2 := by
    have hsq : (stateMeanSpin s0) ^ 2 = |stateMeanSpin s0| ^ 2 := (sq_abs _).symm
    rw [hsq]
    have h1 : 2 * η * (1 - η) ≤ 1 - |stateMeanSpin s0| := by linarith
    have h2 : 1 ≤ 1 + |stateMeanSpin s0| := by linarith [abs_nonneg (stateMeanSpin s0)]
    calc 2 * η * (1 - η)
        = (2 * η * (1 - η)) * 1 := by ring
      _ ≤ (1 - |stateMeanSpin s0|) * (1 + |stateMeanSpin s0|) :=
          mul_le_mul h1 h2 zero_le_one (by linarith)
      _ = 1 - |stateMeanSpin s0| ^ 2 := by ring
  have hA_pos : 0 < 1 - (stateMeanSpin s0) ^ 2 := lt_of_lt_of_le (by positivity) hA_ge
  have hA_le1 : 1 - (stateMeanSpin s0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (stateMeanSpin s0)]
  have hNA_ge : 2 ≤ (N : ℝ) * (1 - (stateMeanSpin s0) ^ 2) := by
    have h1 : (1 / (η * (1 - η))) * (2 * η * (1 - η)) ≤
        (N : ℝ) * (1 - (stateMeanSpin s0) ^ 2) :=
      mul_le_mul hNbig hA_ge (by positivity) hNpos.le
    have h2 : (1 / (η * (1 - η))) * (2 * η * (1 - η)) = 2 := by
      field_simp [hηprod.ne']
    linarith
  set lam0 : ℝ := lambdaRate0 q s0
  have hlam0_pos : 0 < lam0 := by dsimp only [lam0, lambdaRate0]; positivity
  have hlam0_le_q : lam0 ≤ q := by
    dsimp only [lam0, lambdaRate0]
    calc 2 * q / ((N : ℝ) * (1 - (stateMeanSpin s0) ^ 2))
        ≤ 2 * q / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hNA_ge
      _ = q := by ring
  have hlam0_lt1 : lam0 < 1 := lt_of_le_of_lt hlam0_le_q hq1lt
  set ρ : ℝ := 1 - lam0 / 4
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hsumρ : (∑ n : Fin L, ρ ^ n.1) ≤ 2 * (N : ℝ) / q := by
    have h1 := sum_pow_le_inv_sharp2 hρ0 hρ1 L
    have h1ρ : 1 - ρ = lam0 / 4 := by dsimp only [ρ]; ring
    rw [h1ρ] at h1
    have h2 : 1 / (lam0 / 4) ≤ 2 * (N : ℝ) / q := by
      dsimp only [lam0, lambdaRate0]
      rw [show 1 / (2 * q / ((N : ℝ) * (1 - (stateMeanSpin s0) ^ 2)) / 4) =
          2 * (N : ℝ) * (1 - (stateMeanSpin s0) ^ 2) / q by
        field_simp [hq.ne', hNpos.ne', hA_pos.ne']
        ring]
      apply div_le_div_of_nonneg_right _ hq.le
      nlinarith
    exact le_trans h1 h2
  set Cconst : ℝ :=
    8 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (N : ℝ)
      + 128 * (1 + γt) / q
      + 2 * tW
  have hCconst_nn : 0 ≤ Cconst := by dsimp only [Cconst]; positivity
  -- Pointwise bound on each summand.
  have hterm : ∀ n : Fin L,
      (if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
       else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) v|) ≤
      (4 / (ε * (N : ℝ) ^ 2 * η * (1 - η))) * (2 * ρ ^ n.1 * (2 * (2 + γt) * (N : ℝ)) + Cconst) := by
    intro n
    by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
    · simp only [hs, ↓reduceIte]
      have hρn : 0 ≤ ρ ^ n.1 := pow_nonneg hρ0 n.1
      positivity
    · simp only [hs, ↓reduceIte]
      have hnotSparse : ¬ Sparse N ε (ω n.castSucc) := fun h => hs (Or.inr (Or.inl h))
      have hnotNear : ¬ NearBoundary N η (ω n.castSucc) := fun h => hs (Or.inr (Or.inr (Or.inl h)))
      have hgood : GoodGraph N γ γt (ω n.castSucc) :=
        not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
      have hp_ge : ε ≤ edgeDensity N (ω n.castSucc) :=
        eps_le_edgeDensity_of_not_sparse_sharp2 hN hnotSparse
      have hd_ge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
          edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
        discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ_le hN hNbig
      have hd_ge_eps : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
          ((ω n.castSucc).discordantEdges.card : ℝ) := by
        have : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
            edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by gcongr
        linarith
      have hd_pos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) :=
        lt_of_lt_of_le (by positivity) hd_ge_eps
      have hinv : 1 / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
          4 / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
        rw [div_le_div_iff₀ hd_pos (by positivity)]
        linarith
      have hact : ∀ k : Fin n.1, ¬ bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) :=
        fun k => not_stop_earlier_of_not_stop hq0 hq1 s0 ω hsupp (by omega : n.1 ≤ L) hs k.1
          (by omega)
      have hW_n := abs_Wcoord_le_duhamel hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig
        s0 ω hsupp v n.1 (by omega) hμ0 hδμ hact
        (fun k => hμstab ⟨k.1, by omega⟩) htW0
        (fun m => hMW v m.1 (by omega))
      have hp0_le1 : edgeDensity N s0 ≤ 1 := edgeDensity_le_one_sharp2 s0
      have hW_le : |Wcoord (ω n.castSucc) v| ≤
          2 * ρ ^ n.1 * (2 * (2 + γt) * (N : ℝ)) + Cconst := by
        have hfin : (⟨n.1, by omega⟩ : Fin (L + 1)) = n.castSucc := rfl
        rw [hfin] at hW_n
        have h1 : 2 * ρ ^ n.1 * |Wcoord (ω 0) v| ≤ 2 * ρ ^ n.1 * (2 * (2 + γt) * (N : ℝ)) := by
          have hρn : 0 ≤ ρ ^ n.1 := pow_nonneg hρ0 n.1
          gcongr
        have h2 : 8 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) *
              edgeDensity N s0 * (N : ℝ) ≤
            8 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (N : ℝ) := by
          have hfac : 0 ≤ 8 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) := by
            positivity
          calc 8 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) *
                edgeDensity N s0 * (N : ℝ)
              ≤ 8 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * 1 * (N : ℝ) := by
                gcongr
            _ = 8 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (N : ℝ) := by ring
        dsimp only [Cconst, ρ, lam0] at h1 ⊢
        linarith
      exact mul_le_mul hinv hW_le (abs_nonneg _) (by positivity)
  calc (∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
        else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) v|)
      ≤ ∑ n : Fin L,
          (4 / (ε * (N : ℝ) ^ 2 * η * (1 - η))) *
            (2 * ρ ^ n.1 * (2 * (2 + γt) * (N : ℝ)) + Cconst) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = (4 / (ε * (N : ℝ) ^ 2 * η * (1 - η))) *
          ((4 * (2 + γt) * (N : ℝ)) * (∑ n : Fin L, ρ ^ n.1) + (L : ℝ) * Cconst) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        congr 1
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ ≤ (4 / (ε * (N : ℝ) ^ 2 * η * (1 - η))) *
          ((4 * (2 + γt) * (N : ℝ)) * (2 * (N : ℝ) / q) + (L : ℝ) * Cconst) := by
        gcongr
    _ = 32 * (2 + γt) / (ε * q * η * (1 - η))
          + 32 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
              (ε * (N : ℝ) * η * (1 - η))
          + 512 * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
          + 8 * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
        dsimp only [Cconst]
        field_simp [hε0.ne', hNpos.ne', hη0.ne', h1η.ne', hq.ne']
        ring

/-- **Coordinatewise μφ term with the Duhamel `W` bound.** Variant of
`abs_sum_gated_muPhi_le_sharp` using the coordinatewise μφ martingale bound `tμc` and the
Duhamel `W_v` bound. -/
theorem abs_sum_gated_muPhi_sharp2 {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η) / 16) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (ω : Fin (L + 1) → State N) (i : Fin N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {tμc : ℝ}
    (hMμc : |(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N)
        (fun s t' => incMuPhi q i s t') (ω n.castSucc) (ω n.succ)) 0 0| ≤ tμc)
    (hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η))
    {δμ : ℝ} (hδμ : δμ ≤ η * (1 - η) / 16)
    (hμstab : ∀ k : Fin (L + 1), |stateMeanSpin (ω k) - stateMeanSpin s0| ≤ δμ)
    {tW : ℝ} (htW0 : 0 ≤ tW)
    (hMW : ∀ v : Fin N, ∀ n : ℕ, (hn : n ≤ L) → |∑ k : Fin n,
        (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
          (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
           else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)| ≤ tW) :
    (N : ℝ) * |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
          (stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)|
      ≤ 4 * (1 - q) / q + (1 - q) / q * tμc
        + 4 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
            (ε * (N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
        + 256 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
        + 4 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1lt
  have hγ_le : γ ≤ η * (1 - η) := by linarith
  set cμ : ℝ := (1 - q) / (q * (N : ℝ)) with hcμ_def
  have hcμ_pos : 0 < cμ := by positivity
  -- Step 1: exact telescoping identity.
  rw [sum_muPhi_drift_eq q hq0 hq1 hq.ne' s0 ω hNpos_nat i hsupp]
  rw [abs_mul, abs_of_pos hcμ_pos, ← mul_assoc]
  have hNcμ : (N : ℝ) * cμ = (1 - q) / q := by
    rw [hcμ_def]
    field_simp [hNpos.ne', hq.ne']
  rw [hNcμ]
  set E_i : ℝ :=
    stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
      stateMeanSpin (ω 0) * statePhiVec (ω 0) i
  set Mvec : Fin N → ℝ := fun j =>
    ∑ n : Fin L,
      ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) j -
          stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) j) -
        OffendedVoterModel.Foundations.Probability.expect
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
          (fun t => stateMeanSpin t * statePhiVec t j -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) j))
  set R_i : ℝ :=
    ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
        (stateMeanSpin (ω n.castSucc) *
          (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
             (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)
  set Q_i : ℝ :=
    ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
        (discDeg (ω n.castSucc) i -
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))
  have htri : |-E_i + Mvec i - (q / 2) * R_i + Q_i| ≤
      |E_i| + |Mvec i| + (q / 2) * |R_i| + |Q_i| := by
    have h1 := abs_add_le (-E_i + Mvec i - (q / 2) * R_i) Q_i
    have h2 := abs_sub (-E_i + Mvec i) ((q / 2) * R_i)
    have h3 := abs_add_le (-E_i) (Mvec i)
    rw [abs_neg] at h3
    rw [abs_mul, abs_of_pos (by positivity : 0 < q / 2)] at h2
    linarith
  -- Step 2: endpoint bound `|E_i| ≤ 4`.
  have hE : |E_i| ≤ 4 := abs_muPhi_sub_le hNpos_nat (ω 0) (ω (Fin.last L)) i
  -- Step 3: coordinatewise martingale bound `|Mvec i| ≤ tμc`.
  have hMvec_eq : Mvec = ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else incMuPhiVec q (ω n.castSucc) (ω n.succ) :=
    sum_incMuPhiVec_eq_stopped q hq0 hq1 s0 ω hsupp
  have hMi : |Mvec i| ≤ tμc := by
    have hMi_eq : Mvec i = (∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N)
        (fun s t' => incMuPhi q i s t') (ω n.castSucc) (ω n.succ)) 0 0 := by
      rw [hMvec_eq]
      simp only [stoppedIncrement, Finset.sum_apply, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc) <;> simp [hs, incMuPhiVec]
    rw [hMi_eq]
    exact hMμc
  -- Step 4: `R_i` bound via `ΔL φ = E_D φ - W` and Duhamel bound on `W`.
  have hRi : |R_i| ≤
      (L : ℝ) * (8 * γt / ((N : ℝ) * η * (1 - η)))
      + 32 * (2 + γt) / (ε * q * η * (1 - η))
      + 32 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
          (ε * (N : ℝ) * η * (1 - η))
      + 512 * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
      + 8 * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
    have hWsum := sum_gated_inv_discCard_Wcoord_le hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0 hγ
      hNbig s0 ω i hsupp hμ0 hδμ hμstab htW0 hMW
    have hpt : ∀ n : Fin L,
        |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
         else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
           (stateMeanSpin (ω n.castSucc) *
             (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)| ≤
        (8 * γt / ((N : ℝ) * η * (1 - η))) +
        (if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
         else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) i|) := by
      intro n
      by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
      · simp only [hs, ↓reduceIte, abs_zero, add_zero]
        positivity
      · simp only [hs, ↓reduceIte]
        have hnotSparse : ¬ Sparse N ε (ω n.castSucc) := fun h => hs (Or.inr (Or.inl h))
        have hnotNear : ¬ NearBoundary N η (ω n.castSucc) := fun h => hs (Or.inr (Or.inr (Or.inl h)))
        have hgood : GoodGraph N γ γt (ω n.castSucc) :=
          not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
        have hp_ge : ε ≤ edgeDensity N (ω n.castSucc) :=
          eps_le_edgeDensity_of_not_sparse_sharp2 hN hnotSparse
        have hp_pos : 0 < edgeDensity N (ω n.castSucc) := lt_of_lt_of_le hε0 hp_ge
        have hd_ge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
            edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
          discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ_le hN hNbig
        have hd_pos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hd_ge
        have hinv : 1 / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
            4 / (edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η)) := by
          rw [div_le_div_iff₀ hd_pos (by positivity)]
          linarith
        have hμ : |stateMeanSpin (ω n.castSucc)| ≤ 1 :=
          abs_stateMeanSpin_le (ω n.castSucc) hNpos_nat
        have hΔL : (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
              (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i =
            (((ω n.castSucc).toSimpleGraph.degree i : ℝ) -
              edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1)) * statePhiVec (ω n.castSucc) i -
            Wcoord (ω n.castSucc) i := by
          rw [deltaL_eq_diagonal_sub_adjPerturb (ω n.castSucc), Matrix.sub_mulVec, Pi.sub_apply,
            Matrix.mulVec_diagonal]
          rfl
        have hED : |(((ω n.castSucc).toSimpleGraph.degree i : ℝ) -
              edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1)) * statePhiVec (ω n.castSucc) i| ≤
            2 * γt * edgeDensity N (ω n.castSucc) * (N : ℝ) := by
          rw [abs_mul]
          have hdeg := hgood.degree_bound i
          have hphi := abs_statePhiVec_le (ω n.castSucc) hNpos_nat i
          calc |((ω n.castSucc).toSimpleGraph.degree i : ℝ) -
                  edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1)| * |statePhiVec (ω n.castSucc) i|
              ≤ (γt * edgeDensity N (ω n.castSucc) * (N : ℝ)) * 2 :=
                mul_le_mul hdeg hphi (abs_nonneg _) (le_trans (abs_nonneg _) hdeg)
            _ = 2 * γt * edgeDensity N (ω n.castSucc) * (N : ℝ) := by ring
        rw [hΔL, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hd_pos)]
        have htri_n := abs_sub
          ((((ω n.castSucc).toSimpleGraph.degree i : ℝ) -
            edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1)) * statePhiVec (ω n.castSucc) i)
          (Wcoord (ω n.castSucc) i)
        have h1 : (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (|stateMeanSpin (ω n.castSucc)| *
              |(((ω n.castSucc).toSimpleGraph.degree i : ℝ) -
                edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1)) * statePhiVec (ω n.castSucc) i -
                Wcoord (ω n.castSucc) i|) ≤
            (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (2 * γt * edgeDensity N (ω n.castSucc) * (N : ℝ) + |Wcoord (ω n.castSucc) i|) := by
          refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hd_pos).le
          calc |stateMeanSpin (ω n.castSucc)| * _
              ≤ 1 * _ := mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
            _ = _ := one_mul _
            _ ≤ 2 * γt * edgeDensity N (ω n.castSucc) * (N : ℝ) + |Wcoord (ω n.castSucc) i| := by
                linarith
        have h2 : (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (2 * γt * edgeDensity N (ω n.castSucc) * (N : ℝ)) ≤
            8 * γt / ((N : ℝ) * η * (1 - η)) := by
          calc (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                (2 * γt * edgeDensity N (ω n.castSucc) * (N : ℝ))
              ≤ (4 / (edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η))) *
                  (2 * γt * edgeDensity N (ω n.castSucc) * (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = 8 * γt / ((N : ℝ) * η * (1 - η)) := by
                field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
                ring
        linarith
    calc |R_i|
        ≤ ∑ n : Fin L,
            |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
             else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
               (stateMeanSpin (ω n.castSucc) *
                 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n : Fin L,
            ((8 * γt / ((N : ℝ) * η * (1 - η))) +
              (if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
               else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) i|)) :=
          Finset.sum_le_sum fun n _ => hpt n
      _ = (L : ℝ) * (8 * γt / ((N : ℝ) * η * (1 - η))) +
            (∑ n : Fin L,
              if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
              else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) i|) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  -- Step 5: `Q_i` bound (identical to `abs_sum_gated_muPhi_le_sharp`).
  have hQi : |Q_i| ≤ (L : ℝ) *
      (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2) := by
    have hterm : ∀ n : Fin L,
        |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
         else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
           (discDeg (ω n.castSucc) i -
             (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))| ≤
          8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2 := by
      intro n
      by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
      · simp only [hs, ↓reduceIte, abs_zero]
        positivity
      · simp only [hs, ↓reduceIte]
        have hnotSparse : ¬ Sparse N ε (ω n.castSucc) := fun h => hs (Or.inr (Or.inl h))
        have hnotNear : ¬ NearBoundary N η (ω n.castSucc) := fun h => hs (Or.inr (Or.inr (Or.inl h)))
        have hgood : GoodGraph N γ γt (ω n.castSucc) :=
          not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
        have hp_ge : ε ≤ edgeDensity N (ω n.castSucc) :=
          eps_le_edgeDensity_of_not_sparse_sharp2 hN hnotSparse
        have hp_pos : 0 < edgeDensity N (ω n.castSucc) := lt_of_lt_of_le hε0 hp_ge
        have hd_ge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
            edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
          discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ_le hN hNbig
        have hd_ge_eps : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
            ((ω n.castSucc).discordantEdges.card : ℝ) := by
          have : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
              edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by gcongr
          linarith
        have hd_pos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hd_ge_eps
        have hdrift := abs_muPhi_drift_le hNpos_nat hgood hp_pos.le hγt0 hq0 i
        have h1 : 2 * q * (1 + γt) / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
            8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) := by
          have hinv : 1 / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
              4 / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
            rw [div_le_div_iff₀ hd_pos (by positivity)]
            linarith
          calc 2 * q * (1 + γt) / ((ω n.castSucc).discordantEdges.card : ℝ)
              = 2 * q * (1 + γt) * (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) := by ring
            _ ≤ 2 * q * (1 + γt) * (4 / (ε * (N : ℝ) ^ 2 * η * (1 - η))) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) := by ring
        linarith
    calc |Q_i|
        ≤ ∑ n : Fin L,
            |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
             else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
               (discDeg (ω n.castSucc) i -
                 (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin L,
            (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = (L : ℝ) *
            (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ]
          ring
  -- Step 6: combine all four bounds.
  have h1q_div_q : 0 < (1 - q) / q := by positivity
  have hE_s : ((1 - q) / q) * |E_i| ≤ 4 * (1 - q) / q := by
    calc ((1 - q) / q) * |E_i|
        ≤ ((1 - q) / q) * 4 := mul_le_mul_of_nonneg_left hE h1q_div_q.le
      _ = 4 * (1 - q) / q := by ring
  have hM_s : ((1 - q) / q) * |Mvec i| ≤ (1 - q) / q * tμc :=
    mul_le_mul_of_nonneg_left hMi h1q_div_q.le
  have hR_s : ((1 - q) / q) * ((q / 2) * |R_i|) ≤
      4 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
      + 16 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
          (ε * (N : ℝ) * η * (1 - η))
      + 16 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
      + 256 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
      + 4 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
    have hcoeff : ((1 - q) / q) * (q / 2) = (1 - q) / 2 := by
      field_simp [hq.ne']
    rw [← mul_assoc, hcoeff]
    calc ((1 - q) / 2) * |R_i|
        ≤ ((1 - q) / 2) *
            ((L : ℝ) * (8 * γt / ((N : ℝ) * η * (1 - η)))
            + 32 * (2 + γt) / (ε * q * η * (1 - η))
            + 32 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
                (ε * (N : ℝ) * η * (1 - η))
            + 512 * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
            + 8 * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))) :=
          mul_le_mul_of_nonneg_left hRi (by positivity)
      _ = _ := by ring
  have hQ_s : ((1 - q) / q) * |Q_i| ≤
      8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2) +
        4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
    calc ((1 - q) / q) * |Q_i|
        ≤ ((1 - q) / q) * ((L : ℝ) *
            (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hQi h1q_div_q.le
      _ = 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2) +
            4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
          field_simp [hq.ne', hNpos.ne', hε0.ne', hη0.ne', h1η.ne']
  calc ((1 - q) / q) * |-E_i + Mvec i - (q / 2) * R_i + Q_i|
      ≤ ((1 - q) / q) * (|E_i| + |Mvec i| + (q / 2) * |R_i| + |Q_i|) :=
        mul_le_mul_of_nonneg_left htri h1q_div_q.le
    _ = ((1 - q) / q) * |E_i| + ((1 - q) / q) * |Mvec i|
          + ((1 - q) / q) * ((q / 2) * |R_i|) + ((1 - q) / q) * |Q_i| := by ring
    _ ≤ _ := by linarith

private lemma adjPerturb_mulVec_onesVec_eq_deg_sub {N : ℕ} (s : State N) (v : Fin N) :
    ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) v =
      (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1) := by
  have hrow : (∑ j : Fin N, adjMatrix s v j) = (s.toSimpleGraph.degree v : ℝ) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold adjMatrix
    rw [Finset.sum_boole]
    exact_mod_cast congrArg Finset.card
      (show Finset.univ.filter (fun j : Fin N => s(v, j) ∈ s.edges) =
          s.toSimpleGraph.neighborFinset v by
        ext j
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        simp [State.toSimpleGraph])
  simp only [Matrix.mulVec, dotProduct, OffendedVoterModel.Proof.SpinProduct.onesVec, mul_one,
    adjPerturb, onesMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow]
  simp

private lemma adjPerturb_symm_sharp2 {N : ℕ} (s : State N) (i j : Fin N) :
    adjPerturb s i j = adjPerturb s j i := by
  simp only [adjPerturb, adjMatrix, onesMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Sym2.eq_swap, eq_comm]

private lemma onesVec_dot_adjPerturb_onesVec_sharp2 {N : ℕ} (hN : 2 ≤ N) (s : State N) :
    OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
      ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) = 0 := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
  have hchoose : (Nat.choose N 2 : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    have hnat : Nat.choose N 2 * 2 = N * (N - 1) := Nat.choose_two_right N ▸
      Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd
    have hcast : ((Nat.choose N 2 * 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hcast
    exact hcast
  have hsumA : (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) = 2 * (s.edges.card : ℝ) := by
    have h1 : ∀ i j : Fin N,
        adjMatrix s i j = ∑ e ∈ s.edges, (if s(i, j) = e then (1 : ℝ) else 0) := by
      intro i j
      unfold adjMatrix
      rw [Finset.sum_ite_eq]
    simp_rw [h1]
    trans ∑ e ∈ s.edges, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)
    · calc ∑ i : Fin N, ∑ j : Fin N, ∑ e ∈ s.edges, (if s(i, j) = e then (1 : ℝ) else 0)
          = ∑ i : Fin N, ∑ e ∈ s.edges, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e ∈ s.edges, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
              Finset.sum_comm
    · have h2 : ∀ e ∈ s.edges,
          (∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)) = 2 := by
        intro e he
        have hnd := s.loopless e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
          have hsplit : ∀ i j : Fin N,
              (if s(i, j) = s(a, b) then (1 : ℝ) else 0) =
                (if i = a ∧ j = b then (1 : ℝ) else 0) +
                  (if i = b ∧ j = a then (1 : ℝ) else 0) := by
            intro i j
            simp only [Sym2.eq_iff]
            by_cases h1 : i = a ∧ j = b
            · simp [h1, hab]
            · by_cases h2 : i = b ∧ j = a
              · simp [h2, hab.symm]
              · simp [h1, h2]
          simp_rw [hsplit, Finset.sum_add_distrib]
          simp [ite_and]
          norm_num
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      ring
  have hsumJI : (∑ i : Fin N, ∑ j : Fin N, (onesMatrix N - 1 : Matrix (Fin N) (Fin N) ℝ) i j) =
      (N : ℝ) * ((N : ℝ) - 1) := by
    have hrow : ∀ i : Fin N,
        (∑ j : Fin N, (onesMatrix N - 1 : Matrix (Fin N) (Fin N) ℝ) i j) = (N : ℝ) - 1 := by
      intro i
      simp [onesMatrix, Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib]
    simp_rw [hrow]
    simp [Finset.sum_const, Finset.card_univ]
    ring
  have hexp :
      OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
        ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) =
      (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) -
        edgeDensity N s *
          (∑ i : Fin N, ∑ j : Fin N, (onesMatrix N - 1 : Matrix (Fin N) (Fin N) ℝ) i j) := by
    simp only [dotProduct, Matrix.mulVec, OffendedVoterModel.Proof.SpinProduct.onesVec, one_mul, mul_one,
      adjPerturb, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hexp, hsumA, hsumJI]
  unfold edgeDensity
  field_simp [hCpos.ne']
  linear_combination (s.edges.card : ℝ) * hchoose

private lemma globalEA_eq_phi_form_sharp2 {N : ℕ} (hN : 2 ≤ N) (s : State N) :
    -((OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
        ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N)) -
      (spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s))) =
      (statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)) +
        2 * stateMeanSpin s *
          (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)) := by
  have h11 : OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
      ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) = 0 :=
    onesVec_dot_adjPerturb_onesVec_sharp2 hN s
  rw [h11, zero_sub, neg_neg]
  have hσ : ∀ i : Fin N, spinVec s i = statePhiVec s i + stateMeanSpin s := by
    intro i
    simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
      OffendedVoterModel.Proof.SpinProduct.onesVec]
  have hsym :
      (statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N)) =
      (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)) := by
    simp only [dotProduct, Matrix.mulVec, OffendedVoterModel.Proof.SpinProduct.onesVec, one_mul, mul_one]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [adjPerturb_symm_sharp2 s i j, mul_comm]
  have hexpand :
      spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s) =
        (statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)) +
        stateMeanSpin s *
          (statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N)) +
        stateMeanSpin s *
          (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)) +
        (stateMeanSpin s) ^ 2 *
          (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
            ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N)) := by
    simp only [dotProduct, Matrix.mulVec, OffendedVoterModel.Proof.SpinProduct.onesVec, one_mul, mul_one]
    simp_rw [hσ, Finset.mul_sum]
    have hpt : ∀ i j : Fin N,
        (statePhiVec s i + stateMeanSpin s) * (adjPerturb s i j * (statePhiVec s j + stateMeanSpin s)) =
          statePhiVec s i * (adjPerturb s i j * statePhiVec s j) +
          stateMeanSpin s * (statePhiVec s i * adjPerturb s i j) +
          stateMeanSpin s * (adjPerturb s i j * statePhiVec s j) +
          stateMeanSpin s ^ 2 * adjPerturb s i j := fun i j => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  rw [hexpand, hsym, h11]
  ring

/-- **Sharp gated drift control with the Gronwall-closing `Δd`.** -/
theorem stoppedEpochDriftControl_sharp2 {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η) / 16) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {tφ tμ tμc tW : ℝ}
    (hMφ : ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N)
        (fun s t' => ((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 s t')
        (ω n.castSucc) (ω n.succ)‖ ≤ tφ)
    (hMμ : ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N)
        (fun s t' => ((1 - q) / (q * (N : ℝ))) • rankTwo (incMuPhiVec q s t'))
        (ω n.castSucc) (ω n.succ)‖ ≤ tμ)
    (hMμc : ∀ i : Fin N, |(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N)
        (fun s t' => incMuPhi q i s t') (ω n.castSucc) (ω n.succ)) 0 0| ≤ tμc)
    (hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η))
    {δμ : ℝ} (hδμ : δμ ≤ η * (1 - η) / 16)
    (hμstab : ∀ k : Fin (L + 1), |stateMeanSpin (ω k) - stateMeanSpin s0| ≤ δμ)
    (htW0 : 0 ≤ tW)
    (hMW : ∀ v : Fin N, ∀ n : ℕ, (hn : n ≤ L) → |∑ k : Fin n,
        (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
          (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
           else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)| ≤ tW) :
    StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
      (12 * (1 - q) / q + tφ + 2 * tμ
        + 16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η))
        + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
        + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)))
      (4 * (1 - q) / q + (1 - q) / q * tμc
        + 8 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
        + 32 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
            (ε * (N : ℝ) * η * (1 - η))
        + 32 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
        + 512 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
        + 8 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
        + 16 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η))) ω := by
  have hγ_le : γ ≤ η * (1 - η) := by linarith
  refine ⟨?_, ?_⟩
  · -- Component (1): L7 operator-norm drift bound.
    simpa [epochDrift] using
      norm_sum_epochDrift_le hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγ_le hNbig hγt0 s0 ω hsupp
        hMφ hMμ
  · -- Component (2): L8 uniform degree-drift bound.
    intro v
    have hNpos_nat : 0 < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    have h1q : 0 < 1 - q := sub_pos.mpr hq1lt
    set S : ℝ :=
      ∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
          (stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) v)
    set Ysum : ℝ :=
      ∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          ((1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
              OffendedVoterModel.Proof.SpinProduct.onesVec N) v
            - (1 / 2) * spinVec (ω n.castSucc) v *
                ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v)
    set Gsum : ℝ :=
      ∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / (2 * (N : ℝ) *
            ((ω n.castSucc).discordantEdges.card : ℝ))) *
          ((statePhiVec (ω n.castSucc) ⬝ᵥ
              ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)))
            + 2 * stateMeanSpin (ω n.castSucc) *
              (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))))
    have hZ_eq :
        (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1))) =
        -(N : ℝ) * S + Ysum + Gsum := by
      simp only [S, Ysum, Gsum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
      · simp [hs]
      · simp only [hs, ↓reduceIte]
        rw [discRowSum_decomp (ω n.castSucc) v]
        have hG := globalEA_eq_phi_form_sharp2 hN (ω n.castSucc)
        linear_combination
          ((1 - q) / (2 * (N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) * hG
    rw [hZ_eq]
    have hNS : |-(N : ℝ) * S| ≤
        4 * (1 - q) / q + (1 - q) / q * tμc
          + 4 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
          + 16 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
              (ε * (N : ℝ) * η * (1 - η))
          + 16 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
          + 256 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
          + 4 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))
          + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
          + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hNpos]
      exact abs_sum_gated_muPhi_sharp2 hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig
        s0 ω v hsupp (hMμc v) hμ0 hδμ hμstab htW0 hMW
    -- Bound `|Ysum|` using `Y_v = (1/2)(1 - σ_v μ)(E_D)_{vv} - (1/2) σ_v W_v`.
    have hY : |Ysum| ≤
        4 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
            (ε * (N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
        + 256 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
        + 4 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
      have hWsum := sum_gated_inv_discCard_Wcoord_le hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0 hγ
        hNbig s0 ω v hsupp hμ0 hδμ hμstab htW0 hMW
      have hpt : ∀ n : Fin L,
          |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
           else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
             ((1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
                 OffendedVoterModel.Proof.SpinProduct.onesVec N) v
               - (1 / 2) * spinVec (ω n.castSucc) v *
                   ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v)| ≤
          4 * (1 - q) * γt / ((N : ℝ) * η * (1 - η)) +
          ((1 - q) / 2) *
            (if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
             else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) v|) := by
        intro n
        by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
        · simp only [hs, ↓reduceIte, abs_zero, mul_zero, add_zero]
          positivity
        · simp only [hs, ↓reduceIte]
          have hnotSparse : ¬ Sparse N ε (ω n.castSucc) := fun h => hs (Or.inr (Or.inl h))
          have hnotNear : ¬ NearBoundary N η (ω n.castSucc) := fun h => hs (Or.inr (Or.inr (Or.inl h)))
          have hgood : GoodGraph N γ γt (ω n.castSucc) :=
            not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
          have hp_ge : ε ≤ edgeDensity N (ω n.castSucc) :=
            eps_le_edgeDensity_of_not_sparse_sharp2 hN hnotSparse
          have hp_pos : 0 < edgeDensity N (ω n.castSucc) := lt_of_lt_of_le hε0 hp_ge
          have hd_ge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
              edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
            discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ_le hN hNbig
          have hd_pos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) :=
            lt_of_lt_of_le (by positivity) hd_ge
          have hinv : 1 / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
              4 / (edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η)) := by
            rw [div_le_div_iff₀ hd_pos (by positivity)]
            linarith
          -- Decompose `E_A σ = W + μ (E_A 1)`.
          have hσ_split : spinVec (ω n.castSucc) =
              statePhiVec (ω n.castSucc) +
                stateMeanSpin (ω n.castSucc) • OffendedVoterModel.Proof.SpinProduct.onesVec N := by
            ext j
            simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
              OffendedVoterModel.Proof.SpinProduct.onesVec]
          have hEAσ : ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v =
              Wcoord (ω n.castSucc) v +
                stateMeanSpin (ω n.castSucc) *
                  ((adjPerturb (ω n.castSucc)) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) v := by
            rw [hσ_split, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            rfl
          have hY_eq :
              (1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
                  OffendedVoterModel.Proof.SpinProduct.onesVec N) v
                - (1 / 2) * spinVec (ω n.castSucc) v *
                    ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v =
              (1 / 2) * (1 - spinVec (ω n.castSucc) v * stateMeanSpin (ω n.castSucc)) *
                (((ω n.castSucc).toSimpleGraph.degree v : ℝ) -
                  edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1)) -
              (1 / 2) * spinVec (ω n.castSucc) v * Wcoord (ω n.castSucc) v := by
            rw [hEAσ, adjPerturb_mulVec_onesVec_eq_deg_sub (ω n.castSucc) v]
            ring
          have hσv : |spinVec (ω n.castSucc) v| ≤ 1 := by
            unfold spinVec; split_ifs <;> norm_num
          have hμ : |stateMeanSpin (ω n.castSucc)| ≤ 1 :=
            abs_stateMeanSpin_le (ω n.castSucc) hNpos_nat
          have h1σμ : |1 - spinVec (ω n.castSucc) v * stateMeanSpin (ω n.castSucc)| ≤ 2 := by
            have h1 := abs_sub (1 : ℝ) (spinVec (ω n.castSucc) v * stateMeanSpin (ω n.castSucc))
            rw [abs_one, abs_mul] at h1
            have h2 : |spinVec (ω n.castSucc) v| * |stateMeanSpin (ω n.castSucc)| ≤ 1 := by
              calc |spinVec (ω n.castSucc) v| * |stateMeanSpin (ω n.castSucc)|
                  ≤ 1 * 1 := mul_le_mul hσv hμ (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            linarith
          have hdeg := hgood.degree_bound v
          have hY_abs :
              |(1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
                  OffendedVoterModel.Proof.SpinProduct.onesVec N) v
                - (1 / 2) * spinVec (ω n.castSucc) v *
                    ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v| ≤
              γt * edgeDensity N (ω n.castSucc) * (N : ℝ) +
                (1 / 2) * |Wcoord (ω n.castSucc) v| := by
            rw [hY_eq]
            have htri := abs_sub
              ((1 / 2) * (1 - spinVec (ω n.castSucc) v * stateMeanSpin (ω n.castSucc)) *
                (((ω n.castSucc).toSimpleGraph.degree v : ℝ) -
                  edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1)))
              ((1 / 2) * spinVec (ω n.castSucc) v * Wcoord (ω n.castSucc) v)
            have hA : |(1 / 2) * (1 - spinVec (ω n.castSucc) v * stateMeanSpin (ω n.castSucc)) *
                (((ω n.castSucc).toSimpleGraph.degree v : ℝ) -
                  edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1))| ≤
                γt * edgeDensity N (ω n.castSucc) * (N : ℝ) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              calc (1 / 2) * |1 - spinVec (ω n.castSucc) v * stateMeanSpin (ω n.castSucc)| *
                    |((ω n.castSucc).toSimpleGraph.degree v : ℝ) -
                      edgeDensity N (ω n.castSucc) * ((N : ℝ) - 1)|
                  ≤ (1 / 2) * 2 * (γt * edgeDensity N (ω n.castSucc) * (N : ℝ)) := by
                    have h1 : (1 / 2) * |1 - spinVec (ω n.castSucc) v * stateMeanSpin (ω n.castSucc)| ≤
                        (1 / 2) * 2 := by linarith
                    exact mul_le_mul h1 hdeg (abs_nonneg _) (by norm_num)
                _ = γt * edgeDensity N (ω n.castSucc) * (N : ℝ) := by ring
            have hB : |(1 / 2) * spinVec (ω n.castSucc) v * Wcoord (ω n.castSucc) v| ≤
                (1 / 2) * |Wcoord (ω n.castSucc) v| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              have h1 : (1 / 2) * |spinVec (ω n.castSucc) v| ≤ 1 / 2 := by linarith
              exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            linarith
          rw [abs_mul, abs_of_pos (by positivity : 0 < (1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ))]
          have hfirst : ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (γt * edgeDensity N (ω n.castSucc) * (N : ℝ)) ≤
              4 * (1 - q) * γt / ((N : ℝ) * η * (1 - η)) := by
            calc ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                  (γt * edgeDensity N (ω n.castSucc) * (N : ℝ))
                = (1 - q) * ((1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                    (γt * edgeDensity N (ω n.castSucc) * (N : ℝ))) := by ring
              _ ≤ (1 - q) * ((4 / (edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η))) *
                    (γt * edgeDensity N (ω n.castSucc) * (N : ℝ))) := by
                  gcongr
              _ = 4 * (1 - q) * γt / ((N : ℝ) * η * (1 - η)) := by
                  field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
          calc ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) * _
              ≤ ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                  (γt * edgeDensity N (ω n.castSucc) * (N : ℝ) +
                    (1 / 2) * |Wcoord (ω n.castSucc) v|) :=
                mul_le_mul_of_nonneg_left hY_abs (by positivity)
            _ = ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                  (γt * edgeDensity N (ω n.castSucc) * (N : ℝ)) +
                ((1 - q) / 2) *
                  ((1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * |Wcoord (ω n.castSucc) v|) := by
                ring
            _ ≤ _ := by linarith
      calc |Ysum|
          ≤ ∑ n : Fin L,
              |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
               else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                 ((1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
                     OffendedVoterModel.Proof.SpinProduct.onesVec N) v
                   - (1 / 2) * spinVec (ω n.castSucc) v *
                       ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n : Fin L,
              (4 * (1 - q) * γt / ((N : ℝ) * η * (1 - η)) +
                ((1 - q) / 2) *
                  (if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
                   else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                     |Wcoord (ω n.castSucc) v|)) :=
            Finset.sum_le_sum fun n _ => hpt n
        _ = (L : ℝ) * (4 * (1 - q) * γt / ((N : ℝ) * η * (1 - η))) +
              ((1 - q) / 2) *
                (∑ n : Fin L,
                  if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
                  else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                    |Wcoord (ω n.castSucc) v|) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ (L : ℝ) * (4 * (1 - q) * γt / ((N : ℝ) * η * (1 - η))) +
              ((1 - q) / 2) *
                (32 * (2 + γt) / (ε * q * η * (1 - η))
                + 32 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
                    (ε * (N : ℝ) * η * (1 - η))
                + 512 * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
                + 8 * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))) := by
            gcongr
        _ = _ := by ring
    have hG : |Gsum| ≤ 16 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η)) :=
      abs_sum_gated_globalEA_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ_le hNbig ω
    have htri1 := abs_add_le (-(N : ℝ) * S + Ysum) Gsum
    have htri2 := abs_add_le (-(N : ℝ) * S) Ysum
    calc |-(N : ℝ) * S + Ysum + Gsum|
        ≤ |-(N : ℝ) * S| + |Ysum| + |Gsum| := by linarith
      _ ≤ _ := add_le_add (add_le_add hNS hY) hG
      _ = _ := by ring

end OffendedVoterModel.Proof
