module

public import OffendedVoterModel.Proof.EpochDegreeRowZ

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Sharpened L8 `μ φ` bound and stopped epoch drift control

Replaces the loose `ℓ²` operator-norm bound on `(ΔL φ)_i` in `EpochDegreeMuPhi.lean` with a
row-wise `ℓ¹–ℓ∞` coordinate bound via `ΔL = E_D − E_A`, yielding the sharp `O(1/N)` gated
`μ φ` bound and assembling the full `StoppedEpochDriftControl` (L7 + L8).
-/

private theorem T0_eq_smul_sub_sharp {N : ℕ} (p : ℝ) (hN : 0 < N) :
    OffendedVoterModel.Proof.SpinProduct.T0 p N =
      (p * (N : ℝ)) • ((1 : Matrix (Fin N) (Fin N) ℝ) -
        (N : ℝ)⁻¹ • (Matrix.of fun _ _ => (1 : ℝ))) := by
  have hmul : ∀ x : Fin N → ℝ,
      OffendedVoterModel.Proof.SpinProduct.T0 p N *ᵥ x =
        ((p * (N : ℝ)) • ((1 : Matrix (Fin N) (Fin N) ℝ) -
          (N : ℝ)⁻¹ • (Matrix.of fun _ _ => (1 : ℝ)))) *ᵥ x := by
    intro x
    have hx : x = OffendedVoterModel.Proof.SpinProduct.phiVec x +
        (OffendedVoterModel.Proof.SpinProduct.meanSpin x) • OffendedVoterModel.Proof.SpinProduct.onesVec N := by
      ext i
      simp [OffendedVoterModel.Proof.SpinProduct.phiVec]
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      OffendedVoterModel.Proof.SpinProduct.T0_mulVec_phiVec p hN x,
      OffendedVoterModel.Proof.SpinProduct.T0_mulVec_ones p N hN, smul_zero, add_zero]
    conv_rhs =>
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp [OffendedVoterModel.Proof.SpinProduct.phiVec, OffendedVoterModel.Proof.SpinProduct.meanSpin,
      OffendedVoterModel.Proof.SpinProduct.onesVec, Matrix.mulVec, dotProduct]
  ext i j
  have h := congrFun (hmul (Pi.single j (1 : ℝ))) i
  simpa [Matrix.mulVec_single_one, Function.swap] using h

private theorem rowSum_adjMatrix_eq_degree_sharp {N : ℕ} (s : State N) (v : Fin N) :
    (∑ j : Fin N, adjMatrix s v j) = (s.toSimpleGraph.degree v : ℝ) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold adjMatrix
  rw [Finset.sum_boole]
  exact_mod_cast congrArg Finset.card (show Finset.univ.filter (fun j : Fin N => s(v, j) ∈ s.edges) =
      s.toSimpleGraph.neighborFinset v by
    ext j
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    simp [State.toSimpleGraph])

/-- `ΔL = E_D − E_A`: the centered Laplacian is the diagonal degree defect minus the
adjacency perturbation. -/
theorem deltaL_eq_diagonal_sub_adjPerturb {N : ℕ} (s : State N) :
    OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) =
      Matrix.diagonal (fun v : Fin N =>
        (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) -
        adjPerturb s := by
  by_cases hN : N = 0
  · subst hN
    ext i
    exact Fin.elim0 i
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hdef : OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) =
        OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) -
          OffendedVoterModel.Proof.SpinProduct.T0 (edgeDensity N s) N := by
      rw [OffendedVoterModel.Proof.SpinProduct.graphLaplacian_eq_T0_add_deltaL (edgeDensity N s) (adjMatrix s),
        add_sub_cancel_left]
    rw [hdef, T0_eq_smul_sub_sharp (edgeDensity N s) hNpos]
    ext i j
    simp only [OffendedVoterModel.Proof.SpinProduct.graphLaplacian, adjPerturb, onesMatrix,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, rowSum_adjMatrix_eq_degree_sharp]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [hNR]
      ring
    · simp only [hij, ↓reduceIte]
      field_simp [hNR]
      ring

/-- **Coordinate bound for `ΔL φ`.** On a good graph,
`|(ΔL φ)_i| ≤ 4 (1 + γt) p N`. -/
theorem abs_deltaL_mulVec_statePhiVec_coord_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) (hN : 1 ≤ N) (i : Fin N) :
    |(OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) *ᵥ
        statePhiVec s) i| ≤ 4 * (1 + γt) * edgeDensity N s * (N : ℝ) := by
  have hNpos : 0 < N := by omega
  rw [deltaL_eq_diagonal_sub_adjPerturb s, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  have h1 :
      |((s.toSimpleGraph.degree i : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) * statePhiVec s i| ≤
        2 * γt * edgeDensity N s * (N : ℝ) := by
    rw [abs_mul]
    have hdeg := h.degree_bound i
    have hphi := abs_statePhiVec_le s hNpos i
    calc |(s.toSimpleGraph.degree i : ℝ) - edgeDensity N s * ((N : ℝ) - 1)| * |statePhiVec s i|
        ≤ (γt * edgeDensity N s * (N : ℝ)) * 2 :=
          mul_le_mul hdeg hphi (abs_nonneg _) (le_trans (abs_nonneg _) hdeg)
      _ = 2 * γt * edgeDensity N s * (N : ℝ) := by ring
  have h2 : |((adjPerturb s) *ᵥ statePhiVec s) i| ≤
      2 * (2 + γt) * edgeDensity N s * (N : ℝ) := by
    have hphi_norm : ‖statePhiVec s‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      intro j
      simpa [Real.norm_eq_abs] using abs_statePhiVec_le s hNpos j
    have hmul := abs_mulVec_adjPerturb_le h i (statePhiVec s)
    have hcoeff_nn : 0 ≤ (2 + γt) * edgeDensity N s * (N : ℝ) := by
      have hp0 : 0 ≤ edgeDensity N s := by unfold edgeDensity; positivity
      have hdeg := le_trans (abs_nonneg _) (h.degree_bound i)
      nlinarith
    calc |((adjPerturb s) *ᵥ statePhiVec s) i|
        ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * ‖statePhiVec s‖ := hmul
      _ ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hphi_norm hcoeff_nn
      _ = 2 * (2 + γt) * edgeDensity N s * (N : ℝ) := by ring
  have htri := abs_sub
    (((s.toSimpleGraph.degree i : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) * statePhiVec s i)
    (((adjPerturb s) *ᵥ statePhiVec s) i)
  linarith

private lemma stoppedIncrement_const_smul_sharp {N d : ℕ} {stop : State N → Prop}
    [DecidablePred stop] (c : ℝ) (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ)
    (s t : State N) :
    stoppedIncrement stop (fun s' t' => c • Y s' t') s t =
      c • stoppedIncrement stop Y s t := by
  by_cases h : stop s <;> simp [stoppedIncrement, h]

private lemma rankOne_apply_sharp {N : ℕ} (u v : Fin N → ℝ) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.rankOne u v i j = u i * v j := by
  have h := congrFun (congrFun
    (OffendedVoterModel.Proof.SpinProduct.hadamard_rankOne (Matrix.of fun _ _ : Fin N => (1 : ℝ)) u v) i) j
  simpa [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h

private lemma rankTwo_zero_sharp {N : ℕ} : rankTwo (0 : Fin N → ℝ) = 0 := by
  ext i j
  simp [rankTwo, rankOne_apply_sharp]

private lemma rankTwo_add_sharp {N : ℕ} (u v : Fin N → ℝ) :
    rankTwo (u + v) = rankTwo u + rankTwo v := by
  ext i j
  simp [rankTwo, rankOne_apply_sharp, OffendedVoterModel.Proof.SpinProduct.onesVec]
  ring

private lemma rankTwo_sum_sharp {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin N → ℝ) :
    rankTwo (∑ k ∈ s, f k) = ∑ k ∈ s, rankTwo (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rankTwo_zero_sharp]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, rankTwo_add_sharp, ih]

private lemma eps_le_edgeDensity_of_not_sparse_sharp {N : ℕ} {ε : ℝ} {s : State N}
    (hN : 2 ≤ N) (hns : ¬ Sparse N ε s) :
    ε ≤ edgeDensity N s := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hns
  unfold edgeDensity
  exact (le_div_iff₀ hCpos).mpr hge

private lemma edgeDensity_le_one_sharp {N : ℕ} (s : State N) :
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

/-- **Sharpened gated μφ bound.** Same as `abs_sum_gated_muPhi_le` but with the natural
`1/N` factors and the sharp `R_i` bound. -/
theorem abs_sum_gated_muPhi_le_sharp {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (ω : Fin (L + 1) → State N) (i : Fin N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {tμ : ℝ}
    (hMμ : ‖∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => ((1 - q) / (q * (N : ℝ))) • rankTwo (incMuPhiVec q s t'))
          (ω n.castSucc) (ω n.succ)‖ ≤ tμ) :
    |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
          (stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)|
      ≤ 4 * (1 - q) / (q * (N : ℝ)) + tμ / Real.sqrt (N : ℝ)
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 3)
        + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 3 := by
  have hNpos_nat : 0 < N := by omega
  have hNge1_nat : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have htμ0 : 0 ≤ tμ := le_trans (norm_nonneg _) hMμ
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  by_cases hq1' : q = 1
  · subst hq1'
    simp only [sub_self, mul_zero, zero_mul, zero_div, ite_self, Finset.sum_const_zero, abs_zero,
      zero_add, add_zero]
    exact div_nonneg htμ0 hsqrt_pos.le
  have h1q : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 hq1')
  set cμ : ℝ := (1 - q) / (q * (N : ℝ)) with hcμ_def
  have hcμ_pos : 0 < cμ := by positivity
  -- Step 1: exact telescoping identity.
  rw [sum_muPhi_drift_eq q hq0 hq1 hq.ne' s0 ω hNpos_nat i hsupp]
  rw [abs_mul, abs_of_pos hcμ_pos]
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
  -- Step 3: martingale bound `cμ * |Mvec i| ≤ tμ / √N`.
  have hMvec_eq : Mvec = ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else incMuPhiVec q (ω n.castSucc) (ω n.succ) :=
    sum_incMuPhiVec_eq_stopped q hq0 hq1 s0 ω hsupp
  have hMvec_dot : ∑ j : Fin N, Mvec j = 0 := by
    rw [hMvec_eq]
    simp_rw [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      exact incMuPhiVec_dot_ones q hq0 hq1 (ω n.castSucc) (ω n.succ)
  have hrankTwo_Mvec :
      cμ • rankTwo Mvec =
        ∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => cμ • rankTwo (incMuPhiVec q s t'))
            (ω n.castSucc) (ω n.succ) := by
    rw [hMvec_eq, rankTwo_sum_sharp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [stoppedIncrement_const_smul_sharp]
    by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
    · simp [hs, stoppedIncrement, rankTwo_zero_sharp]
    · simp [hs, stoppedIncrement]
  have hnorm_Mvec : cμ * ‖rankTwo Mvec‖ ≤ tμ := by
    have h := hMμ
    rw [← hrankTwo_Mvec, norm_smul, Real.norm_eq_abs, abs_of_pos hcμ_pos] at h
    exact h
  have hMi : cμ * |Mvec i| ≤ tμ / Real.sqrt (N : ℝ) := by
    have hcoord := abs_coord_le_rankTwo_div_sqrt hNpos_nat hMvec_dot i
    calc cμ * |Mvec i|
        ≤ cμ * (‖rankTwo Mvec‖ / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hcoord hcμ_pos.le
      _ = (cμ * ‖rankTwo Mvec‖) / Real.sqrt (N : ℝ) := by ring
      _ ≤ tμ / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_right hnorm_Mvec hsqrt_pos.le
  -- Step 4: sharp `R_i` bound via `abs_deltaL_mulVec_statePhiVec_coord_le`.
  have hRi : |R_i| ≤ (L : ℝ) * (16 * (1 + γt) / (ε * (N : ℝ) * η * (1 - η))) := by
    have hterm : ∀ n : Fin L,
        |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
         else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
           (stateMeanSpin (ω n.castSucc) *
             (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)| ≤
          16 * (1 + γt) / (ε * (N : ℝ) * η * (1 - η)) := by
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
          eps_le_edgeDensity_of_not_sparse_sharp hN hnotSparse
        have hp_le : edgeDensity N (ω n.castSucc) ≤ 1 := edgeDensity_le_one_sharp (ω n.castSucc)
        have hε_le : ε ≤ 1 := le_trans hp_ge hp_le
        have hp_pos : 0 < edgeDensity N (ω n.castSucc) := lt_of_lt_of_le hε0 hp_ge
        have hd_ge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
            edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
          discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ hN hNbig
        have hd_pos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hd_ge
        have hμ : |stateMeanSpin (ω n.castSucc)| ≤ 1 :=
          abs_stateMeanSpin_le (ω n.castSucc) hNpos_nat
        have hvec_i := abs_deltaL_mulVec_statePhiVec_coord_le hgood hNge1_nat i
        have hinv : 1 / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
            4 / (edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η)) := by
          rw [div_le_div_iff₀ hd_pos (by positivity)]
          linarith
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hd_pos)]
        calc (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (|stateMeanSpin (ω n.castSucc)| *
                |(OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                  (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i|)
            ≤ (4 / (edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η))) *
                (1 * (4 * (1 + γt) * edgeDensity N (ω n.castSucc) * (N : ℝ))) := by
              refine mul_le_mul hinv ?_ (by positivity) (by positivity)
              exact mul_le_mul hμ hvec_i (abs_nonneg _) zero_le_one
          _ = 16 * (1 + γt) / ((N : ℝ) * η * (1 - η)) := by
              field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
              ring
          _ ≤ 16 * (1 + γt) / (ε * (N : ℝ) * η * (1 - η)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hnn : 0 ≤ 16 * (1 + γt) * ((N : ℝ) * η * (1 - η)) := by positivity
              nlinarith
    calc |R_i|
        ≤ ∑ n : Fin L,
            |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
             else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
               (stateMeanSpin (ω n.castSucc) *
                 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin L, (16 * (1 + γt) / (ε * (N : ℝ) * η * (1 - η))) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = (L : ℝ) * (16 * (1 + γt) / (ε * (N : ℝ) * η * (1 - η))) := by
          simp [Finset.sum_const, Finset.card_univ]
  -- Step 5: `Q_i` bound.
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
          eps_le_edgeDensity_of_not_sparse_sharp hN hnotSparse
        have hp_pos : 0 < edgeDensity N (ω n.castSucc) := lt_of_lt_of_le hε0 hp_ge
        have hd_ge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
            edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
          discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ hN hNbig
        have hd_ge_eps : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
            ((ω n.castSucc).discordantEdges.card : ℝ) := by
          have : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
              edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by
            gcongr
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
  -- Step 6: combine all four bounds with their natural `1/N` scaling.
  have hE_scaled : cμ * |E_i| ≤ 4 * (1 - q) / (q * (N : ℝ)) := by
    calc cμ * |E_i|
        ≤ cμ * 4 := mul_le_mul_of_nonneg_left hE hcμ_pos.le
      _ = 4 * (1 - q) / (q * (N : ℝ)) := by rw [hcμ_def]; ring
  have hR_scaled : cμ * ((q / 2) * |R_i|) ≤
      8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2) := by
    calc cμ * ((q / 2) * |R_i|)
        ≤ cμ * ((q / 2) * ((L : ℝ) * (16 * (1 + γt) / (ε * (N : ℝ) * η * (1 - η))))) := by
          gcongr
      _ = 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2) := by
          rw [hcμ_def]
          field_simp [hq.ne', hNpos.ne', hε0.ne', hη0.ne', h1η.ne']
          ring
  have hQ_scaled : cμ * |Q_i| ≤
      8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 3) +
        4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 3 := by
    calc cμ * |Q_i|
        ≤ cμ * ((L : ℝ) *
            (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hQi hcμ_pos.le
      _ = 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 3) +
            4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 3 := by
          rw [hcμ_def]
          field_simp [hq.ne', hNpos.ne', hε0.ne', hη0.ne', h1η.ne']
  calc cμ * |-E_i + Mvec i - (q / 2) * R_i + Q_i|
      ≤ cμ * (|E_i| + |Mvec i| + (q / 2) * |R_i| + |Q_i|) :=
        mul_le_mul_of_nonneg_left htri hcμ_pos.le
    _ = cμ * |E_i| + cμ * |Mvec i| + cμ * ((q / 2) * |R_i|) + cμ * |Q_i| := by ring
    _ ≤ 4 * (1 - q) / (q * (N : ℝ)) + tμ / Real.sqrt (N : ℝ)
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + (8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 3)
          + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 3) := by
        linarith
    _ = 4 * (1 - q) / (q * (N : ℝ)) + tμ / Real.sqrt (N : ℝ)
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 3)
        + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 3 := by ring

private lemma adjPerturb_symm {N : ℕ} (s : State N) (i j : Fin N) :
    adjPerturb s i j = adjPerturb s j i := by
  simp only [adjPerturb, adjMatrix, onesMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Sym2.eq_swap, eq_comm]

private lemma onesVec_dot_adjPerturb_onesVec {N : ℕ} (hN : 2 ≤ N) (s : State N) :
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

private lemma globalEA_eq_phi_form {N : ℕ} (hN : 2 ≤ N) (s : State N) :
    -((OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
        ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N)) -
      (spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s))) =
      (statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)) +
        2 * stateMeanSpin s *
          (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)) := by
  have h11 : OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
      ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) = 0 :=
    onesVec_dot_adjPerturb_onesVec hN s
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
    rw [adjPerturb_symm s i j, mul_comm]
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

/-- **Sharp gated epoch drift control (L7 + L8).** -/
theorem stoppedEpochDriftControl_sharp {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {tφ tμ : ℝ}
    (hMφ : ‖∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => ((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 s t')
          (ω n.castSucc) (ω n.succ)‖ ≤ tφ)
    (hMμ : ‖∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => ((1 - q) / (q * (N : ℝ))) • rankTwo (incMuPhiVec q s t'))
          (ω n.castSucc) (ω n.succ)‖ ≤ tμ) :
    StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
      (12 * (1 - q) / q + tφ + 2 * tμ
        + 16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η))
        + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
        + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)))
      (4 * (1 - q) / q + tμ * Real.sqrt (N : ℝ)
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
        + 20 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η))
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2) ω := by
  refine ⟨?_, ?_⟩
  · -- Component (1): L7 operator-norm drift bound.
    simpa [epochDrift] using
      norm_sum_epochDrift_le hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγ hNbig hγt0 s0 ω hsupp hMφ hMμ
  · -- Component (2): L8 uniform degree-drift bound.
    intro v
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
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
        have hG := globalEA_eq_phi_form hN (ω n.castSucc)
        linear_combination
          ((1 - q) / (2 * (N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) * hG
    rw [hZ_eq]
    have hS := abs_sum_gated_muPhi_le_sharp hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig s0 ω v
      hsupp hMμ
    have hY := abs_sum_gated_Y_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig ω v
    have hG := abs_sum_gated_globalEA_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig ω
    have hNS : |-(N : ℝ) * S| ≤
        4 * (1 - q) / q + tμ * Real.sqrt (N : ℝ)
          + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
          + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
          + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hNpos]
      calc (N : ℝ) * |S|
          ≤ (N : ℝ) * (4 * (1 - q) / (q * (N : ℝ)) + tμ / Real.sqrt (N : ℝ)
              + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
              + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 3)
              + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hS hNpos.le
        _ = 4 * (1 - q) / q + tμ * Real.sqrt (N : ℝ)
              + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
              + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
              + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
            have hsq : (N : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) := by
              rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hNpos.le]
            have hterm2 : (N : ℝ) * (tμ / Real.sqrt (N : ℝ)) = tμ * Real.sqrt (N : ℝ) := by
              rw [← mul_div_assoc, mul_comm (N : ℝ) tμ, mul_div_assoc, hsq]
            have h1η : 0 < 1 - η := sub_pos.mpr hη1
            have hrest :
                (N : ℝ) * (4 * (1 - q) / (q * (N : ℝ))
                  + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
                  + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 3)
                  + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 3) =
                4 * (1 - q) / q
                  + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
                  + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
                  + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
              field_simp [hq.ne', hNpos.ne', hε0.ne', hη0.ne', h1η.ne']
            linarith
    have htri1 := abs_add_le (-(N : ℝ) * S + Ysum) Gsum
    have htri2 := abs_add_le (-(N : ℝ) * S) Ysum
    have hYG :
        4 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η)) +
          16 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η)) =
        20 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η)) := by ring
    linarith

end OffendedVoterModel.Proof
