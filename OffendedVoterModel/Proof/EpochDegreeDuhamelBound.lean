module

public import OffendedVoterModel.Proof.EpochDegreeDuhamelTail

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Frozen vs running rate comparison and deterministic `W_v` Duhamel bound

Compares the frozen contraction rate `lambdaRate0 q s0` with the running contraction rate
`lambdaRate q s` under `μ`-stability, and derives the deterministic `W_v` bound from the
Duhamel expansion and martingale bound.
-/

private lemma abs_spinVec_le_one_bound {N : ℕ} (s : State N) (i : Fin N) :
    |spinVec s i| ≤ 1 := by
  unfold spinVec
  split_ifs <;> norm_num

private lemma abs_stateMeanSpin_le_one_bound {N : ℕ} (s : State N) (hN : 0 < N) :
    |stateMeanSpin s| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdef : stateMeanSpin s = (∑ i : Fin N, spinVec s i) / (N : ℝ) := by
    unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
    ring
  rw [hdef, abs_div, abs_of_pos hNpos, div_le_one hNpos]
  calc |∑ i : Fin N, spinVec s i|
      ≤ ∑ i : Fin N, |spinVec s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_spinVec_le_one_bound s i
    _ = (N : ℝ) := by simp

private lemma abs_dotProduct_mulVec_spinVec_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (s : State N) :
    |spinVec s ⬝ᵥ (M *ᵥ spinVec s)| ≤ ‖M‖ * (N : ℝ) := by
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (spinVec s)
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (M *ᵥ spinVec s)
  have hinner : spinVec s ⬝ᵥ (M *ᵥ spinVec s) = @inner ℝ _ _ x y := by
    rw [PiLp.inner_apply]
    simp only [x, y, dotProduct, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hx_sq : ‖x‖ ^ 2 = (N : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : Fin N, ‖x i‖ ^ 2 = 1 := by
      intro i
      change |spinVec s i| ^ 2 = 1
      unfold spinVec
      split_ifs <;> norm_num
    simp_rw [h1]
    simp
  have hy_le : ‖y‖ ≤ ‖M‖ * ‖x‖ := by
    simpa [x, y] using Matrix.l2_opNorm_mulVec M x
  rw [hinner]
  calc |@inner ℝ _ _ x y|
      ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left hy_le (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring
    _ = ‖M‖ * (N : ℝ) := by rw [hx_sq]

/-- **Frozen vs running rate under `μ`-stability.** If the epoch start is away from the
boundary and `μ` stays within `δμ`, then the running rate is within a quarter of the
frozen rate. -/
theorem abs_lambdaRate_sub_le {N : ℕ} {q γ γt ε η : ℝ} {s0 s : State N}
    (hq : 0 < q) (_hq1 : q < 1) (hN : 2 ≤ N) (hη0 : 0 < η) (hη1 : η < 1)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η) / 16)
    (hgood : GoodGraph N γ γt s) (hs : ¬ bootstrapStop q ε η γ γt N s)
    (hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η))
    {δμ : ℝ} (hδμ : δμ ≤ η * (1 - η) / 16)
    (hμstab : |stateMeanSpin s - stateMeanSpin s0| ≤ δμ) :
    |lambdaRate0 q s0 - lambdaRate q s| ≤ lambdaRate0 q s0 / 4 := by
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hηprod : 0 < η * (1 - η) := mul_pos hη0 h1η
  have hnotAbs : ¬ s.IsAbsorbed := fun h => hs (Or.inl h)
  have hd_ne_nat : s.discordantEdges.card ≠ 0 := by
    intro h0
    exact hnotAbs (Finset.card_eq_zero.mp h0)
  have hd_ne : (s.discordantEdges.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne_nat
  have he_ne : s.edges.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hd_ne_nat)
    exact ⟨e, (Finset.mem_filter.mp he).1⟩
  have hp_pos : 0 < edgeDensity N s := by
    unfold edgeDensity
    have h1 : (0 : ℝ) < (s.edges.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr he_ne)
    have h2 : (0 : ℝ) < (Nat.choose N 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hN)
    exact div_pos h1 h2
  have hpN2_pos : 0 < edgeDensity N s * (N : ℝ) ^ 2 := by positivity
  -- Set up `A = 1 - μ_0^2`, `τ = σᵀ E_A σ / (p N^2)`, `B = 1 - μ^2 - τ`.
  set A : ℝ := 1 - (stateMeanSpin s0) ^ 2
  set τ : ℝ := (spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s)) /
    (edgeDensity N s * (N : ℝ) ^ 2)
  set B : ℝ := 1 - (stateMeanSpin s) ^ 2 - τ
  have hA_ge : 2 * η * (1 - η) ≤ A := by
    dsimp only [A]
    have hsq : (stateMeanSpin s0) ^ 2 = |stateMeanSpin s0| ^ 2 := (sq_abs _).symm
    rw [hsq]
    have h1 : 2 * η * (1 - η) ≤ 1 - |stateMeanSpin s0| := by linarith
    have h2 : 1 ≤ 1 + |stateMeanSpin s0| := by linarith [abs_nonneg (stateMeanSpin s0)]
    calc 2 * η * (1 - η)
        = (2 * η * (1 - η)) * 1 := by ring
      _ ≤ (1 - |stateMeanSpin s0|) * (1 + |stateMeanSpin s0|) :=
          mul_le_mul h1 h2 zero_le_one (by linarith)
      _ = 1 - |stateMeanSpin s0| ^ 2 := by ring
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_ge
  have hmu_sq : |(stateMeanSpin s) ^ 2 - (stateMeanSpin s0) ^ 2| ≤ 2 * δμ := by
    have hfac : (stateMeanSpin s) ^ 2 - (stateMeanSpin s0) ^ 2 =
        (stateMeanSpin s - stateMeanSpin s0) * (stateMeanSpin s + stateMeanSpin s0) := by ring
    rw [hfac, abs_mul]
    have hsum : |stateMeanSpin s + stateMeanSpin s0| ≤ 2 := by
      calc |stateMeanSpin s + stateMeanSpin s0|
          ≤ |stateMeanSpin s| + |stateMeanSpin s0| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (abs_stateMeanSpin_le_one_bound s hNpos_nat)
            (abs_stateMeanSpin_le_one_bound s0 hNpos_nat)
        _ = 2 := by norm_num
    calc |stateMeanSpin s - stateMeanSpin s0| * |stateMeanSpin s + stateMeanSpin s0|
        ≤ δμ * 2 := mul_le_mul hμstab hsum (abs_nonneg _) (le_trans (abs_nonneg _) hμstab)
      _ = 2 * δμ := by ring
  have hτ : |τ| ≤ 2 * γ := by
    let E0 : Matrix (Fin N) (Fin N) ℝ :=
      adjMatrix s - edgeDensity N s • (Matrix.of fun (_ _ : Fin N) => (1 : ℝ))
    have hE0_norm : ‖E0‖ ≤ γ * edgeDensity N s * (N : ℝ) := hgood.2
    -- From `(E0) 0 0 = -p`, we get `p ≤ ‖E0‖ ≤ γ p N`, hence `1 / N ≤ γ`.
    have hp_le_norm : edgeDensity N s ≤ ‖E0‖ := by
      let v0 : Fin N := ⟨0, hNpos_nat⟩
      let e0 : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single v0 (1 : ℝ))
      have he0_norm : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [e0, Pi.single_apply]
        nlinarith [norm_nonneg e0]
      have hdiag : E0 v0 v0 = - edgeDensity N s := by
        have hnd : s(v0, v0) ∉ s.edges :=
          fun h => s.loopless _ h (Sym2.mk_isDiag_iff.mpr rfl)
        simp [E0, adjMatrix, hnd]
      have hinner : @inner ℝ _ _ e0 (WithLp.toLp 2 (E0 *ᵥ (Pi.single v0 (1 : ℝ)))) =
          - edgeDensity N s := by
        rw [PiLp.inner_apply]
        simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply, hdiag]
      have hle := abs_real_inner_le_norm e0 (WithLp.toLp 2 (E0 *ᵥ (Pi.single v0 (1 : ℝ))))
      have hmul : ‖WithLp.toLp 2 (E0 *ᵥ (Pi.single v0 (1 : ℝ)))‖ ≤ ‖E0‖ * ‖e0‖ := by
        simpa [e0] using Matrix.l2_opNorm_mulVec E0 e0
      rw [hinner, abs_neg, abs_of_pos hp_pos, he0_norm, one_mul] at hle
      rw [he0_norm, mul_one] at hmul
      linarith
    have hinvN_le : 1 / (N : ℝ) ≤ γ := by
      rw [div_le_iff₀ hNpos]
      have : edgeDensity N s ≤ γ * edgeDensity N s * (N : ℝ) := le_trans hp_le_norm hE0_norm
      nlinarith
    have hsplit : adjPerturb s = E0 + edgeDensity N s • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      unfold adjPerturb onesMatrix
      dsimp only [E0]
      ext i j
      by_cases hij : i = j <;>
        simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hij]
    have hquad_one : spinVec s ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ spinVec s) = (N : ℝ) := by
      rw [Matrix.one_mulVec]
      simp only [dotProduct]
      have h1 : ∀ i : Fin N, spinVec s i * spinVec s i = 1 := by
        intro i; unfold spinVec; split_ifs <;> norm_num
      simp [h1]
    have hquad : spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s) =
        spinVec s ⬝ᵥ (E0 *ᵥ spinVec s) + edgeDensity N s * (N : ℝ) := by
      rw [hsplit, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hquad_one]
    dsimp only [τ]
    rw [hquad, abs_div, abs_of_pos hpN2_pos, div_le_iff₀ hpN2_pos]
    calc |spinVec s ⬝ᵥ (E0 *ᵥ spinVec s) + edgeDensity N s * (N : ℝ)|
        ≤ |spinVec s ⬝ᵥ (E0 *ᵥ spinVec s)| + |edgeDensity N s * (N : ℝ)| := abs_add_le _ _
      _ ≤ ‖E0‖ * (N : ℝ) + edgeDensity N s * (N : ℝ) := by
          rw [abs_of_pos (mul_pos hp_pos hNpos)]
          linarith [abs_dotProduct_mulVec_spinVec_le E0 s]
      _ ≤ (γ * edgeDensity N s * (N : ℝ)) * (N : ℝ) +
            (γ * (N : ℝ)) * (edgeDensity N s * (N : ℝ)) := by
          have h1 : ‖E0‖ * (N : ℝ) ≤ (γ * edgeDensity N s * (N : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hE0_norm hNpos.le
          have h2 : 1 ≤ γ * (N : ℝ) := (div_le_iff₀ hNpos).mp hinvN_le
          have h3 : edgeDensity N s * (N : ℝ) ≤ (γ * (N : ℝ)) * (edgeDensity N s * (N : ℝ)) :=
            le_mul_of_one_le_left (mul_pos hp_pos hNpos).le h2
          linarith
      _ = 2 * γ * (edgeDensity N s * (N : ℝ) ^ 2) := by ring
  have hBA : |B - A| ≤ A / 8 := by
    have hdiff : B - A = -((stateMeanSpin s) ^ 2 - (stateMeanSpin s0) ^ 2) - τ := by
      dsimp only [A, B]; ring
    rw [hdiff]
    calc |-((stateMeanSpin s) ^ 2 - (stateMeanSpin s0) ^ 2) - τ|
        ≤ |-((stateMeanSpin s) ^ 2 - (stateMeanSpin s0) ^ 2)| + |τ| := abs_sub _ _
      _ = |(stateMeanSpin s) ^ 2 - (stateMeanSpin s0) ^ 2| + |τ| := by rw [abs_neg]
      _ ≤ 2 * δμ + 2 * γ := add_le_add hmu_sq hτ
      _ ≤ 2 * (η * (1 - η) / 16) + 2 * (η * (1 - η) / 16) := by linarith
      _ = η * (1 - η) / 4 := by ring
      _ ≤ A / 8 := by linarith
  have hB_ge : 3 * A / 4 ≤ B := by
    have := (abs_le.mp hBA).1
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge
  have hlam : lambdaRate q s = 2 * q / ((N : ℝ) * B) :=
    lambdaRate_eq_four q s hNpos_nat hd_ne
  have hlam0 : lambdaRate0 q s0 = 2 * q / ((N : ℝ) * A) := rfl
  have hsub_eq : lambdaRate0 q s0 - lambdaRate q s =
      (2 * q / (N : ℝ)) * ((B - A) / (A * B)) := by
    rw [hlam, hlam0]
    field_simp [hNpos.ne', hA_pos.ne', hB_pos.ne']
  rw [hsub_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * q / (N : ℝ)),
    abs_div, abs_of_pos (mul_pos hA_pos hB_pos)]
  have hinv : |B - A| / (A * B) ≤ 1 / (4 * A) := by
    rw [div_le_div_iff₀ (mul_pos hA_pos hB_pos) (by positivity : 0 < 4 * A)]
    nlinarith
  calc (2 * q / (N : ℝ)) * (|B - A| / (A * B))
      ≤ (2 * q / (N : ℝ)) * (1 / (4 * A)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = lambdaRate0 q s0 / 4 := by
        rw [hlam0]
        field_simp [hNpos.ne', hA_pos.ne']

private lemma edgeDensity_path_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (m : ℕ) (hm : m ≤ L) :
    edgeDensity N (ω ⟨m, by omega⟩) ≤ edgeDensity N s0 := by
  have hcard : ∀ k : ℕ, (hk : k ≤ L) → (ω ⟨k, by omega⟩).edges.card ≤ s0.edges.card := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : ω 0 = s0 := OffendedVoterModel.Foundations.Probability.pathPMF_support_zero _ L s0 hsupp
      have hfin : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
      rw [hfin, h0]
    | succ k ih =>
      intro hk
      have hk' : k ≤ L := by omega
      have hprev := ih hk'
      have hstep := pathPMF_step_mem_support
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) hsupp ⟨k, by omega⟩
      have hcast : (⟨k, by omega⟩ : Fin L).castSucc = ⟨k, by omega⟩ := rfl
      have hsucc : (⟨k, by omega⟩ : Fin L).succ = ⟨k + 1, by omega⟩ := rfl
      rw [hcast, hsucc] at hstep
      by_cases hstop : bootstrapStop q ε η γ γt N (ω ⟨k, by omega⟩)
      · rw [stoppedStep_of_stop q hq0 hq1 hstop, PMF.mem_support_pure_iff] at hstep
        rw [hstep]
        exact hprev
      · rw [stoppedStep_of_not_stop q hq0 hq1 hstop] at hstep
        rcases stepPMF_support q hq0 hq1 (ω ⟨k, by omega⟩) hstep with
          heq | ⟨e, _, heq | heq | heq⟩
        · rw [heq]; exact hprev
        · rw [heq]; exact hprev
        · rw [heq]; exact hprev
        · rw [heq]
          exact le_trans (Finset.card_erase_le) hprev
  unfold edgeDensity
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcard m hm)) (Nat.cast_nonneg _)

private lemma sum_pow_mul_pow_eq {r ρ : ℝ} (hdiff : ρ - r ≠ 0) (m : ℕ) :
    (∑ k : Fin m, r ^ (m - 1 - k.1) * ρ ^ k.1) = (ρ ^ m - r ^ m) / (ρ - r) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hshift : (∑ k : Fin m, r ^ (m - k.1) * ρ ^ k.1) =
        r * (∑ k : Fin m, r ^ (m - 1 - k.1) * ρ ^ k.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hexp : m - k.1 = (m - 1 - k.1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift, ih]
    field_simp [hdiff]
    ring

private lemma sum_pow_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ k : Fin m, r ^ (m - 1 - k.1)) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1 : (∑ k : Fin m, r ^ (m - 1 - k.1)) = ∑ k ∈ Finset.range m, r ^ (m - 1 - k) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  rw [h1]
  have hrev : (∑ k ∈ Finset.range m, r ^ (m - 1 - k)) = ∑ j ∈ Finset.range m, r ^ j := by
    simpa using Finset.sum_range_reflect (fun j => r ^ j) m
  rw [hrev, geom_sum_eq (ne_of_lt hr1)]
  rw [show (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) by
    field_simp [h1r.ne', sub_ne_zero.mpr (ne_of_lt hr1)]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 m]) h1r.le

/-- **Deterministic `W_v` bound under `μ`-stability and the Duhamel martingale bound.** -/
theorem abs_Wcoord_le_duhamel {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η) / 16) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (v : Fin N) (n : ℕ) (hn : n ≤ L)
    (hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η))
    {δμ : ℝ} (hδμ : δμ ≤ η * (1 - η) / 16)
    (hact : ∀ k : Fin n, ¬ bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩))
    (hμstab : ∀ k : Fin n, |stateMeanSpin (ω ⟨k.1, by omega⟩) - stateMeanSpin s0| ≤ δμ)
    {tW : ℝ} (htW0 : 0 ≤ tW)
    (hM : ∀ m : Fin (n + 1), |∑ k : Fin m.1,
        (1 - lambdaRate0 q s0) ^ (m.1 - 1 - k.1) *
          (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
           else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)| ≤ tW) :
    |Wcoord (ω ⟨n, by omega⟩) v| ≤
      2 * (1 - lambdaRate0 q s0 / 4) ^ n * |Wcoord (ω 0) v|
        + 8 * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε)
            * edgeDensity N s0 * (N : ℝ)
        + 128 * (1 + γt) / q
        + 2 * tW := by
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hηprod : 0 < η * (1 - η) := mul_pos hη0 h1η
  have hγ_le : γ ≤ η * (1 - η) := by linarith
  -- Bounds on `λ_0 = lambdaRate0 q s0`.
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
  have hNA_ge : 2 ≤ (N : ℝ) * (1 - (stateMeanSpin s0) ^ 2) := by
    have h1 : (1 / (η * (1 - η))) * (2 * η * (1 - η)) ≤
        (N : ℝ) * (1 - (stateMeanSpin s0) ^ 2) :=
      mul_le_mul hNbig hA_ge (by positivity) hNpos.le
    have h2 : (1 / (η * (1 - η))) * (2 * η * (1 - η)) = 2 := by
      field_simp [hηprod.ne']
    linarith
  set lam0 : ℝ := lambdaRate0 q s0
  have hlam0_pos : 0 < lam0 := by
    dsimp only [lam0, lambdaRate0]
    positivity
  have hlam0_le_q : lam0 ≤ q := by
    dsimp only [lam0, lambdaRate0]
    calc 2 * q / ((N : ℝ) * (1 - (stateMeanSpin s0) ^ 2))
        ≤ 2 * q / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hNA_ge
      _ = q := by ring
  have hlam0_lt1 : lam0 < 1 := lt_of_le_of_lt hlam0_le_q hq1lt
  set r : ℝ := 1 - lam0
  set ρ : ℝ := 1 - lam0 / 4
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρr : ρ - r = 3 * lam0 / 4 := by dsimp only [r, ρ]; ring
  have hρr_pos : 0 < ρ - r := by rw [hρr]; positivity
  set CR : ℝ := (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) *
    edgeDensity N s0 * (N : ℝ)
  have hCR_nonneg : 0 ≤ CR := by
    dsimp only [CR]
    have hp0 : 0 ≤ edgeDensity N s0 := by unfold edgeDensity; positivity
    positivity
  set BR : ℝ := CR + 16 * (1 + γt) / q
  set C0 : ℝ := 8 * CR + 128 * (1 + γt) / q + 2 * tW
  have hC0_nonneg : 0 ≤ C0 := by dsimp only [C0]; positivity
  -- Prove by strong induction on `m ≤ n` that `|W(m)| ≤ 2 * ρ^m * |W(0)| + C0`.
  have hind : ∀ m : ℕ, (hm : m ≤ n) →
      |Wcoord (ω ⟨m, by omega⟩) v| ≤ 2 * ρ ^ m * |Wcoord (ω 0) v| + C0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0
        have hfin : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
        rw [hfin, pow_zero, mul_one]
        linarith [abs_nonneg (Wcoord (ω 0) v)]
      · -- Apply `Wcoord_duhamel` at `m`.
        have hact_m : ∀ k : ℕ, (_ : k < m) →
            ¬ bootstrapStop q ε η γ γt N (ω ⟨k, by omega⟩) :=
          fun k hk => hact ⟨k, by omega⟩
        have hduh := Wcoord_duhamel hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγ_le hNbig s0 ω hsupp v
          m (by omega) hact_m
        -- Rewrite the martingale sum using `Wxi` and `hact`.
        have hM_m : |∑ k : Fin m,
            r ^ (m - 1 - k.1) *
              (Wcoord (ω ⟨k.1 + 1, by omega⟩) v - Wcoord (ω ⟨k.1, by omega⟩) v
                - OffendedVoterModel.Foundations.Probability.expect
                    (stepPMF q hq0 hq1 (ω ⟨k.1, by omega⟩))
                    (fun t => Wcoord t v - Wcoord (ω ⟨k.1, by omega⟩) v))| ≤ tW := by
          have heq : (∑ k : Fin m,
              r ^ (m - 1 - k.1) *
                (Wcoord (ω ⟨k.1 + 1, by omega⟩) v - Wcoord (ω ⟨k.1, by omega⟩) v
                  - OffendedVoterModel.Foundations.Probability.expect
                      (stepPMF q hq0 hq1 (ω ⟨k.1, by omega⟩))
                      (fun t => Wcoord t v - Wcoord (ω ⟨k.1, by omega⟩) v))) =
              ∑ k : Fin m,
                (1 - lambdaRate0 q s0) ^ (m - 1 - k.1) *
                  (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
                   else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v) := by
            apply Finset.sum_congr rfl
            intro k _
            have hnk := hact ⟨k.1, by omega⟩
            simp [hnk, Wxi, r, lam0]
          rw [heq]
          exact hM ⟨m, by omega⟩
        -- Bound the `(λ_0 - λ_k) W(k)` sum.
        have hsumW : |∑ k : Fin m,
            r ^ (m - 1 - k.1) *
              ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                Wcoord (ω ⟨k.1, by omega⟩) v)| ≤
            (2 / 3) * (ρ ^ m - r ^ m) * |Wcoord (ω 0) v| + (1 / 4) * C0 := by
          have hterm : ∀ k : Fin m,
              |r ^ (m - 1 - k.1) *
                ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                  Wcoord (ω ⟨k.1, by omega⟩) v)| ≤
              (lam0 / 2) * (r ^ (m - 1 - k.1) * ρ ^ k.1) * |Wcoord (ω 0) v| +
                (lam0 / 4) * r ^ (m - 1 - k.1) * C0 := by
            intro k
            have hnk := hact ⟨k.1, by omega⟩
            have hgood_k : GoodGraph N γ γt (ω ⟨k.1, by omega⟩) :=
              not_not.mp fun h => hnk (Or.inr (Or.inr (Or.inr h)))
            have hlam_k : |lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)| ≤ lam0 / 4 :=
              abs_lambdaRate_sub_le hq hq1lt hN hη0 hη1 hγ0 hγ hgood_k hnk hμ0 hδμ
                (hμstab ⟨k.1, by omega⟩)
            have hWk : |Wcoord (ω ⟨k.1, by omega⟩) v| ≤ 2 * ρ ^ k.1 * |Wcoord (ω 0) v| + C0 :=
              ih k.1 k.2 (by omega)
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
            calc r ^ (m - 1 - k.1) *
                  (|lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)| * |Wcoord (ω ⟨k.1, by omega⟩) v|)
                ≤ r ^ (m - 1 - k.1) *
                    ((lam0 / 4) * (2 * ρ ^ k.1 * |Wcoord (ω 0) v| + C0)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
                  exact mul_le_mul hlam_k hWk (abs_nonneg _) (by positivity)
              _ = (lam0 / 2) * (r ^ (m - 1 - k.1) * ρ ^ k.1) * |Wcoord (ω 0) v| +
                    (lam0 / 4) * r ^ (m - 1 - k.1) * C0 := by ring
          calc |∑ k : Fin m, r ^ (m - 1 - k.1) *
                  ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                    Wcoord (ω ⟨k.1, by omega⟩) v)|
              ≤ ∑ k : Fin m, |r ^ (m - 1 - k.1) *
                  ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                    Wcoord (ω ⟨k.1, by omega⟩) v)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin m, ((lam0 / 2) * (r ^ (m - 1 - k.1) * ρ ^ k.1) * |Wcoord (ω 0) v| +
                  (lam0 / 4) * r ^ (m - 1 - k.1) * C0) := Finset.sum_le_sum fun k _ => hterm k
            _ = (lam0 / 2) * (∑ k : Fin m, r ^ (m - 1 - k.1) * ρ ^ k.1) * |Wcoord (ω 0) v| +
                  (lam0 / 4) * (∑ k : Fin m, r ^ (m - 1 - k.1)) * C0 := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                  ← Finset.sum_mul, ← Finset.mul_sum]
            _ = (lam0 / 2) * ((ρ ^ m - r ^ m) / (ρ - r)) * |Wcoord (ω 0) v| +
                  (lam0 / 4) * (∑ k : Fin m, r ^ (m - 1 - k.1)) * C0 := by
                rw [sum_pow_mul_pow_eq hρr_pos.ne' m]
            _ ≤ (lam0 / 2) * ((ρ ^ m - r ^ m) / (ρ - r)) * |Wcoord (ω 0) v| +
                  (lam0 / 4) * (1 / (1 - r)) * C0 := by
                gcongr
                exact sum_pow_le_inv hr0 hr1 m
            _ = (2 / 3) * (ρ ^ m - r ^ m) * |Wcoord (ω 0) v| + (1 / 4) * C0 := by
                have h1r : 1 - r = lam0 := by dsimp only [r]; ring
                rw [hρr, h1r]
                field_simp [hlam0_pos.ne']
                ring
        -- Bound the `Rcoord` sum.
        have hsumR : |∑ k : Fin m, r ^ (m - 1 - k.1) * Rcoord q (ω ⟨k.1, by omega⟩) v| ≤
            (5 / 4) * BR := by
          have hterm : ∀ k : Fin m,
              |r ^ (m - 1 - k.1) * Rcoord q (ω ⟨k.1, by omega⟩) v| ≤
              ((5 / 4) * lam0 * BR) * r ^ (m - 1 - k.1) := by
            intro k
            have hnk := hact ⟨k.1, by omega⟩
            have hgood_k : GoodGraph N γ γt (ω ⟨k.1, by omega⟩) :=
              not_not.mp fun h => hnk (Or.inr (Or.inr (Or.inr h)))
            have hlam_k : |lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)| ≤ lam0 / 4 :=
              abs_lambdaRate_sub_le hq hq1lt hN hη0 hη1 hγ0 hγ hgood_k hnk hμ0 hδμ
                (hμstab ⟨k.1, by omega⟩)
            have hlam_le : lambdaRate q (ω ⟨k.1, by omega⟩) ≤ (5 / 4) * lam0 := by
              have := (abs_le.mp hlam_k).1
              linarith
            have hRk := abs_Rcoord_le hq hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ_le hNbig hnk v
            have hp_le : edgeDensity N (ω ⟨k.1, by omega⟩) ≤ edgeDensity N s0 :=
              edgeDensity_path_le hq0 hq1 s0 ω hsupp k.1 (by omega)
            have hRk_BR : |Rcoord q (ω ⟨k.1, by omega⟩) v| ≤ (5 / 4) * lam0 * BR := by
              have hfac_nonneg : 0 ≤ 2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε := by
                positivity
              have hbr_le :
                  ((2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) *
                      edgeDensity N (ω ⟨k.1, by omega⟩) * (N : ℝ) +
                    16 * (1 + γt) / q) ≤ BR := by
                dsimp only [BR, CR]
                have := mul_le_mul_of_nonneg_left hp_le hfac_nonneg
                have := mul_le_mul_of_nonneg_right this hNpos.le
                linarith
              have hlam_nonneg : 0 ≤ lambdaRate q (ω ⟨k.1, by omega⟩) := by
                unfold lambdaRate edgeDensity
                positivity
              have hBR_nonneg : 0 ≤ BR := by dsimp only [BR]; positivity
              calc |Rcoord q (ω ⟨k.1, by omega⟩) v|
                  ≤ lambdaRate q (ω ⟨k.1, by omega⟩) * BR :=
                    le_trans hRk (mul_le_mul_of_nonneg_left hbr_le hlam_nonneg)
                _ ≤ ((5 / 4) * lam0) * BR :=
                    mul_le_mul_of_nonneg_right hlam_le hBR_nonneg
            rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
            calc r ^ (m - 1 - k.1) * |Rcoord q (ω ⟨k.1, by omega⟩) v|
                ≤ r ^ (m - 1 - k.1) * ((5 / 4) * lam0 * BR) :=
                  mul_le_mul_of_nonneg_left hRk_BR (pow_nonneg hr0 _)
              _ = ((5 / 4) * lam0 * BR) * r ^ (m - 1 - k.1) := by ring
          calc |∑ k : Fin m, r ^ (m - 1 - k.1) * Rcoord q (ω ⟨k.1, by omega⟩) v|
              ≤ ∑ k : Fin m, |r ^ (m - 1 - k.1) * Rcoord q (ω ⟨k.1, by omega⟩) v| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin m, ((5 / 4) * lam0 * BR) * r ^ (m - 1 - k.1) :=
                Finset.sum_le_sum fun k _ => hterm k
            _ = ((5 / 4) * lam0 * BR) * (∑ k : Fin m, r ^ (m - 1 - k.1)) := by
                rw [← Finset.mul_sum]
            _ ≤ ((5 / 4) * lam0 * BR) * (1 / (1 - r)) := by
                have hBR_nonneg : 0 ≤ BR := by dsimp only [BR]; positivity
                exact mul_le_mul_of_nonneg_left (sum_pow_le_inv hr0 hr1 m) (by positivity)
            _ = (5 / 4) * BR := by
                have h1r : 1 - r = lam0 := by dsimp only [r]; ring
                rw [h1r]
                field_simp [hlam0_pos.ne']
        -- Combine all four pieces in `hduh`.
        have hsplit : (∑ k : Fin m,
            r ^ (m - 1 - k.1) *
              ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                  Wcoord (ω ⟨k.1, by omega⟩) v
                + Rcoord q (ω ⟨k.1, by omega⟩) v)) =
            (∑ k : Fin m, r ^ (m - 1 - k.1) *
              ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                Wcoord (ω ⟨k.1, by omega⟩) v)) +
            (∑ k : Fin m, r ^ (m - 1 - k.1) * Rcoord q (ω ⟨k.1, by omega⟩) v) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
        have hrm_le : r ^ m ≤ ρ ^ m := pow_le_pow_left₀ hr0 (by linarith) m
        have hC0_step : (1 / 4) * C0 + (5 / 4) * BR + tW ≤ C0 := by
          dsimp only [C0, BR]
          have hqterm : 0 ≤ (1 + γt) / q := by positivity
          have hq128 : 128 * (1 + γt) / q = 128 * ((1 + γt) / q) := by ring
          have hq16 : 16 * (1 + γt) / q = 16 * ((1 + γt) / q) := by ring
          linarith
        have hW0_nonneg : 0 ≤ |Wcoord (ω 0) v| := abs_nonneg _
        have hρm_nonneg : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
        rw [hduh]
        change |r ^ m * Wcoord (ω 0) v +
            (∑ k : Fin m, r ^ (m - 1 - k.1) *
              ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                  Wcoord (ω ⟨k.1, by omega⟩) v
                + Rcoord q (ω ⟨k.1, by omega⟩) v)) +
            (∑ k : Fin m, r ^ (m - 1 - k.1) *
              (Wcoord (ω ⟨k.1 + 1, by omega⟩) v - Wcoord (ω ⟨k.1, by omega⟩) v
                - OffendedVoterModel.Foundations.Probability.expect
                    (stepPMF q hq0 hq1 (ω ⟨k.1, by omega⟩))
                    (fun t => Wcoord t v - Wcoord (ω ⟨k.1, by omega⟩) v)))| ≤ _
        rw [hsplit]
        have htri1 := abs_add_le
          (r ^ m * Wcoord (ω 0) v +
            ((∑ k : Fin m, r ^ (m - 1 - k.1) *
              ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                Wcoord (ω ⟨k.1, by omega⟩) v)) +
            (∑ k : Fin m, r ^ (m - 1 - k.1) * Rcoord q (ω ⟨k.1, by omega⟩) v)))
          (∑ k : Fin m, r ^ (m - 1 - k.1) *
            (Wcoord (ω ⟨k.1 + 1, by omega⟩) v - Wcoord (ω ⟨k.1, by omega⟩) v
              - OffendedVoterModel.Foundations.Probability.expect
                  (stepPMF q hq0 hq1 (ω ⟨k.1, by omega⟩))
                  (fun t => Wcoord t v - Wcoord (ω ⟨k.1, by omega⟩) v)))
        have htri2 := abs_add_le
          (r ^ m * Wcoord (ω 0) v)
          ((∑ k : Fin m, r ^ (m - 1 - k.1) *
              ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                Wcoord (ω ⟨k.1, by omega⟩) v)) +
            (∑ k : Fin m, r ^ (m - 1 - k.1) * Rcoord q (ω ⟨k.1, by omega⟩) v))
        have htri3 := abs_add_le
          (∑ k : Fin m, r ^ (m - 1 - k.1) *
            ((lam0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
              Wcoord (ω ⟨k.1, by omega⟩) v))
          (∑ k : Fin m, r ^ (m - 1 - k.1) * Rcoord q (ω ⟨k.1, by omega⟩) v)
        have hinit : |r ^ m * Wcoord (ω 0) v| = r ^ m * |Wcoord (ω 0) v| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 m)]
        calc _ ≤ r ^ m * |Wcoord (ω 0) v| +
                ((2 / 3) * (ρ ^ m - r ^ m) * |Wcoord (ω 0) v| + (1 / 4) * C0) +
                (5 / 4) * BR + tW := by linarith
          _ = ((1 / 3) * r ^ m + (2 / 3) * ρ ^ m) * |Wcoord (ω 0) v| +
                ((1 / 4) * C0 + (5 / 4) * BR + tW) := by ring
          _ ≤ (2 * ρ ^ m) * |Wcoord (ω 0) v| + C0 := by
                have h1 : (1 / 3) * r ^ m + (2 / 3) * ρ ^ m ≤ 2 * ρ ^ m := by linarith
                have h2 := mul_le_mul_of_nonneg_right h1 hW0_nonneg
                linarith
          _ = 2 * ρ ^ m * |Wcoord (ω 0) v| + C0 := by ring
  have hfinal := hind n le_rfl
  dsimp only [C0, CR, ρ, lam0] at hfinal
  linarith

end OffendedVoterModel.Proof
