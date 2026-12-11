module

public import OffendedVoterModel.Proof.EpochDiscordantDecomp
public import OffendedVoterModel.Proof.EpochGenerator
public import OffendedVoterModel.Proof.EpochStructure

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Matrix drift decomposition for the discordant adjacency

Decomposes `discAdjMatrix s - (d / C) • onesMatrix N` as the negative of
`(p / 2) • (phiMatrix s + μ • (1 φᵀ + φ 1ᵀ))` plus an error of operator norm
`O((γ + 1 / N) p N)` on a good graph.
-/

private theorem rankOne_apply {N : ℕ} (w v : Fin N → ℝ) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.rankOne w v i j = w i * v j := by
  have h := congrFun (congrFun
    (OffendedVoterModel.Proof.SpinProduct.hadamard_rankOne (Matrix.of fun _ _ : Fin N => (1 : ℝ)) w v) i) j
  simpa [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h

private theorem spinVec_eq_mean_add_phi {N : ℕ} (s : State N) (i : Fin N) :
    spinVec s i = stateMeanSpin s + statePhiVec s i := by
  simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
    OffendedVoterModel.Proof.SpinProduct.onesVec]

private theorem norm_onesMatrix_le {N : ℕ} : ‖onesMatrix N‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius _).trans ?_
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  simp [onesMatrix, sq]

private theorem norm_diagonal_spinVec_le {N : ℕ} (s : State N) :
    ‖Matrix.diagonal (spinVec s)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  unfold spinVec
  split_ifs <;> norm_num

private theorem abs_quadForm_spinVec_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (s : State N) :
    |∑ i : Fin N, ∑ j : Fin N, M i j * (spinVec s i * spinVec s j)| ≤ ‖M‖ * (N : ℝ) := by
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (spinVec s)
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (M *ᵥ x.ofLp)
  have hinner :
      ∑ i : Fin N, ∑ j : Fin N, M i j * (spinVec s i * spinVec s j) =
        @inner ℝ _ _ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, y, x, Matrix.mulVec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hinner]
  have hcs : |@inner ℝ _ _ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have hop : ‖y‖ ≤ ‖M‖ * ‖x‖ := Matrix.l2_opNorm_mulVec M x
  have hnorm_sq : ‖x‖ ^ 2 = (N : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : Fin N, ‖x.ofLp i‖ ^ 2 = 1 := by
      intro i
      change |spinVec s i| ^ 2 = 1
      unfold spinVec
      split_ifs <;> norm_num
    simp_rw [h1]
    simp
  calc |@inner ℝ _ _ x y|
      ≤ ‖x‖ * ‖y‖ := hcs
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring
    _ = ‖M‖ * (N : ℝ) := by rw [hnorm_sq]

private theorem stateMeanSpin_sq_le_one {N : ℕ} (s : State N) (hN : 0 < N) :
    (stateMeanSpin s) ^ 2 ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : |∑ i : Fin N, spinVec s i| ≤ (N : ℝ) := by
    calc |∑ i : Fin N, spinVec s i|
        ≤ ∑ i : Fin N, |spinVec s i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold spinVec
          split_ifs <;> norm_num
      _ = (N : ℝ) := by simp
  have habs : |stateMeanSpin s| ≤ 1 := by
    unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
    rw [abs_mul, abs_inv, abs_of_pos hNpos]
    rw [inv_mul_le_iff₀ hNpos, mul_one]
    exact hsum
  nlinarith [abs_nonneg (stateMeanSpin s), sq_abs (stateMeanSpin s)]

private theorem discAdj_decomp_eq {N : ℕ} (s : State N) :
    discAdjMatrix s -
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N +
        (edgeDensity N s / 2) •
          (phiMatrix s + stateMeanSpin s •
            (OffendedVoterModel.Proof.SpinProduct.rankOne
                (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
              OffendedVoterModel.Proof.SpinProduct.rankOne
                (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N))) =
      (1 / 2 : ℝ) •
        ((adjMatrix s - edgeDensity N s • onesMatrix N) -
          Matrix.diagonal (spinVec s) * (adjMatrix s - edgeDensity N s • onesMatrix N) *
            Matrix.diagonal (spinVec s)) +
      ((edgeDensity N s / 2) * (1 - (stateMeanSpin s) ^ 2) -
          (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N := by
  rw [discAdjMatrix_eq_half_sub_conj, phiMatrix_eq_rankOne]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, rankOne_apply, onesMatrix, Matrix.of_apply,
    OffendedVoterModel.Proof.SpinProduct.onesVec, smul_eq_mul]
  have hi := spinVec_eq_mean_add_phi s i
  have hj := spinVec_eq_mean_add_phi s j
  rw [hi, hj]
  ring

private theorem abs_scalar_density_diff_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (hN : 2 ≤ N) (h : GoodGraph N γ γt s) :
    |(edgeDensity N s / 2) * (1 - (stateMeanSpin s) ^ 2) -
        (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)| ≤
      (1 + γ * (N : ℝ)) * edgeDensity N s / (2 * ((N : ℝ) - 1)) := by
  set p := edgeDensity N s
  set μ := stateMeanSpin s
  set d := (s.discordantEdges.card : ℝ)
  set C := (Nat.choose N 2 : ℝ)
  set Δ : Matrix (Fin N) (Fin N) ℝ := adjMatrix s - p • onesMatrix N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hCeq : 2 * C = (N : ℝ) * ((N : ℝ) - 1) := by
    dsimp [C]
    rw [Nat.cast_choose_two]
    ring
  have hCpos : 0 < C := by
    have : 0 < 2 * C := by rw [hCeq]; positivity
    linarith
  have hp0 : 0 ≤ p := by
    dsimp [p, edgeDensity]
    exact div_nonneg (Nat.cast_nonneg _) hCpos.le
  have hE : (s.edges.card : ℝ) = p * C := by
    dsimp [p, edgeDensity]
    exact (div_mul_cancel₀ _ hCpos.ne').symm
  have hmean : (∑ i : Fin N, spinVec s i) = (N : ℝ) * μ := by
    dsimp [μ, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin]
    rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j * (spinVec s i * spinVec s j)) =
        p * ((N : ℝ) * μ) ^ 2 +
          ∑ i : Fin N, ∑ j : Fin N, Δ i j * (spinVec s i * spinVec s j) := by
    rw [← hmean]
    have hpt : ∀ i j : Fin N,
        adjMatrix s i j * (spinVec s i * spinVec s j) =
          p * (spinVec s i * spinVec s j) + Δ i j * (spinVec s i * spinVec s j) := by
      intro i j
      simp only [Δ, onesMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  set Q := ∑ i : Fin N, ∑ j : Fin N, Δ i j * (spinVec s i * spinVec s j)
  have hident : 4 * C * ((p / 2) * (1 - μ ^ 2) - d / C) = p * (N : ℝ) * μ ^ 2 + Q := by
    have hdc := sum_adjMatrix_spinProd s
    have h4d : 4 * d = 2 * (p * C) - (p * ((N : ℝ) * μ) ^ 2 + Q) := by
      linarith [hdc, hE, hsplit]
    have h1 : 4 * C * ((p / 2) * (1 - μ ^ 2) - d / C) = 2 * C * p * (1 - μ ^ 2) - 4 * d := by
      field_simp [hCpos.ne']
      ring
    rw [h1, h4d]
    calc 2 * C * p * (1 - μ ^ 2) - (2 * (p * C) - (p * ((N : ℝ) * μ) ^ 2 + Q))
        = p * μ ^ 2 * ((N : ℝ) ^ 2 - 2 * C) + Q := by ring
      _ = p * μ ^ 2 * ((N : ℝ) ^ 2 - (N : ℝ) * ((N : ℝ) - 1)) + Q := by rw [hCeq]
      _ = p * (N : ℝ) * μ ^ 2 + Q := by ring
  have hQ : |Q| ≤ γ * p * (N : ℝ) ^ 2 := by
    have h1 := abs_quadForm_spinVec_le Δ s
    have h2 : ‖Δ‖ ≤ γ * p * (N : ℝ) := h.2
    calc |Q| ≤ ‖Δ‖ * (N : ℝ) := h1
      _ ≤ (γ * p * (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_right h2 hNpos.le
      _ = γ * p * (N : ℝ) ^ 2 := by ring
  have hμ2 : μ ^ 2 ≤ 1 := stateMeanSpin_sq_le_one s (by omega)
  have hbound : 4 * C * |(p / 2) * (1 - μ ^ 2) - d / C| ≤ (1 + γ * (N : ℝ)) * p * (N : ℝ) := by
    have h4Cpos : 0 < 4 * C := by positivity
    rw [← abs_of_pos h4Cpos, ← abs_mul, hident]
    calc |p * (N : ℝ) * μ ^ 2 + Q|
        ≤ |p * (N : ℝ) * μ ^ 2| + |Q| := abs_add_le _ _
      _ = p * (N : ℝ) * μ ^ 2 + |Q| := by
          rw [abs_of_nonneg (by positivity)]
      _ ≤ p * (N : ℝ) * 1 + γ * p * (N : ℝ) ^ 2 := by
          have hterm : p * (N : ℝ) * μ ^ 2 ≤ p * (N : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hμ2 (by positivity)
          linarith
      _ = (1 + γ * (N : ℝ)) * p * (N : ℝ) := by ring
  have h4Ceq : 4 * C = (N : ℝ) * (2 * ((N : ℝ) - 1)) := by linarith [hCeq]
  rw [h4Ceq] at hbound
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((N : ℝ) - 1))]
  have hmul :
      (N : ℝ) * (|(p / 2) * (1 - μ ^ 2) - d / C| * (2 * ((N : ℝ) - 1))) ≤
        (N : ℝ) * ((1 + γ * (N : ℝ)) * p) := by
    linarith [hbound]
  exact le_of_mul_le_mul_left hmul hNpos

/-- **Matrix drift decomposition.** The deviation of the discordant adjacency from the
uniform density matrix is the negative of `(p/2)(φφᵀ + μ(1φᵀ + φ1ᵀ))` up to an error of
operator norm `O((γ + 1/N) p N)`. -/
theorem norm_discAdj_decomp_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (hN : 2 ≤ N) (h : GoodGraph N γ γt s) (hγ : 0 ≤ γ) :
    ‖discAdjMatrix s -
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N +
        (edgeDensity N s / 2) •
          (phiMatrix s + stateMeanSpin s •
            (OffendedVoterModel.Proof.SpinProduct.rankOne
                (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
              OffendedVoterModel.Proof.SpinProduct.rankOne
                (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N)))‖
      ≤ 4 * (γ + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) := by
  rw [discAdj_decomp_eq]
  set p := edgeDensity N s
  set Δ : Matrix (Fin N) (Fin N) ℝ := adjMatrix s - p • onesMatrix N
  set S : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (spinVec s)
  set c : ℝ := (p / 2) * (1 - (stateMeanSpin s) ^ 2) -
      (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hp0 : 0 ≤ p := by
    dsimp [p, edgeDensity]
    exact div_nonneg (Nat.cast_nonneg _) hCpos.le
  have hS : ‖S‖ ≤ 1 := norm_diagonal_spinVec_le s
  have hΔ : ‖Δ‖ ≤ γ * p * (N : ℝ) := h.2
  have hterm1 : ‖(1 / 2 : ℝ) • (Δ - S * Δ * S)‖ ≤ γ * p * (N : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hconj : ‖S * Δ * S‖ ≤ ‖Δ‖ := by
      calc ‖S * Δ * S‖
          ≤ ‖S * Δ‖ * ‖S‖ := norm_mul_le _ _
        _ ≤ (‖S‖ * ‖Δ‖) * ‖S‖ := by
            gcongr
            exact norm_mul_le _ _
        _ ≤ (1 * ‖Δ‖) * 1 := by gcongr
        _ = ‖Δ‖ := by ring
    have hsub : ‖Δ - S * Δ * S‖ ≤ ‖Δ‖ + ‖S * Δ * S‖ := norm_sub_le _ _
    linarith
  have hterm2 : ‖c • onesMatrix N‖ ≤ (1 + γ * (N : ℝ)) * p := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc : |c| ≤ (1 + γ * (N : ℝ)) * p / (2 * ((N : ℝ) - 1)) :=
      abs_scalar_density_diff_le hN h
    have hJ : ‖onesMatrix N‖ ≤ (N : ℝ) := norm_onesMatrix_le
    have hratio : (N : ℝ) / (2 * ((N : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc |c| * ‖onesMatrix N‖
        ≤ ((1 + γ * (N : ℝ)) * p / (2 * ((N : ℝ) - 1))) * (N : ℝ) := by gcongr
      _ = ((1 + γ * (N : ℝ)) * p) * ((N : ℝ) / (2 * ((N : ℝ) - 1))) := by ring
      _ ≤ ((1 + γ * (N : ℝ)) * p) * 1 := by
          gcongr
      _ = (1 + γ * (N : ℝ)) * p := by ring
  have hsum_le : γ * p * (N : ℝ) + (1 + γ * (N : ℝ)) * p ≤
      4 * (γ + 1 / (N : ℝ)) * p * (N : ℝ) := by
    have hinv : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hNpos.ne']
    have hrhs : 4 * (γ + 1 / (N : ℝ)) * p * (N : ℝ) =
        4 * γ * p * (N : ℝ) + 4 * p := by
      calc 4 * (γ + 1 / (N : ℝ)) * p * (N : ℝ)
          = 4 * γ * p * (N : ℝ) + 4 * p * ((1 / (N : ℝ)) * (N : ℝ)) := by ring
        _ = 4 * γ * p * (N : ℝ) + 4 * p := by rw [hinv]; ring
    rw [hrhs]
    nlinarith [mul_nonneg hγ hp0]
  calc ‖(1 / 2 : ℝ) • (Δ - S * Δ * S) + c • onesMatrix N‖
      ≤ ‖(1 / 2 : ℝ) • (Δ - S * Δ * S)‖ + ‖c • onesMatrix N‖ := norm_add_le _ _
    _ ≤ γ * p * (N : ℝ) + (1 + γ * (N : ℝ)) * p := add_le_add hterm1 hterm2
    _ ≤ 4 * (γ + 1 / (N : ℝ)) * p * (N : ℝ) := hsum_le

end OffendedVoterModel.Proof
