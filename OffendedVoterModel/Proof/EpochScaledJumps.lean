module

public import OffendedVoterModel.Proof.EpochMuPhiMatrix

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Scaled jump bounds (L5)

The drift-equation scalings turn the unscaled jumps into the paper's
`O((1−q)/(q√N))` and `O((1−q)/(qN))` budgets.
-/

/-- **Scaled `φφᵀ` jump.** With the drift-equation scaling `c = (1−q)/(2qN)`, one
supported step changes the scaled spin-product martingale by at most
`c (16√N + 16) ≤ 16(1−q)(√N+1)/(qN) = O((1−q)/(q√N))`. -/
theorem norm_scaled_phiMartingale_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 s t‖ ≤
      ((1 - q) / (2 * q * (N : ℝ))) * (32 * Real.sqrt (N : ℝ) + 32) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_phiMartingale_le q hq0 hq1 s t ht) (by positivity)

/-- **Scaled `μ φ_i` jump.** With the drift-equation scaling `c' = (1−q)/(qN)`, one
supported step off the stopping region changes `c' μ φ_i` by at most
`c' · 14/(εη(1−η)) = O((1−q)/(qN))`. -/
theorem norm_scaled_incMuPhi_le {N : ℕ} {q γ γt ε η : ℝ} {s t : State N}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hs : ¬ bootstrapStop q ε η γ γt N s)
    (ht : t ∈ (stepPMF q hq0 hq1 s).support) (i : Fin N) :
    ‖((1 - q) / (q * (N : ℝ))) • incMuPhi q i s t‖ ≤
      ((1 - q) / (q * (N : ℝ))) * (14 * (ε * η * (1 - η))⁻¹) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (norm_incMuPhi_le_uniform hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig hs ht i) (by positivity)

end OffendedVoterModel.Proof
