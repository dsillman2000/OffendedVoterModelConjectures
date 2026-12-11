module

public import OffendedVoterModel.Proof.EpochDriftEgoodSum

open scoped BigOperators Matrix Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# Endpoint boundary bounds for epoch drift

Provides uniform endpoint bounds on `phiMatrix t - phiMatrix s` in L2 operator norm
and on `stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i`.
-/

/-- **Endpoint boundary for the `φφᵀ` drift.** -/
theorem norm_phiMatrix_sub_le {N : ℕ} (hN : 0 < N) (s t : State N) :
    ‖phiMatrix t - phiMatrix s‖ ≤ 8 * (N : ℝ) := by
  have h1 : ‖phiMatrix t - phiMatrix s‖ ≤ ‖phiMatrix t‖ + ‖phiMatrix s‖ := norm_sub_le _ _
  have ht : ‖phiMatrix t‖ ≤ 4 * (N : ℝ) := norm_phiMatrix_le t hN
  have hs : ‖phiMatrix s‖ ≤ 4 * (N : ℝ) := norm_phiMatrix_le s hN
  linarith

/-- **Endpoint boundary for the `μ φ_i` drift.** -/
theorem abs_muPhi_sub_le {N : ℕ} (hN : 0 < N) (s t : State N) (i : Fin N) :
    |stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i| ≤ 4 := by
  have h1 :
      |stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i| ≤
        |stateMeanSpin t * statePhiVec t i| + |stateMeanSpin s * statePhiVec s i| :=
    abs_sub _ _
  have hbound : ∀ u : State N, |stateMeanSpin u * statePhiVec u i| ≤ 2 := by
    intro u
    rw [abs_mul]
    have hμ : |stateMeanSpin u| ≤ 1 := abs_stateMeanSpin_le u hN
    have hφ : |statePhiVec u i| ≤ 2 := abs_statePhiVec_le u hN i
    calc
      |stateMeanSpin u| * |statePhiVec u i| ≤ 1 * 2 :=
        mul_le_mul hμ hφ (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  linarith [hbound t, hbound s]

end OffendedVoterModel.Proof
