module

public import OffendedVoterModel.Proof.EpochMuPhiVariance

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Path-level scaled conditional second moment for the `φφᵀ` martingale
-/

/-- `expectMatrix` commutes with a constant scalar. -/
theorem expectMatrix_const_smul {α : Type*} [Fintype α] {N : ℕ} (μ : PMF α) (c : ℝ)
    (f : α → Matrix (Fin N) (Fin N) ℝ) :
    OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun a => c • f a) =
      c • OffendedVoterModel.Foundations.Probability.expectMatrix μ f := by
  ext i j
  simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **Path-level scaled `V_φφ`.** With the drift-equation scaling `c = (1−q)/(2qN)`, the
cumulative conditional second moment of the scaled `φφᵀ` martingale is at most
`L c² (16384 N) = O((1−q)² L/(q² N))`. -/
theorem norm_sum_scaled_phiMartingale_sq_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ≠ 0) (hN : 1 ≤ N) (L : ℕ) (s0 : State N) (ω : Fin (L + 1) → State N) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
      (fun t' =>
        (((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 (ω n.castSucc) t') *
        (((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 (ω n.castSucc) t'))‖ ≤
      (L : ℝ) * ((1 - q) / (2 * q * (N : ℝ))) ^ 2 * (16384 * (N : ℝ)) := by
  let _ := hq
  let _ := s0
  set c : ℝ := (1 - q) / (2 * q * (N : ℝ))
  calc
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
        (fun t' =>
          (c • phiMartingale q hq0 hq1 (ω n.castSucc) t') *
          (c • phiMartingale q hq0 hq1 (ω n.castSucc) t'))‖
      ≤ ∑ n : Fin L,
          ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
            (fun t' =>
              (c • phiMartingale q hq0 hq1 (ω n.castSucc) t') *
              (c • phiMartingale q hq0 hq1 (ω n.castSucc) t'))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n : Fin L, c ^ 2 * (16384 * (N : ℝ)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hmul :
            (fun t' =>
              (c • phiMartingale q hq0 hq1 (ω n.castSucc) t') *
              (c • phiMartingale q hq0 hq1 (ω n.castSucc) t')) =
            (fun t' =>
              (c * c) • (phiMartingale q hq0 hq1 (ω n.castSucc) t' *
                phiMartingale q hq0 hq1 (ω n.castSucc) t')) := by
          funext t'
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hmul, expectMatrix_const_smul, norm_smul, Real.norm_eq_abs, abs_mul_self, ← sq]
        by_cases hne : (ω n.castSucc).discordantEdges.Nonempty
        · exact mul_le_mul_of_nonneg_left
            (norm_expectMatrix_phiMartingale_sq_le q hq0 hq1 (ω n.castSucc) hne hN)
            (sq_nonneg c)
        · have hstep : stepPMF q hq0 hq1 (ω n.castSucc) = PMF.pure (ω n.castSucc) := by
            simp [stepPMF, hne]
          have hzero :
              OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
                (fun t' =>
                  phiMartingale q hq0 hq1 (ω n.castSucc) t' *
                  phiMartingale q hq0 hq1 (ω n.castSucc) t') = 0 := by
            ext i j
            simp [hstep, phiMartingale, OffendedVoterModel.Foundations.Probability.expectMatrix,
              OffendedVoterModel.Foundations.Probability.expect_pure, Matrix.mul_apply]
          rw [hzero, norm_zero, mul_zero]
          positivity
    _ = (L : ℝ) * c ^ 2 * (16384 * (N : ℝ)) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end OffendedVoterModel.Proof
