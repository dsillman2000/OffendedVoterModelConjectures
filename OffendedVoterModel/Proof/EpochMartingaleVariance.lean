module

public import OffendedVoterModel.Proof.EpochLoewner

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Conditional second moment of the `φφᵀ` martingale
-/

lemma norm_expectMatrix_le_of_bound {α : Type*} [Fintype α] {d : ℕ}
    (μ : PMF α) (f : α → Matrix (Fin d) (Fin d) ℝ) (R : ℝ)
    (hbound : ∀ t, t ∈ μ.support → ‖f t‖ ≤ R) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix μ f‖ ≤ R := by
  rw [OffendedVoterModel.Foundations.Probability.expectMatrix_eq_sum]
  calc ‖∑ t, (μ t).toReal • f t‖
      ≤ ∑ t, ‖(μ t).toReal • f t‖ := norm_sum_le _ _
    _ ≤ ∑ t, R * (μ t).toReal := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hc : 0 ≤ (μ t).toReal := ENNReal.toReal_nonneg
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
        by_cases hmem : t ∈ μ.support
        · have hf := hbound t hmem
          nlinarith [hc, hf]
        · have hz : (μ t).toReal = 0 := by
            rw [ENNReal.toReal_eq_zero_iff]
            exact Or.inl ((PMF.apply_eq_zero_iff μ t).mpr hmem)
          rw [hz]
          simp
    _ = R := by
        rw [← Finset.mul_sum]
        have hsum : ∑ t : α, (μ t).toReal = 1 := by
          simpa [OffendedVoterModel.Foundations.Probability.massOf] using
            OffendedVoterModel.Foundations.Probability.massOf_univ μ
        rw [hsum, mul_one]

/-- The `φφᵀ` martingale increment: the one-step change minus its conditional mean. -/
@[expose] noncomputable def phiMartingale {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) : Matrix (Fin N) (Fin N) ℝ :=
  (phiMatrix t - phiMatrix s) -
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t' => phiMatrix t' - phiMatrix s)

/-- **Conditional second moment of the `φφᵀ` martingale.** -/
theorem norm_expectMatrix_phiMartingale_sq_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 1 ≤ N) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t)‖ ≤
      16384 * (N : ℝ) := by
  let _ := hne
  set R : ℝ := 16 * Real.sqrt (N : ℝ) + 16
  have hR_nonneg : 0 ≤ R := by positivity
  set D : Matrix (Fin N) (Fin N) ℝ :=
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t' => phiMatrix t' - phiMatrix s)
  have hD : ‖D‖ ≤ R :=
    norm_expectMatrix_le_of_bound (stepPMF q hq0 hq1 s)
      (fun t' => phiMatrix t' - phiMatrix s) R
      (fun t' ht' => norm_phiMatrix_diff_le q hq0 hq1 s t' ht')
  have hM : ∀ t, t ∈ (stepPMF q hq0 hq1 s).support →
      ‖phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t‖ ≤ (2 * R) ^ 2 := by
    intro t ht
    have hdiff : ‖phiMatrix t - phiMatrix s‖ ≤ R :=
      norm_phiMatrix_diff_le q hq0 hq1 s t ht
    have hmt : ‖phiMartingale q hq0 hq1 s t‖ ≤ 2 * R := by
      unfold phiMartingale
      calc ‖(phiMatrix t - phiMatrix s) - D‖
          ≤ ‖phiMatrix t - phiMatrix s‖ + ‖D‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hdiff hD
        _ = 2 * R := by ring
    calc ‖phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t‖
        ≤ ‖phiMartingale q hq0 hq1 s t‖ * ‖phiMartingale q hq0 hq1 s t‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (2 * R) * (2 * R) := by gcongr
      _ = (2 * R) ^ 2 := by ring
  have hexp : ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t)‖ ≤ (2 * R) ^ 2 :=
    norm_expectMatrix_le_of_bound (stepPMF q hq0 hq1 s)
      (fun t => phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t) ((2 * R) ^ 2) hM
  refine hexp.trans ?_
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    nlinarith [Real.sqrt_nonneg (N : ℝ), hsq, hN1]
  have hR_def : R = 16 * Real.sqrt (N : ℝ) + 16 := rfl
  nlinarith [hsq, hsqrt_le, hN1, hR_def]

end OffendedVoterModel.Proof
