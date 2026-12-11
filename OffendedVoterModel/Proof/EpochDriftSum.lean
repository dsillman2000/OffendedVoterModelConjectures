module

public import OffendedVoterModel.Proof.EpochDriftSharp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# Aggregate drift decomposition over an epoch

Sums the sharp one-step drift decomposition `epochDrift_eq_decomp` over an epoch of
length `L`, gated by `bootstrapStop`.
-/

/-- **Aggregate drift decomposition.** Summing the sharp one-step decomposition over an
epoch splits the gated drift sum into the rank-two spin sum and the `E_good` sum. -/
theorem sum_epochDrift_eq_decomp {N L : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (s0 : State N) (ω : Fin (L + 1) → State N) :
    (∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else epochDrift q (ω n.castSucc))
      = - (∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
            else ((1 - q) * edgeDensity N (ω n.castSucc) /
                (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
              (phiMatrix (ω n.castSucc) + stateMeanSpin (ω n.castSucc) •
                (OffendedVoterModel.Proof.SpinProduct.rankOne
                    (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec (ω n.castSucc)) +
                  OffendedVoterModel.Proof.SpinProduct.rankOne
                    (statePhiVec (ω n.castSucc)) (OffendedVoterModel.Proof.SpinProduct.onesVec N))))
        + (∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
            else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
              driftEgood (ω n.castSucc)) := by
  have _ := hq0
  have _ := hq1
  have _ := s0
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : bootstrapStop q ε η γ γt N (ω n.castSucc)
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact epochDrift_eq_decomp q (ω n.castSucc)

end OffendedVoterModel.Proof
