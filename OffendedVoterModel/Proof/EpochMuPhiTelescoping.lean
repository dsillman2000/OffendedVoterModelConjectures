module

public import OffendedVoterModel.Proof.EpochTelescoping

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Drift–martingale telescoping for `μ φ`

Telescoping identity specializing the scalar drift–martingale decomposition to the
stopped `μ φ_i` observable.
-/

/-- **The `μ φ` drift equation.** The gated contraction drift of `μ φ_i` equals the
endpoint difference, the martingale sum, the `deltaL` error and the quadratic-variation
drift, rescaled by `(1−q)/(qN)`. -/
theorem sum_muPhi_drift_eq {N L : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 0)
    {ε η γ γt : ℝ} (s0 : State N) (ω : Fin (L + 1) → State N) (hN : 0 < N) (i : Fin N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support) :
    ∑ n : Fin L,
        (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
         else ((1 - q) * edgeDensity N (ω n.castSucc) /
           (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
           (stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i))
      = ((1 - q) / (q * (N : ℝ))) *
          ( - (stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
                stateMeanSpin (ω 0) * statePhiVec (ω 0) i)
            + (∑ n : Fin L,
                ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
                    stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) -
                  OffendedVoterModel.Foundations.Probability.expect
                    (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
                    (fun t => stateMeanSpin t * statePhiVec t i -
                      stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)))
            - (q / 2) * (∑ n : Fin L,
                (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
                 else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                   (stateMeanSpin (ω n.castSucc) *
                     (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                        (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)))
            + (∑ n : Fin L,
                (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
                 else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
                   (discDeg (ω n.castSucc) i -
                     (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ)))) ) := by
  let _ := hsupp
  let stop := bootstrapStop q ε η γ γt N
  let K := stoppedStep q hq0 hq1 stop
  have htel :
      (∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expect (K (ω n.castSucc))
          (fun t => stateMeanSpin t * statePhiVec t i -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i))
        + (∑ n : Fin L,
            ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
                stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) -
              OffendedVoterModel.Foundations.Probability.expect (K (ω n.castSucc))
                (fun t => stateMeanSpin t * statePhiVec t i -
                  stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)))
        = stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
            stateMeanSpin (ω 0) * statePhiVec (ω 0) i := by
    rw [← Finset.sum_add_distrib]
    simp only [add_sub_cancel]
    exact OffendedVoterModel.Proof.sum_sub_succ_castSucc L
      (fun k => stateMeanSpin (ω k) * statePhiVec (ω k) i)
  have hneg_drift :
      -(∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expect (K (ω n.castSucc))
          (fun t => stateMeanSpin t * statePhiVec t i -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)) =
      -(stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
          stateMeanSpin (ω 0) * statePhiVec (ω 0) i) +
      (∑ n : Fin L,
          ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
              stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) -
            OffendedVoterModel.Foundations.Probability.expect (K (ω n.castSucc))
              (fun t => stateMeanSpin t * statePhiVec t i -
                stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i))) := by
    linarith
  have hstep : ∀ n : Fin L,
      (if stop (ω n.castSucc) then 0
       else (q * edgeDensity N (ω n.castSucc) * (N : ℝ) /
         (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
         (stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)) =
      -OffendedVoterModel.Foundations.Probability.expect (K (ω n.castSucc))
          (fun t => stateMeanSpin t * statePhiVec t i -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)
      - (q / 2) * (if stop (ω n.castSucc) then 0
          else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (stateMeanSpin (ω n.castSucc) *
              (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                 (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i))
      + (if stop (ω n.castSucc) then 0
          else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
            (discDeg (ω n.castSucc) i -
              (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))) := by
    intro n
    by_cases hs : stop (ω n.castSucc)
    · simp only [hs, ↓reduceIte, K, stoppedStep_of_stop q hq0 hq1 hs,
        mul_zero, sub_zero, add_zero]
      have hpure :
          OffendedVoterModel.Foundations.Probability.expect (PMF.pure (ω n.castSucc))
            (fun t => stateMeanSpin t * statePhiVec t i -
              stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) = 0 := by
        simp only [OffendedVoterModel.Foundations.Probability.expect, PMF.pure_apply]
        exact Finset.sum_eq_zero (fun a _ => by split_ifs with h <;> simp [h])
      rw [hpure, neg_zero]
    · have hne : (ω n.castSucc).discordantEdges.Nonempty := by
        have hnotAbs : ¬ (ω n.castSucc).IsAbsorbed := fun habs => hs (Or.inl habs)
        exact Finset.nonempty_iff_ne_empty.mpr hnotAbs
      simp only [hs, ↓reduceIte, K, stoppedStep_of_not_stop q hq0 hq1 hs]
      rw [expect_stepPMF_muPhi_contraction q hq0 hq1 (ω n.castSucc) hne hN i]
      ring
  have hsum_unscaled :
      (∑ n : Fin L,
        if stop (ω n.castSucc) then 0
        else (q * edgeDensity N (ω n.castSucc) * (N : ℝ) /
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
          (stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)) =
      -(stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
          stateMeanSpin (ω 0) * statePhiVec (ω 0) i)
      + (∑ n : Fin L,
          ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
              stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) -
            OffendedVoterModel.Foundations.Probability.expect (K (ω n.castSucc))
              (fun t => stateMeanSpin t * statePhiVec t i -
                stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)))
      - (q / 2) * (∑ n : Fin L,
          if stop (ω n.castSucc) then 0
          else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (stateMeanSpin (ω n.castSucc) *
              (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                 (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i))
      + (∑ n : Fin L,
          if stop (ω n.castSucc) then 0
          else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
            (discDeg (ω n.castSucc) i -
              (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))) := by
    rw [Finset.sum_congr rfl (fun n _ => hstep n)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hneg_drift]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← hsum_unscaled, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
  · simp [stop, hs]
  · simp only [stop, hs, ↓reduceIte]
    field_simp [hq, hNne]

end OffendedVoterModel.Proof
