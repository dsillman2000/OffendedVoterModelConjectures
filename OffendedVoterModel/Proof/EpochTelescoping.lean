module

public import OffendedVoterModel.Proof.EpochMuPhiGenerator
public import OffendedVoterModel.Proof.EpochStopped

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Drift–martingale telescoping for matrix observables

Generic telescoping identity decomposing the endpoint difference of any matrix-valued
observable into the sum of conditional drifts and the sum of martingale increments,
together with its specialization to the stopped `φφᵀ` drift equation.
-/

/-- **Generic drift–martingale telescoping.** For any matrix-valued observable `f` and any
path, the sum of the conditional drifts plus the sum of the martingale increments equals
the endpoint difference. -/
theorem sum_drift_add_martingale_eq_boundary {N L : ℕ} (K : State N → PMF (State N))
    (f : State N → Matrix (Fin N) (Fin N) ℝ) (_s0 : State N)
    (ω : Fin (L + 1) → State N) :
    (∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω n.castSucc))
        (fun t => f t - f (ω n.castSucc)))
      + (∑ n : Fin L, ((f (ω n.succ) - f (ω n.castSucc)) -
          OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω n.castSucc))
            (fun t => f t - f (ω n.castSucc))))
      = f (ω (Fin.last L)) - f (ω 0) := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ n : Fin L,
      OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω n.castSucc))
        (fun t => f t - f (ω n.castSucc)) +
      ((f (ω n.succ) - f (ω n.castSucc)) -
        OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω n.castSucc))
          (fun t => f t - f (ω n.castSucc))) =
      f (ω n.succ) - f (ω n.castSucc) := fun n => by abel
  rw [Finset.sum_congr rfl (fun n _ => hterm n)]
  exact OffendedVoterModel.Proof.sum_sub_succ_castSucc L (fun k => f (ω k))

/-- **The `φφᵀ` drift equation.** The gated contraction drift is the endpoint difference,
the martingale sum, the `deltaL` error and the quadratic-variation drift, rescaled by
`(1−q)/(2qN)`. -/
theorem sum_phiMatrix_drift_eq {N L : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 0)
    {ε η γ γt : ℝ} (s0 : State N) (ω : Fin (L + 1) → State N) (hN : 0 < N)
    (_hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support) :
    ∑ n : Fin L,
        (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
         else ((1 - q) * edgeDensity N (ω n.castSucc) /
           (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) • phiMatrix (ω n.castSucc))
      = ((1 - q) / (2 * q * (N : ℝ))) •
          ( - (phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0))
            + (∑ n : Fin L, ((phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) -
                OffendedVoterModel.Foundations.Probability.expectMatrix
                  (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
                  (fun t => phiMatrix t - phiMatrix (ω n.castSucc))))
            - (q / 2) • (∑ n : Fin L,
                (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
                 else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) •
                   (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                        (edgeDensity N (ω n.castSucc)) * phiMatrix (ω n.castSucc) +
                     phiMatrix (ω n.castSucc) *
                       OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                        (edgeDensity N (ω n.castSucc)))))
            + (∑ n : Fin L,
                (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
                 else ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
                   (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N))) ) := by
  let stop := bootstrapStop q ε η γ γt N
  let K := stoppedStep q hq0 hq1 stop
  have htel := sum_drift_add_martingale_eq_boundary K phiMatrix s0 ω
  have hneg_drift :
      -(∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω n.castSucc))
          (fun t => phiMatrix t - phiMatrix (ω n.castSucc))) =
      -(phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0)) +
      (∑ n : Fin L, ((phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) -
        OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω n.castSucc))
          (fun t => phiMatrix t - phiMatrix (ω n.castSucc)))) := by
    rw [← htel]
    abel
  have hstep : ∀ n : Fin L,
      (if stop (ω n.castSucc) then 0
       else (q * edgeDensity N (ω n.castSucc) * (N : ℝ) /
         ((ω n.castSucc).discordantEdges.card : ℝ)) • phiMatrix (ω n.castSucc)) =
      -OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω n.castSucc))
          (fun t => phiMatrix t - phiMatrix (ω n.castSucc))
      - (q / 2) • (if stop (ω n.castSucc) then 0
          else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                (edgeDensity N (ω n.castSucc)) * phiMatrix (ω n.castSucc) +
              phiMatrix (ω n.castSucc) *
                OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                  (edgeDensity N (ω n.castSucc))))
      + (if stop (ω n.castSucc) then 0
          else ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)) := by
    intro n
    by_cases hs : stop (ω n.castSucc)
    · simp only [hs, ↓reduceIte, K, stoppedStep_of_stop q hq0 hq1 hs,
        smul_zero, sub_zero, add_zero]
      have hpure :
          OffendedVoterModel.Foundations.Probability.expectMatrix (PMF.pure (ω n.castSucc))
            (fun t => phiMatrix t - phiMatrix (ω n.castSucc)) = 0 := by
        ext i j
        simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect,
          Matrix.of_apply, Matrix.zero_apply, Matrix.sub_apply, PMF.pure_apply]
        exact Finset.sum_eq_zero (fun a _ => by split_ifs with h <;> simp [h])
      rw [hpure, neg_zero]
    · have hne : (ω n.castSucc).discordantEdges.Nonempty := by
        have hnotAbs : ¬ (ω n.castSucc).IsAbsorbed := fun habs => hs (Or.inl habs)
        exact Finset.nonempty_iff_ne_empty.mpr hnotAbs
      simp only [hs, ↓reduceIte, K, stoppedStep_of_not_stop q hq0 hq1 hs]
      rw [expect_stepPMF_phiMatrix_contraction q hq0 hq1 (ω n.castSucc) hne hN]
      rw [smul_smul]
      have hcoeff : q / 2 * (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) =
          q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) := by ring
      rw [hcoeff]
      abel
  have hsum_unscaled :
      (∑ n : Fin L,
        if stop (ω n.castSucc) then 0
        else (q * edgeDensity N (ω n.castSucc) * (N : ℝ) /
          ((ω n.castSucc).discordantEdges.card : ℝ)) • phiMatrix (ω n.castSucc)) =
      -(phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0))
      + (∑ n : Fin L, ((phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) -
          OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω n.castSucc))
            (fun t => phiMatrix t - phiMatrix (ω n.castSucc))))
      - (q / 2) • (∑ n : Fin L,
          if stop (ω n.castSucc) then 0
          else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                (edgeDensity N (ω n.castSucc)) * phiMatrix (ω n.castSucc) +
              phiMatrix (ω n.castSucc) *
                OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                  (edgeDensity N (ω n.castSucc))))
      + (∑ n : Fin L,
          if stop (ω n.castSucc) then 0
          else ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)) := by
    rw [Finset.sum_congr rfl (fun n _ => hstep n)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
    rw [hneg_drift]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← hsum_unscaled, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
  · simp [stop, hs]
  · simp only [stop, hs, ↓reduceIte, smul_smul]
    congr 1
    field_simp [hq, hNne]

end OffendedVoterModel.Proof
