module

public import OffendedVoterModel.Proof.EpochMuStability

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Coordinatewise `μφ` Freedman tail with the sharp variance

Provides the gated sharp path-level variance bound and the resulting coordinatewise
Freedman tail bound for the scaled `μφ` martingale.
-/

/-- **Gated sharp path-level variance.** The sharp coordinatewise variance bound
`norm_sum_scaled_incMuPhi_sq_le_cubic` holds for every supported path, because stopped
steps contribute zero. -/
theorem norm_sum_scaled_incMuPhi_sq_cubic_gated {N : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 0) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (s0 : State N) (ω : Fin (L + 1) → State N) (i : Fin N) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
        (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => ((1 - q) / (q * (N : ℝ))) • incMuPhi q i s t')
            (ω n.castSucc) t' *
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => ((1 - q) / (q * (N : ℝ))) • incMuPhi q i s t')
            (ω n.castSucc) t')‖
      ≤ muPhiCoordConst ε η * (1 - q) ^ 2 * (L : ℝ) / (q * (N : ℝ) ^ 3) := by
  let _ := hγt0; let _ := s0
  set c : ℝ := (1 - q) / (q * (N : ℝ))
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1mη : 0 < 1 - η := by linarith
  have hconst_nonneg : 0 ≤ muPhiCoordConst ε η := by
    unfold muPhiCoordConst
    positivity
  have hB : 0 ≤ c ^ 2 * ((q / (N : ℝ)) * muPhiCoordConst ε η) := by
    positivity
  calc
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
        (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => c • incMuPhi q i s t') (ω n.castSucc) t' *
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => c • incMuPhi q i s t') (ω n.castSucc) t')‖
      ≤ ∑ n : Fin L,
          ‖OffendedVoterModel.Foundations.Probability.expectMatrix
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
            (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N)
                (fun s t' => c • incMuPhi q i s t') (ω n.castSucc) t' *
              stoppedIncrement (bootstrapStop q ε η γ γt N)
                (fun s t' => c • incMuPhi q i s t') (ω n.castSucc) t')‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n : Fin L, c ^ 2 * ((q / (N : ℝ)) * muPhiCoordConst ε η) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
        · have hzero : OffendedVoterModel.Foundations.Probability.expectMatrix
              (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
              (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N)
                  (fun s t' => c • incMuPhi q i s t') (ω n.castSucc) t' *
                stoppedIncrement (bootstrapStop q ε η γ γt N)
                  (fun s t' => c • incMuPhi q i s t') (ω n.castSucc) t') = 0 := by
            ext a b
            simp [stoppedIncrement_of_stop hs, OffendedVoterModel.Foundations.Probability.expectMatrix,
              OffendedVoterModel.Foundations.Probability.expect]
          rw [hzero, norm_zero]
          exact hB
        · have hfun : (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N)
                (fun s t' => c • incMuPhi q i s t') (ω n.castSucc) t' *
              stoppedIncrement (bootstrapStop q ε η γ γt N)
                (fun s t' => c • incMuPhi q i s t') (ω n.castSucc) t') =
              (fun t' => (c * c) • (incMuPhi q i (ω n.castSucc) t' *
                incMuPhi q i (ω n.castSucc) t')) := by
            funext t'
            rw [stoppedIncrement_of_not_stop hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          rw [stoppedStep_of_not_stop q hq0 hq1 hs, hfun, expectMatrix_const_smul,
            norm_smul, Real.norm_eq_abs, abs_mul_self, ← sq]
          exact mul_le_mul_of_nonneg_left
            (norm_expectMatrix_incMuPhi_sq_le_coord hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig
              (ω n.castSucc) hs i)
            (sq_nonneg c)
    _ = (L : ℝ) * c ^ 2 * ((q / (N : ℝ)) * muPhiCoordConst ε η) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ = muPhiCoordConst ε η * (1 - q) ^ 2 * (L : ℝ) / (q * (N : ℝ) ^ 3) := by
        simp only [c]
        field_simp

/-- **Coordinatewise μφ Freedman tail with the sharp variance.** -/
theorem mass_muPhiCoord_tail_le {N : ℕ} {q : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hN : 2 ≤ N)
    {ε η γ γt : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγt0 : 0 ≤ γt) (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (s0 : State N) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => ((1 - q) / (q * (N : ℝ))) • incMuPhi q i s t')
            (ω n.castSucc) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) /
          (2 * (muPhiCoordConst ε η * (1 - q) ^ 2 * (L : ℝ) / (q * (N : ℝ) ^ 3) +
            (((1 - q) / (q * (N : ℝ))) * (14 * (ε * η * (1 - η))⁻¹)) * t / 3))) := by
  set c : ℝ := (1 - q) / (q * (N : ℝ))
  have hc0 : 0 ≤ c := by
    have h1mq : 0 ≤ 1 - q := by linarith
    positivity
  have h1mη : 0 < 1 - η := by linarith
  have hNpos : 0 < N := by omega
  set W : FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 := {
    Y := fun s t' => c • incMuPhi q i s t'
    R := c * (14 * (ε * η * (1 - η))⁻¹)
    hR := by positivity
    hsym := fun s t' => (incMuPhi_isSymm q i s t').smul c
    hmean := fun s hs => by
      rw [expectMatrix_const_smul,
        expectMatrix_incMuPhi q hq0 hq1 s (discordantEdges_nonempty_of_not_bootstrapStop hs) hNpos i,
        smul_zero]
    hjump := fun s t' hs ht' => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left
        (norm_incMuPhi_le_uniform hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig hs ht' i) hc0
  }
  have hV : 0 ≤ muPhiCoordConst ε η * (1 - q) ^ 2 * (L : ℝ) / (q * (N : ℝ) ^ 3) := by
    unfold muPhiCoordConst
    positivity
  have hvar : ∀ ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
        (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t' *
          stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t')‖ ≤
        muPhiCoordConst ε η * (1 - q) ^ 2 * (L : ℝ) / (q * (N : ℝ) ^ 3) := by
    intro ω _
    exact norm_sum_scaled_incMuPhi_sq_cubic_gated hq0 hq1 (ne_of_gt hq) hN
      hε0 hη0 hη1 hγ0 hγt0 hγ hNbig L s0 ω i
  simpa [W] using mass_freedman_stopped_tail_le_var hF W L s0 hV ht hvar

end OffendedVoterModel.Proof
