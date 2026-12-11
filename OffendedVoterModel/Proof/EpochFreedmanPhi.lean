module

public import OffendedVoterModel.Proof.EpochScaledVariance
public import OffendedVoterModel.Proof.EpochFreedman
public import OffendedVoterModel.Proof.EpochVariation

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Freedman tails for the scaled `φφᵀ` and `μ φ_i` martingales
-/

private lemma expectMatrix_isSymm {α : Type*} [Fintype α] {d : ℕ} (μ : PMF α)
    (f : α → Matrix (Fin d) (Fin d) ℝ) (hf : ∀ a, (f a).IsSymm) :
    (OffendedVoterModel.Foundations.Probability.expectMatrix μ f).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, OffendedVoterModel.Foundations.Probability.expectMatrix,
    OffendedVoterModel.Foundations.Probability.expect, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hf a).apply]

private lemma phiMartingale_isSymm {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t' : State N) : (phiMartingale q hq0 hq1 s t').IsSymm := by
  unfold phiMartingale
  refine Matrix.IsSymm.sub ?_ ?_
  · exact (phiMatrix_isSymm t').sub (phiMatrix_isSymm s)
  · exact expectMatrix_isSymm _ _ fun a => (phiMatrix_isSymm a).sub (phiMatrix_isSymm s)

private lemma expectMatrix_phiMartingale {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (phiMartingale q hq0 hq1 s) = 0 := by
  have hsum : ∑ a : State N, ((stepPMF q hq0 hq1 s) a).toReal = 1 := by
    simpa [OffendedVoterModel.Foundations.Probability.massOf] using OffendedVoterModel.Foundations.Probability.massOf_univ (stepPMF q hq0 hq1 s)
  ext i j
  simp only [phiMartingale, OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect,
    Matrix.of_apply, Matrix.sub_apply, Matrix.zero_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul, hsum, one_mul, sub_self]

lemma norm_phiMartingale_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t' : State N) (ht' : t' ∈ (stepPMF q hq0 hq1 s).support) :
    ‖phiMartingale q hq0 hq1 s t'‖ ≤ 32 * Real.sqrt (N : ℝ) + 32 := by
  set R0 : ℝ := 16 * Real.sqrt (N : ℝ) + 16
  have hD : ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun a => phiMatrix a - phiMatrix s)‖ ≤ R0 :=
    norm_expectMatrix_le_of_bound (stepPMF q hq0 hq1 s)
      (fun a => phiMatrix a - phiMatrix s) R0
      (fun a ha => norm_phiMatrix_diff_le q hq0 hq1 s a ha)
  have hdiff : ‖phiMatrix t' - phiMatrix s‖ ≤ R0 :=
    norm_phiMatrix_diff_le q hq0 hq1 s t' ht'
  unfold phiMartingale
  calc ‖(phiMatrix t' - phiMatrix s) -
          OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
            (fun a => phiMatrix a - phiMatrix s)‖
      ≤ ‖phiMatrix t' - phiMatrix s‖ +
          ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
            (fun a => phiMatrix a - phiMatrix s)‖ := norm_sub_le _ _
    _ ≤ R0 + R0 := add_le_add hdiff hD
    _ = 32 * Real.sqrt (N : ℝ) + 32 := by ring

private lemma norm_sum_expectMatrix_stoppedIncrement_sq_le {N d L : ℕ}
    {stop : State N → Prop} [DecidablePred stop]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hstep : ∀ s, ¬ stop s →
      ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
        (fun t' => Y s t' * Y s t')‖ ≤ B)
    (ω : Fin (L + 1) → State N) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
      (stoppedStep q hq0 hq1 stop (ω (Fin.castSucc n)))
      (fun t' => stoppedIncrement stop Y (ω (Fin.castSucc n)) t' *
        stoppedIncrement stop Y (ω (Fin.castSucc n)) t')‖ ≤ (L : ℝ) * B := by
  calc ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
          (stoppedStep q hq0 hq1 stop (ω (Fin.castSucc n)))
          (fun t' => stoppedIncrement stop Y (ω (Fin.castSucc n)) t' *
            stoppedIncrement stop Y (ω (Fin.castSucc n)) t')‖
      ≤ ∑ n : Fin L, ‖OffendedVoterModel.Foundations.Probability.expectMatrix
          (stoppedStep q hq0 hq1 stop (ω (Fin.castSucc n)))
          (fun t' => stoppedIncrement stop Y (ω (Fin.castSucc n)) t' *
            stoppedIncrement stop Y (ω (Fin.castSucc n)) t')‖ := norm_sum_le _ _
    _ ≤ ∑ _n : Fin L, B := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hs : stop (ω (Fin.castSucc n))
        · have hzero : OffendedVoterModel.Foundations.Probability.expectMatrix
              (stoppedStep q hq0 hq1 stop (ω (Fin.castSucc n)))
              (fun t' => stoppedIncrement stop Y (ω (Fin.castSucc n)) t' *
                stoppedIncrement stop Y (ω (Fin.castSucc n)) t') = 0 := by
            ext i j
            simp [stoppedIncrement_of_stop hs, OffendedVoterModel.Foundations.Probability.expectMatrix,
              OffendedVoterModel.Foundations.Probability.expect]
          rw [hzero, norm_zero]
          exact hB
        · have hfun : (fun t' => stoppedIncrement stop Y (ω (Fin.castSucc n)) t' *
              stoppedIncrement stop Y (ω (Fin.castSucc n)) t') =
              (fun t' => Y (ω (Fin.castSucc n)) t' * Y (ω (Fin.castSucc n)) t') := by
            funext t'
            rw [stoppedIncrement_of_not_stop hs]
          rw [stoppedStep_of_not_stop q hq0 hq1 hs, hfun]
          exact hstep (ω (Fin.castSucc n)) hs
    _ = (L : ℝ) * B := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Freedman tail for the scaled `φφᵀ` martingale. -/
theorem mass_phiMartingale_tail_le {N : ℕ} {q : ℝ} (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hN : 1 ≤ N)
    {ε η γ γt : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => ((1 - q) / (2 * q * (N : ℝ))) •
              phiMartingale q hq0 hq1 s t') (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * ((1 - q) / (2 * q * (N : ℝ))) ^ 2 * (16384 * (N : ℝ)) +
            (((1 - q) / (2 * q * (N : ℝ))) * (32 * Real.sqrt (N : ℝ) + 32)) * t / 3))) := by
  let _ := hε0; let _ := hη0; let _ := hη1; let _ := hγ0; let _ := hγ; let _ := hNbig
  set c : ℝ := (1 - q) / (2 * q * (N : ℝ))
  have hc0 : 0 ≤ c := by
    have h1mq : 0 ≤ 1 - q := by linarith
    positivity
  set W : FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 N := {
    Y := fun s t' => c • phiMartingale q hq0 hq1 s t'
    R := c * (32 * Real.sqrt (N : ℝ) + 32)
    hR := by positivity
    hsym := fun s t' => (phiMartingale_isSymm q hq0 hq1 s t').smul c
    hmean := fun s _ => by
      rw [expectMatrix_const_smul, expectMatrix_phiMartingale, smul_zero]
    hjump := fun s t' _ ht' => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left (norm_phiMartingale_le q hq0 hq1 s t' ht') hc0
  }
  have hV : 0 ≤ (L : ℝ) * c ^ 2 * (16384 * (N : ℝ)) := by positivity
  have hvar : ∀ ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
        (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t' *
          stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t')‖ ≤
        (L : ℝ) * c ^ 2 * (16384 * (N : ℝ)) := by
    intro ω _
    have hbound := norm_sum_expectMatrix_stoppedIncrement_sq_le
      (stop := bootstrapStop q ε η γ γt N) q hq0 hq1 W.Y (c ^ 2 * (16384 * (N : ℝ)))
      (by positivity) (fun s hs => by
        have hmul : (fun t' => W.Y s t' * W.Y s t') =
            (fun t' => (c * c) • (phiMartingale q hq0 hq1 s t' *
              phiMartingale q hq0 hq1 s t')) := by
          funext t'
          simp only [W]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hmul, expectMatrix_const_smul, norm_smul, Real.norm_eq_abs, abs_mul_self, ← sq]
        exact mul_le_mul_of_nonneg_left
          (norm_expectMatrix_phiMartingale_sq_le q hq0 hq1 s
            (discordantEdges_nonempty_of_not_bootstrapStop hs) hN)
          (sq_nonneg c)) ω
    linarith
  exact mass_freedman_stopped_tail_le_var hF W L s0 hV ht hvar

/-- Freedman tail for the scaled `μ φ_i` martingale. -/
theorem mass_muPhiMartingale_tail_le {N : ℕ} {q : ℝ} (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hN : 2 ≤ N)
    {ε η γ γt : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (s0 : State N) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => ((1 - q) / (q * (N : ℝ))) • incMuPhi q i s t')
            (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * ((1 - q) / (q * (N : ℝ))) ^ 2 *
              (14 * (ε * η * (1 - η))⁻¹) ^ 2 +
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
  have hV : 0 ≤ (L : ℝ) * c ^ 2 * (14 * (ε * η * (1 - η))⁻¹) ^ 2 := by positivity
  have hvar : ∀ ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
        (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t' *
          stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t')‖ ≤
        (L : ℝ) * c ^ 2 * (14 * (ε * η * (1 - η))⁻¹) ^ 2 := by
    intro ω _
    have hbound := norm_sum_expectMatrix_stoppedIncrement_sq_le
      (stop := bootstrapStop q ε η γ γt N) q hq0 hq1 W.Y
      (c ^ 2 * (14 * (ε * η * (1 - η))⁻¹) ^ 2)
      (by positivity) (fun s hs => by
        have hmul : (fun t' => W.Y s t' * W.Y s t') =
            (fun t' => (c * c) • (incMuPhi q i s t' * incMuPhi q i s t')) := by
          funext t'
          simp only [W]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hmul, expectMatrix_const_smul, norm_smul, Real.norm_eq_abs, abs_mul_self, ← sq]
        exact mul_le_mul_of_nonneg_left
          (norm_expectMatrix_incMuPhi_sq_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig hs i)
          (sq_nonneg c)) ω
    linarith
  simpa [W] using mass_freedman_stopped_tail_le_var hF W L s0 hV ht hvar

end OffendedVoterModel.Proof
