module

public import OffendedVoterModel.Proof.EpochFreedman

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# State-dependent predictable quadratic variation

The generic variation bound `V = L R²` is enough for the Freedman interface but
quantitatively lossy. This file provides the state-dependent version: if the conditional
second moment at state `s` is bounded by `b s` in operator norm, then along any path the
predictable quadratic variation is bounded by the sum of `b` over the visited states. This
is the interface consumed by the sharp variance `V = O(Δp·N)`, where `b s = C N / |D_s|`.
-/

/-- **Per-step conditional second moment.** If `‖Y s t' * Y s t'‖ ≤ b s` on the support of
the kernel, then the conditional second moment has operator norm at most `b s`. -/
theorem norm_expectMatrix_mul_self_le_of_bound {α : Type*} [Fintype α] {d : ℕ}
    (K : α → PMF α) (Y : α → α → Matrix (Fin d) (Fin d) ℝ) (b : α → ℝ)
    (hbound : ∀ s t', t' ∈ (K s).support → ‖Y s t' * Y s t'‖ ≤ b s) :
    ∀ s, ‖OffendedVoterModel.Foundations.Probability.expectMatrix (K s) (fun t' => Y s t' * Y s t')‖ ≤ b s := by
  intro s
  rw [OffendedVoterModel.Foundations.Probability.expectMatrix_eq_sum]
  calc ‖∑ t', (K s t').toReal • (Y s t' * Y s t')‖
      ≤ ∑ t', ‖(K s t').toReal • (Y s t' * Y s t')‖ := norm_sum_le _ _
    _ ≤ ∑ t', b s * (K s t').toReal := by
        refine Finset.sum_le_sum fun t' _ => ?_
        have hc : 0 ≤ (K s t').toReal := ENNReal.toReal_nonneg
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
        by_cases hmem : t' ∈ (K s).support
        · have hY := hbound s t' hmem
          nlinarith [hc, hY]
        · have hz : (K s t').toReal = 0 := by
            rw [ENNReal.toReal_eq_zero_iff]
            exact Or.inl ((PMF.apply_eq_zero_iff (K s) t').mpr hmem)
          rw [hz]
          simp
    _ = b s := by
        rw [← Finset.mul_sum]
        have hsum : ∑ t' : α, (K s t').toReal = 1 := by
          simpa [OffendedVoterModel.Foundations.Probability.massOf] using
            OffendedVoterModel.Foundations.Probability.massOf_univ (K s)
        rw [hsum, mul_one]

/-- **State-dependent predictable quadratic variation.** The cumulative conditional second
moment along a path is bounded by the sum of the per-state bounds. -/
theorem norm_sum_expectMatrix_mul_self_le_of_bound {α : Type*} [Fintype α] {d L : ℕ}
    (K : α → PMF α) (Y : Fin L → α → α → Matrix (Fin d) (Fin d) ℝ) (b : α → ℝ)
    (hbound : ∀ n s t', t' ∈ (K s).support → ‖Y n s t' * Y n s t'‖ ≤ b s) :
    ∀ ω : Fin (L + 1) → α,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖
      ≤ ∑ n : Fin L, b (ω (Fin.castSucc n)) := by
  intro ω
  have hstep : ∀ n : Fin L,
      ‖OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖
        ≤ b (ω (Fin.castSucc n)) := by
    intro n
    exact norm_expectMatrix_mul_self_le_of_bound K
      (fun s t' => Y n s t') (fun s => b s)
      (fun s t' ht' => hbound n s t' ht') (ω (Fin.castSucc n))
  calc ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖
      ≤ ∑ n : Fin L,
          ‖OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
            (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n : Fin L, b (ω (Fin.castSucc n)) := Finset.sum_le_sum fun n _ => hstep n

/-- **Freedman tail with an explicit predictable quadratic variation.** The interface is
the same as `mass_freedman_stopped_tail_le`, but `V` is supplied by the caller instead of
being derived from the jump bound. This is the entry point for the sharp variance
`V = O(Δp·N)`. -/
theorem mass_freedman_stopped_tail_le_var {N : ℕ} {stop : State N → Prop} [DecidablePred stop]
    (hF : External.DiscreteMatrixFreedmanStatement) {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {d : ℕ} (W : FreedmanWitness stop q hq0 hq1 d) (L : ℕ) (s0 : State N) {V t : ℝ}
    (hV : 0 ≤ V) (ht : 0 < t)
    (hvar : ∀ ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 stop) L s0).support,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 stop (ω (Fin.castSucc n)))
        (fun t' => stoppedIncrement stop W.Y (ω (Fin.castSucc n)) t' *
          stoppedIncrement stop W.Y (ω (Fin.castSucc n)) t')‖ ≤ V) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L,
          stoppedIncrement stop W.Y (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (d : ℝ) * Real.exp (-(t ^ 2) / (2 * (V + W.R * t / 3))) := by
  obtain ⟨hFapp⟩ := hF
  refine hFapp (α := State N) (d := d) (stoppedStep q hq0 hq1 stop) L s0
    (fun _ => stoppedIncrement stop W.Y) W.R V t W.hR hV ht ?_ ?_ ?_ hvar
  · intro n s t'
    by_cases hs : stop s
    · rw [stoppedIncrement_of_stop hs]
      exact Matrix.isSymm_zero
    · rw [stoppedIncrement_of_not_stop hs]
      exact W.hsym s t'
  · intro n s
    by_cases hs : stop s
    · exact expectMatrix_stoppedIncrement_of_stop q hq0 hq1 hs W.Y
    · rw [expectMatrix_stoppedIncrement_of_not_stop q hq0 hq1 hs W.Y]
      exact W.hmean s hs
  · intro n s t' ht'
    by_cases hs : stop s
    · rw [stoppedIncrement_of_stop hs]
      simpa using W.hR
    · rw [stoppedIncrement_of_not_stop hs]
      rw [stoppedStep_of_not_stop q hq0 hq1 hs] at ht'
      exact W.hjump s t' hs ht'

end OffendedVoterModel.Proof
