module

public import OffendedVoterModel.Proof.EpochIncrements
public import OffendedVoterModel.Proof.EpochMartingales
public import OffendedVoterModel.Proof.External.Matrix

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Five applications of the discrete matrix Freedman interface

Each drift-subtracted increment of `EpochIncrements.lean` is fed to
`External.DiscreteMatrixFreedmanStatement`. The predictable quadratic variation is
supplied by `norm_sum_expectMatrix_mul_self_le` (`V = L R²`), so the only per-increment
input is the support-restricted jump bound.
-/

/-- The data needed to run one Freedman application on the stopped kernel. -/
structure FreedmanWitness {N : ℕ} (stop : State N → Prop) [DecidablePred stop]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (d : ℕ) where
  /-- The (unstopped) Markov-step increment. -/
  Y : State N → State N → Matrix (Fin d) (Fin d) ℝ
  /-- The jump bound. -/
  R : ℝ
  /-- The jump bound is nonnegative. -/
  hR : 0 ≤ R
  /-- Every increment is symmetric. -/
  hsym : ∀ s t', (Y s t').IsSymm
  /-- The increment has zero conditional mean off the stopping region. -/
  hmean : ∀ s, ¬ stop s →
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s) (Y s) = 0
  /-- Support-restricted jump bound off the stopping region. -/
  hjump : ∀ s t', ¬ stop s → t' ∈ (stepPMF q hq0 hq1 s).support → ‖Y s t'‖ ≤ R

/-- **Freedman tail for a stopped increment family.** The predictable quadratic
variation is `L R²` by the jump bound, so no separate variation hypothesis is needed. -/
theorem mass_freedman_stopped_tail_le {N : ℕ} {stop : State N → Prop} [DecidablePred stop]
    (hF : External.DiscreteMatrixFreedmanStatement) {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {d : ℕ} (W : FreedmanWitness stop q hq0 hq1 d) (L : ℕ) (s0 : State N) {t : ℝ}
    (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L,
          stoppedIncrement stop W.Y (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (d : ℝ) * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * W.R ^ 2 + W.R * t / 3))) := by
  obtain ⟨hFapp⟩ := hF
  refine hFapp (α := State N) (d := d) (stoppedStep q hq0 hq1 stop) L s0
    (fun _ => stoppedIncrement stop W.Y) W.R ((L : ℝ) * W.R ^ 2) t W.hR ?_ ht ?_ ?_ ?_ ?_
  · positivity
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
  · intro ω _
    exact norm_sum_expectMatrix_mul_self_le (stoppedStep q hq0 hq1 stop)
      (fun (_ : Fin L) => stoppedIncrement stop W.Y) W.R W.hR
      (fun n s t' => by
        by_cases hs : stop s
        · rw [stoppedIncrement_of_stop hs]
          exact Matrix.isSymm_zero
        · rw [stoppedIncrement_of_not_stop hs]
          exact W.hsym s t')
      (fun n s t' ht' => by
        by_cases hs : stop s
        · rw [stoppedIncrement_of_stop hs]
          simpa using W.hR
        · rw [stoppedIncrement_of_not_stop hs]
          rw [stoppedStep_of_not_stop q hq0 hq1 hs] at ht'
          exact W.hjump s t' hs ht')
      ω

/-- Off the bootstrap stopping region, the discordant edge set is nonempty. -/
theorem discordantEdges_nonempty_of_not_bootstrapStop {N : ℕ} {q ε η γ γt : ℝ}
    {s : State N} (h : ¬ bootstrapStop q ε η γ γt N s) :
    s.discordantEdges.Nonempty := by
  refine Finset.nonempty_iff_ne_empty.mpr fun hempty => h ?_
  exact Or.inl (by simpa [State.IsAbsorbed] using hempty)

/-- The witness for the centered-adjacency increment, given its jump bound. -/
@[expose] noncomputable def witnessA {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (RA : ℝ) (hRA : 0 ≤ RA)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incA q s t'‖ ≤ RA) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 N where
  Y := incA q
  R := RA
  hR := hRA
  hsym := incA_isSymm q
  hmean := fun s hs => expectMatrix_incA q hq0 hq1 s
    (discordantEdges_nonempty_of_not_bootstrapStop hs)
  hjump := hjump

/-- The witness for the degree increment, given its jump bound. -/
@[expose] noncomputable def witnessDegH {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (v : Fin N) (RD : ℝ) (hRD : 0 ≤ RD)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incDegH q v s t'‖ ≤ RD) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 where
  Y := incDegH q v
  R := RD
  hR := hRD
  hsym := incDegH_isSymm q v
  hmean := fun s hs => expectMatrix_incDegH q hq0 hq1 s
    (discordantEdges_nonempty_of_not_bootstrapStop hs) v
  hjump := hjump

/-- The witness for the centered spin-product increment, given its jump bound. -/
noncomputable def witnessPhiPhi {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 0 < N) (RP : ℝ) (hRP : 0 ≤ RP)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incPhiPhi q s t'‖ ≤ RP) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 N where
  Y := incPhiPhi q
  R := RP
  hR := hRP
  hsym := incPhiPhi_isSymm q
  hmean := fun s hs => expectMatrix_incPhiPhi q hq0 hq1 s
    (discordantEdges_nonempty_of_not_bootstrapStop hs) hN
  hjump := hjump

/-- The witness for the mean-phi increment, given its jump bound. -/
noncomputable def witnessMuPhi {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 0 < N) (i : Fin N) (RM : ℝ) (hRM : 0 ≤ RM)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incMuPhi q i s t'‖ ≤ RM) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 where
  Y := incMuPhi q i
  R := RM
  hR := hRM
  hsym := incMuPhi_isSymm q i
  hmean := fun s hs => expectMatrix_incMuPhi q hq0 hq1 s
    (discordantEdges_nonempty_of_not_bootstrapStop hs) hN i
  hjump := hjump

/-- The witness for the row-Z increment, given its jump bound. -/
noncomputable def witnessRowZ {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 0 < N) (a : Fin N → ℝ) (v : Fin N) (RR : ℝ) (hRR : 0 ≤ RR)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incRowZ q a v s t'‖ ≤ RR) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 where
  Y := incRowZ q a v
  R := RR
  hR := hRR
  hsym := incRowZ_isSymm q a v
  hmean := fun s hs => expectMatrix_incRowZ q hq0 hq1 s
    (discordantEdges_nonempty_of_not_bootstrapStop hs) hN a v
  hjump := hjump


/-! ## The five path events and their Freedman tail bounds -/

/-- The `A` path event: the cumulative centered-adjacency martingale exceeds `t`. -/
@[expose] def eventA {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L,
    stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q) (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The degree path event. -/
@[expose] def eventDegH {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (v : Fin N) (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L,
    stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v) (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The centered spin-product path event. -/
@[expose] def eventPhiPhi {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L,
    stoppedIncrement (bootstrapStop q ε η γ γt N) (incPhiPhi q) (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The mean-phi path event. -/
@[expose] def eventMuPhi {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (i : Fin N) (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L,
    stoppedIncrement (bootstrapStop q ε η γ γt N) (incMuPhi q i) (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The row-Z path event. -/
@[expose] def eventRowZ {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (a : Fin N → ℝ) (v : Fin N)
    (L : ℕ) (t : ℝ) (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L,
    stoppedIncrement (bootstrapStop q ε η γ γt N) (incRowZ q a v) (ω (Fin.castSucc n))
      (ω n.succ)‖

/-- **Freedman application A.** -/
theorem mass_eventA_le {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (L : ℕ) (s0 : State N) {RA t : ℝ}
    (hRA : 0 ≤ RA)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incA q s t'‖ ≤ RA) (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * RA ^ 2 + RA * t / 3))) := by
  convert mass_freedman_stopped_tail_le (N := N) hF (witnessA RA hRA hjump) L s0 ht
  all_goals simp [witnessA]

/-- **Freedman application D.** -/
theorem mass_eventDegH_le {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (v : Fin N) (L : ℕ) (s0 : State N)
    {RD t : ℝ} (hRD : 0 ≤ RD)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incDegH q v s t'‖ ≤ RD) (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * RD ^ 2 + RD * t / 3))) := by
  convert mass_freedman_stopped_tail_le (N := N) hF (witnessDegH v RD hRD hjump) L s0 ht
  all_goals simp [witnessDegH]

/-- **Freedman application P.** -/
theorem mass_eventPhiPhi_le {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 0 < N) (L : ℕ) (s0 : State N)
    {RP t : ℝ} (hRP : 0 ≤ RP)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incPhiPhi q s t'‖ ≤ RP) (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incPhiPhi q)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * RP ^ 2 + RP * t / 3))) := by
  convert mass_freedman_stopped_tail_le (N := N) hF (witnessPhiPhi hN RP hRP hjump) L s0 ht
  all_goals simp [witnessPhiPhi]

/-- **Freedman application M.** -/
theorem mass_eventMuPhi_le {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 0 < N) (i : Fin N) (L : ℕ)
    (s0 : State N) {RM t : ℝ} (hRM : 0 ≤ RM)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incMuPhi q i s t'‖ ≤ RM) (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incMuPhi q i)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * RM ^ 2 + RM * t / 3))) := by
  convert mass_freedman_stopped_tail_le (N := N) hF (witnessMuPhi hN i RM hRM hjump) L s0 ht
  all_goals simp [witnessMuPhi]

/-- **Freedman application R.** -/
theorem mass_eventRowZ_le {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 0 < N) (a : Fin N → ℝ)
    (v : Fin N) (L : ℕ) (s0 : State N) {RR t : ℝ} (hRR : 0 ≤ RR)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incRowZ q a v s t'‖ ≤ RR) (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incRowZ q a v)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * RR ^ 2 + RR * t / 3))) := by
  convert mass_freedman_stopped_tail_le (N := N) hF (witnessRowZ hN a v RR hRR hjump) L s0 ht
  all_goals simp [witnessRowZ]

end OffendedVoterModel.Proof
