module

public import OffendedVoterModel.Proof.EpochScheduleEnvelope
public import OffendedVoterModel.Proof.EpochSchedule
public import OffendedVoterModel.Proof.EpochSharp
public import OffendedVoterModel.Proof.EpochVarianceD

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Instantiation of the scheduled concentration bounds

The A- and D-event mass bounds at the scheduled envelope `E_k = γs(k+1)`, with the sharp
predictable variations. Small `N` is absorbed into an indicator error, so the statements
hold for every `N` and the eventual decay is proved separately.
-/

/-- The common A/D Freedman threshold `64 N^{1/4}√(log N/(εη))`, written with square roots
to avoid `rpow` bookkeeping. -/
@[expose] noncomputable def scheduleT (ε η : ℝ) (N : ℕ) : ℝ :=
  64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))

/-- The sharp A variation at density floor `p = ε`. -/
@[expose] noncomputable def scheduleVA (ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  80 * (L N : ℝ) / (ε * (N : ℝ) * (η * (1 - η)))

/-- The sharp D variation at density floor `p = ε`. -/
@[expose] noncomputable def scheduleVD (ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  128 * (L N : ℝ) / (ε * (N : ℝ) * (η * (1 - η)))

/-- The A-event error: `2N exp(−t²/(2(V_A + 8t/3)))`, absorbed into `1` for small `N`. -/
@[expose] noncomputable def scheduleErrA (ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  if 8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ) then
    2 * (N : ℝ) * Real.exp
      (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVA ε η L N + 8 * scheduleT ε η N / 3)))
  else 1

/-- The D-event error: the union over `v : Fin N` of `2 exp(−t²/(2(V_D + 2t/3)))`,
absorbed into `1` for small `N`. -/
@[expose] noncomputable def scheduleErrD (ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  if 8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ) then
    (N : ℝ) * (2 * Real.exp
      (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVD ε η L N + 2 * scheduleT ε η N / 3))))
  else 1

set_option maxHeartbeats 1000000 in
/-- **A-event mass bound at the scheduled envelope.** -/
theorem mass_bA_sched {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hηsmall : η ≤ 3 / 4)
    {γs γts : ℕ → ℕ → ℝ}
    (hγs_nonneg : ∀ N k : ℕ, 0 ≤ γs N k)
    (L : ℕ → ℕ) :
    ∀ (k N : ℕ) (s0 : State N), γs N (k + 1) ≤ η / 64 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η (γs N (k + 1)) (γts N (k + 1)) L (scheduleT ε η) N ω))
      ≤ scheduleErrA ε η L N := by
  intro k N s0 hEk
  by_cases hgood : 8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ)
  · rw [scheduleErrA, ite_eq_left hgood]
    have hN : 2 ≤ N := le_trans (by norm_num) hgood.1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hηpos : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
    have hγle : γs N (k + 1) ≤ η * (1 - η) := by
      nlinarith [hEk, hη0, hη1, hηsmall]
    have htpos : 0 < scheduleT ε η N := by
      unfold scheduleT
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      positivity
    have hset : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η (γs N (k + 1)) (γts N (k + 1)) L (scheduleT ε η) N ω) =
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          scheduleT ε η N ≤ ‖∑ n : Fin (L N), stoppedIncrement
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N) (incA q)
            (ω (Fin.castSucc n)) (ω n.succ)‖) := by
      ext ω
      simp [bAOf, evA]
    rw [hset]
    have hmain := mass_eventA_le_var (N := N) (q := q) (hq0 := hq0) (hq1 := hq1)
      (ε := ε) (η := η) (γ := γs N (k + 1)) (γt := γts N (k + 1))
      hF (L N) s0 (RA := 8) (V := scheduleVA ε η L N) (t := scheduleT ε η N)
      (by norm_num) ?_ (by unfold scheduleVA; positivity) htpos ?_
    · exact hmain
    · intro s t' hs ht'
      exact norm_incA_le_sharp q hq0 hq1 s hs hN (t := t') ht'
    · intro ω hω
      refine (norm_sum_expectMatrix_incA_sq_le_of_density (q := q) (hq0 := hq0) (hq1 := hq1)
        (ε := ε) (et := η) (γ := γs N (k + 1)) (γt := γts N (k + 1)) (p := ε)
        hN (L N) s0 ω ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans_eq ?_
      · positivity
      · exact hη1
      · exact hγs_nonneg N (k + 1)
      · exact hγle
      · exact hgood.2
      · intro n hs
        by_contra hg
        exact hs (bootstrapStop_of_not_good hg)
      · intro n hs hnear
        exact hs (bootstrapStop_of_nearBoundary hnear)
      · intro n hs
        have hns : ¬ Sparse N ε (ω n.castSucc) := fun h => hs (bootstrapStop_of_sparse h)
        have hge : ε * (Nat.choose N 2 : ℝ) ≤ ((ω n.castSucc).edges.card : ℝ) :=
          le_of_not_gt hns
        have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
          exact_mod_cast Nat.choose_pos hN
        rw [edgeDensity, le_div_iff₀ hCpos]
        linarith
      · exact hε0
      · simp [scheduleVA]
  · rw [scheduleErrA, ite_eq_right hgood]
    exact OffendedVoterModel.Foundations.Probability.massOf_le_one _ _

set_option maxHeartbeats 1000000 in
/-- **D-event mass bound at the scheduled envelope**, uniform in the vertex. -/
theorem mass_bD_sched {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hηsmall : η ≤ 3 / 4)
    {γs γts : ℕ → ℕ → ℝ}
    (hγs_nonneg : ∀ N k : ℕ, 0 ≤ γs N k)
    (L : ℕ → ℕ) :
    ∀ (k N : ℕ) (s0 : State N), γs N (k + 1) ≤ η / 64 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η (γs N (k + 1)) (γts N (k + 1)) L (scheduleT ε η) N ω))
      ≤ scheduleErrD ε η L N := by
  intro k N s0 hEk
  by_cases hgood : 8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ)
  · rw [scheduleErrD, ite_eq_left hgood]
    have hN : 2 ≤ N := le_trans (by norm_num) hgood.1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hγle : γs N (k + 1) ≤ η * (1 - η) := by
      nlinarith [hEk, hη0, hη1, hηsmall]
    have htpos : 0 < scheduleT ε η N := by
      unfold scheduleT
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      positivity
    let stop : State N → Prop :=
      bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N
    let p : PMF (Fin (L N + 1) → State N) :=
      OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) (L N) s0
    let S : Fin N → Finset (Fin (L N + 1) → State N) := fun v =>
      Finset.univ.filter (fun ω =>
        evDegH (ε := ε) (η := η) (γ := γs N (k + 1)) (γt := γts N (k + 1))
          q v (L N) (scheduleT ε η N) ω)
    have hsub : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η (γs N (k + 1)) (γts N (k + 1)) L (scheduleT ε η) N ω) ⊆
        Finset.univ.biUnion S := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bDOfAll, S,
        Finset.mem_biUnion] at hω ⊢
      push Not at hω
      simpa using hω
    have hterm : ∀ v ∈ (Finset.univ : Finset (Fin N)),
        OffendedVoterModel.Foundations.Probability.massOf p (S v) ≤
          2 * Real.exp
            (-(scheduleT ε η N ^ 2) /
              (2 * (scheduleVD ε η L N + 2 * scheduleT ε η N / 3))) := by
      intro v _
      refine mass_eventDegH_le_var (N := N) (q := q) (hq0 := hq0) (hq1 := hq1)
        (ε := ε) (η := η) (γ := γs N (k + 1)) (γt := γts N (k + 1))
        hF v (L N) s0 (RD := 2) (V := scheduleVD ε η L N) (t := scheduleT ε η N)
        (by norm_num) ?_ (by unfold scheduleVD; positivity) htpos ?_
      · intro s t' hs ht'
        exact norm_incDegH_le_two q hq0 hq1 s
          (discordantEdges_nonempty_of_not_bootstrapStop hs) hN v ht'
      · intro ω hω
        refine (norm_sum_expectMatrix_incDegH_sq_le_of_density (q := q) (hq0 := hq0)
          (hq1 := hq1) (ε := ε) (et := η) (γ := γs N (k + 1)) (γt := γts N (k + 1))
          (p := ε) hN (L N) s0 ω v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans_eq ?_
        · positivity
        · exact hη1
        · exact hγs_nonneg N (k + 1)
        · exact hγle
        · exact hgood.2
        · intro n hs
          by_contra hg
          exact hs (bootstrapStop_of_not_good hg)
        · intro n hs hnear
          exact hs (bootstrapStop_of_nearBoundary hnear)
        · intro n hs
          have hns : ¬ Sparse N ε (ω n.castSucc) := fun h => hs (bootstrapStop_of_sparse h)
          have hge : ε * (Nat.choose N 2 : ℝ) ≤ ((ω n.castSucc).edges.card : ℝ) :=
            le_of_not_gt hns
          have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
            exact_mod_cast Nat.choose_pos hN
          rw [edgeDensity, le_div_iff₀ hCpos]
          linarith
        · exact hε0
        · simp [scheduleVD]
    calc OffendedVoterModel.Foundations.Probability.massOf p
          (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
            ¬ bDOfAll q ε η (γs N (k + 1)) (γts N (k + 1)) L (scheduleT ε η) N ω))
        ≤ OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.biUnion S) :=
          OffendedVoterModel.Foundations.Probability.massOf_le_massOf p hsub
      _ ≤ ∑ v : Fin N, OffendedVoterModel.Foundations.Probability.massOf p (S v) :=
          massOf_biUnion_le p Finset.univ S
      _ ≤ ∑ _v : Fin N, 2 * Real.exp
            (-(scheduleT ε η N ^ 2) /
              (2 * (scheduleVD ε η L N + 2 * scheduleT ε η N / 3))) :=
          Finset.sum_le_sum hterm
      _ = (N : ℝ) * (2 * Real.exp
            (-(scheduleT ε η N ^ 2) /
              (2 * (scheduleVD ε η L N + 2 * scheduleT ε η N / 3)))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [scheduleErrD, ite_eq_right hgood]
    exact OffendedVoterModel.Foundations.Probability.massOf_le_one _ _

end OffendedVoterModel.Proof
