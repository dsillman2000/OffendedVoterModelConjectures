module

public import OffendedVoterModel.Proof.EpochJumpBounds

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-- Every consecutive pair of a supported path is a supported kernel step. -/
theorem pathPMF_step_mem_support {α : Type*} (K : α → PMF α) {L : ℕ} {s0 : α}
    {ω : Fin (L + 1) → α} (hω : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF K L s0).support)
    (n : Fin L) : ω n.succ ∈ (K (ω n.castSucc)).support := by
  induction L generalizing s0 with
  | zero => exact Fin.elim0 n
  | succ L ih =>
      rw [OffendedVoterModel.Foundations.Probability.pathPMF_succ] at hω
      obtain ⟨s1, hs1, hω⟩ :=
        (PMF.mem_support_bind_iff (p := K s0)
          (f := fun s1 => (OffendedVoterModel.Foundations.Probability.pathPMF K L s1).map
            (fun ω => Fin.cons s0 ω)) (b := ω)).mp hω
      obtain ⟨ω', hω', hcons⟩ :=
        (PMF.mem_support_map_iff (f := fun ω => Fin.cons s0 ω)
          (p := OffendedVoterModel.Foundations.Probability.pathPMF K L s1) (b := ω)).mp hω
      rw [← hcons]
      refine Fin.cases ?_ (fun k => ?_) n
      · have h0 : ω' 0 = s1 := OffendedVoterModel.Foundations.Probability.pathPMF_support_zero K L s1 hω'
        simpa [Fin.cons_succ, Fin.cons_zero, h0] using hs1
      · have hk := ih hω' k
        simpa [Fin.cons_succ, Fin.cons_zero] using hk

/-- **Stopped telescoping.** On a supported stopped path, the stopped increments of
`(f t - f s) + drift s` sum to the endpoint difference plus the drift of the active
steps. -/
theorem sum_stoppedIncrement_eq {N d : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop]
    (f drift : State N → Matrix (Fin d) (Fin d) ℝ) (L : ℕ) (s0 : State N)
    {ω : Fin (L + 1) → State N}
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0).support) :
    ∑ n : Fin L,
      stoppedIncrement stop (fun s t => (f t - f s) + drift s) (ω n.castSucc) (ω n.succ)
      = (f (ω (Fin.last L)) - f (ω 0)) +
        ∑ n : Fin L,
          if stop (ω n.castSucc) then 0 else drift (ω n.castSucc) := by
  have hterm : ∀ n : Fin L,
      stoppedIncrement stop (fun s t => (f t - f s) + drift s) (ω n.castSucc) (ω n.succ)
        = (f (ω n.succ) - f (ω n.castSucc)) +
          (if stop (ω n.castSucc) then 0 else drift (ω n.castSucc)) := by
    intro n
    by_cases hs : stop (ω n.castSucc)
    · have hstep := pathPMF_step_mem_support (stoppedStep q hq0 hq1 stop) hsupp n
      rw [stoppedStep_of_stop q hq0 hq1 hs] at hstep
      rw [PMF.mem_support_pure_iff] at hstep
      rw [stoppedIncrement_of_stop hs, hstep]
      simp [hs]
    · rw [stoppedIncrement_of_not_stop hs]
      simp [hs]
  calc ∑ n : Fin L,
        stoppedIncrement stop (fun s t => (f t - f s) + drift s) (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L,
          ((f (ω n.succ) - f (ω n.castSucc)) +
            (if stop (ω n.castSucc) then 0 else drift (ω n.castSucc))) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = (∑ n : Fin L, (f (ω n.succ) - f (ω n.castSucc))) +
        ∑ n : Fin L, (if stop (ω n.castSucc) then 0 else drift (ω n.castSucc)) :=
        Finset.sum_add_distrib
    _ = (f (ω (Fin.last L)) - f (ω 0)) +
        ∑ n : Fin L, (if stop (ω n.castSucc) then 0 else drift (ω n.castSucc)) := by
        let F : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ := fun k => f (ω k)
        have hF : (∑ n : Fin L, (f (ω n.succ) - f (ω n.castSucc)))
            = ∑ n : Fin L, (F n.succ - F n.castSucc) := rfl
        rw [hF, sum_sub_succ_castSucc]

/-- The stopped drift control: the gated cumulative discordant-edge drift is bounded in
operator norm, and the gated cumulative degree drift is bounded uniformly in the vertex. -/
@[expose] def StoppedEpochDriftControl {N : ℕ} (q : ℝ) (L : ℕ) {ε η γ γt : ℝ}
    (ΔA Δd : ℝ) (ω : Fin (L + 1) → State N) : Prop :=
  ‖∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (discAdjMatrix (ω n.castSucc) -
          (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
            onesMatrix N)‖ ≤ ΔA ∧
    ∀ v : Fin N,
      |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
              ((N : ℝ) - 1))| ≤ Δd

/-- Scalar matrices are additive. -/
theorem scalarMatrix_add' (a b : ℝ) :
    scalarMatrix a + scalarMatrix b = scalarMatrix (a + b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [scalarMatrix]

/-- Scalar matrices are subtractive. -/
theorem scalarMatrix_sub' (a b : ℝ) :
    scalarMatrix a - scalarMatrix b = scalarMatrix (a - b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [scalarMatrix]

/-- **Stopped epoch teleology from the `A` and `D` martingale bounds and the gated drift
control.** This is the deterministic content of `hTele` for the stopped chain: the
good-start and path-support hypotheses enter through `hstart` and `hsupp`. -/
theorem epochConcGood_of_stopped_incA_incDegH {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (L : ℕ) (ω : Fin (L + 1) → State N) (s0 : State N)
    {δA δd tA tD ΔA Δd : ℝ}
    (hstart : ω 0 = s0)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (hA : ¬ (tA ≤ ‖∑ n : Fin L,
      stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q) (ω n.castSucc) (ω n.succ)‖))
    (hD : ∀ v : Fin N, ¬ (tD ≤ ‖∑ n : Fin L,
      stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v) (ω n.castSucc) (ω n.succ)‖))
    (hdrift : StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L ΔA Δd ω)
    (hδA : tA + ΔA ≤ δA) (hδd : tD + Δd ≤ δd) :
    EpochConcGood δA δd s0 (ω (Fin.last L)) := by
  have hstartA : adjMatrix (ω 0) = adjMatrix s0 := by rw [hstart]
  have hstartP : edgeDensity N (ω 0) = edgeDensity N s0 := by rw [hstart]
  constructor
  · let fA : State N → Matrix (Fin N) (Fin N) ℝ :=
      fun s => adjMatrix s - edgeDensity N s • onesMatrix N
    let driftA : State N → Matrix (Fin N) (Fin N) ℝ :=
      fun s => ((1 - q) / (s.discordantEdges.card : ℝ)) •
        (discAdjMatrix s - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
          onesMatrix N)
    have hfamA : (fun s t => (fA t - fA s) + driftA s) = incA q := by
      funext s t
      simp only [fA, driftA, incA]
      module
    have htel := sum_stoppedIncrement_eq q hq0 hq1 fA driftA L s0 hsupp
    rw [hfamA] at htel
    have hrepr : fA (ω (Fin.last L)) - fA (ω 0) =
        (∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
            (ω n.castSucc) (ω n.succ)) -
        (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftA (ω n.castSucc)) := by
      rw [htel]
      abel
    have hnorm : ‖fA (ω (Fin.last L)) - fA (ω 0)‖ ≤ tA + ΔA := by
      rw [hrepr]
      calc ‖(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
            (ω n.castSucc) (ω n.succ)) -
          (∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftA (ω n.castSucc))‖
          ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
              (ω n.castSucc) (ω n.succ)‖ +
            ‖∑ n : Fin L,
              if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftA (ω n.castSucc)‖ :=
            norm_sub_le _ _
        _ ≤ tA + ΔA := by
            have hlt : ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
                (ω n.castSucc) (ω n.succ)‖ < tA := not_le.mp hA
            have hdr : ‖∑ n : Fin L,
                if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftA (ω n.castSucc)‖ ≤ ΔA := by
              simpa only [driftA] using hdrift.1
            linarith
    have hgoal : (adjMatrix (ω (Fin.last L)) - adjMatrix s0 -
        (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) • onesMatrix N) =
        fA (ω (Fin.last L)) - fA (ω 0) := by
      simp only [fA]
      rw [hstartA, hstartP]
      module
    change ‖adjMatrix (ω (Fin.last L)) - adjMatrix s0 -
        (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) • onesMatrix N‖ ≤ δA
    rw [hgoal]
    exact hnorm.trans hδA
  · intro v
    let fD : State N → Matrix (Fin 1) (Fin 1) ℝ :=
      fun s => scalarMatrix (((s.toSimpleGraph.degree v : ℝ)) -
        ((N : ℝ) - 1) * edgeDensity N s)
    let driftD : State N → Matrix (Fin 1) (Fin 1) ℝ :=
      fun s => scalarMatrix (((1 - q) / (s.discordantEdges.card : ℝ)) *
        (discRowSum s v - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) *
          ((N : ℝ) - 1)))
    have hfamD : (fun s t => (fD t - fD s) + driftD s) = incDegH q v := by
      funext s t
      simp only [fD, driftD, incDegH, scalarMatrix_sub', scalarMatrix_add']
      ring_nf
    have htel := sum_stoppedIncrement_eq q hq0 hq1 fD driftD L s0 hsupp
    rw [hfamD] at htel
    have hrepr : fD (ω (Fin.last L)) - fD (ω 0) =
        (∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) -
        (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) := by
      rw [htel]
      abel
    have hstep_supp := pathPMF_step_mem_support
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) hsupp
    have hnorm : |(fD (ω (Fin.last L)) - fD (ω 0)) 0 0| ≤ tD + Δd := by
      rw [hrepr]
      simp only [Matrix.sub_apply]
      have hlt : |(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) 0 0| < tD := by
        have hlt' : ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)‖ < tD := not_le.mp (hD v)
        have hsc : (∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) =
            scalarMatrix ((∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N)
              (incDegH q v) (ω n.castSucc) (ω n.succ)) 0 0) := by
          ext i j
          fin_cases i
          fin_cases j
          simp [scalarMatrix]
        rw [hsc, norm_scalarMatrix] at hlt'
        exact hlt'
      let X : Fin L → ℝ := fun n =>
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1))
      have hdr : |(∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) 0 0| ≤ Δd := by
        have hsummand : ∀ n : Fin L,
            (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) =
            scalarMatrix (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else X n) := by
          intro n
          split_ifs with h
          · rfl
          · simp only [driftD, X]
        have hY : (∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) =
            scalarMatrix (∑ n : Fin L,
              if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else X n) := by
          rw [Finset.sum_congr rfl (fun n _ => hsummand n), sum_scalarMatrix]
        rw [hY]
        simp only [scalarMatrix]
        simpa only [X] using hdrift.2 v
      have htri : |(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) 0 0 -
          (∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) 0 0| ≤
          |(∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω n.castSucc) (ω n.succ)) 0 0| +
          |(∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0 else driftD (ω n.castSucc)) 0 0| :=
        abs_sub _ _
      linarith [htri, le_of_lt hlt, hdr]
    have hfinal : |((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
        (s0.toSimpleGraph.degree v : ℝ) - (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) *
          ((N : ℝ) - 1)| ≤ δd := by
      have hval : (fD (ω (Fin.last L)) - fD (ω 0)) 0 0 =
          (((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
            ((ω 0).toSimpleGraph.degree v : ℝ) -
            ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0))) := by
        simp [fD, scalarMatrix]
        ring
      rw [hval] at hnorm
      have hrewrite : ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
          (s0.toSimpleGraph.degree v : ℝ) - (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) *
            ((N : ℝ) - 1) =
          ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) -
            ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0)) := by
        rw [hstart]
        ring_nf
      rw [hrewrite]
      exact hnorm.trans hδd
    exact hfinal

/-- Finite union bound: the mass of "some `P i` holds" is at most the sum of the masses. -/
theorem massOf_exists_le_sum {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (p : PMF α) (P : ι → α → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred fun a => ∃ i, P i a] :
    OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.filter (fun a => ∃ i, P i a)) ≤
      ∑ i, OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.filter (P i)) := by
  classical
  have hbiUnion : Finset.univ.filter (fun a => ∃ i, P i a) =
      Finset.univ.biUnion (fun i => Finset.univ.filter (P i)) := by
    ext a
    simp [Finset.mem_biUnion]
  rw [hbiUnion]
  have h : ∀ s : Finset ι,
      OffendedVoterModel.Foundations.Probability.massOf p (s.biUnion (fun i => Finset.univ.filter (P i))) ≤
        ∑ i ∈ s, OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.filter (P i)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [OffendedVoterModel.Foundations.Probability.massOf]
    | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc OffendedVoterModel.Foundations.Probability.massOf p
              (Finset.univ.filter (P a) ∪ s.biUnion (fun i => Finset.univ.filter (P i)))
            ≤ OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.filter (P a)) +
              OffendedVoterModel.Foundations.Probability.massOf p
                (s.biUnion (fun i => Finset.univ.filter (P i))) :=
              OffendedVoterModel.Foundations.Probability.massOf_union_le _ _ _
          _ ≤ OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.filter (P a)) +
              ∑ i ∈ s, OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.filter (P i)) := by
              linarith [ih]
  simpa using h Finset.univ

/-- The good degree event family, uniform in the vertex. -/
@[expose] def bDOfAll (q : ℝ) (ε η γ γt : ℝ) (L : ℕ → ℕ) (tD : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ∀ v : Fin N,
    ¬ evDegH (ε := ε) (η := η) (γ := γ) (γt := γt) q v (L N) (tD N) ω

/-- **Assembly with the degree event uniform in the vertex.** The five mass bounds are
stated for the bad sets (the complements of the good event families), exactly as produced
by the Freedman tail lemmas; the degree bound is for the union over all vertices. -/
theorem epochConcGoodMassBound_of_five_freedman_all
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD tP tM tR : ℕ → ℝ} {errA errD errP errM errR : ℕ → ℝ}
    {iM : (N : ℕ) → Fin N} {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    (hA : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η γmax γtmax L tA N ω)) ≤ errA N)
    (hD : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η γmax γtmax L tD N ω)) ≤ errD N)
    (hP : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bPOf q ε η γmax γtmax L tP N ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bMOf q ε η γmax γtmax iM L tM N ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bROf q ε η γmax γtmax aR vR L tR N ω)) ≤ errR N)
    (hTele : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))) →
        ¬ EpochMartingaleGood
          (bAOf q ε η γmax γtmax L tA N)
          (bDOfAll q ε η γmax γtmax L tD N)
          (bPOf q ε η γmax γtmax L tP N)
          (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) ω) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errP N + errM N + errR N) := by
  classical
  refine epochConcGoodMassBound_of_five
    (bA := bAOf q ε η γmax γtmax L tA)
    (bD := bDOfAll q ε η γmax γtmax L tD)
    (bP := bPOf q ε η γmax γtmax L tP)
    (bM := bMOf q ε η γmax γtmax iM L tM)
    (bR := bROf q ε η γmax γtmax aR vR L tR)
    hTele ?_
  intro k N s0 hgood hstop
  have hu := massOf_not_epochMartingaleGood_le
    (μ := OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
    (bAOf q ε η γmax γtmax L tA N) (bDOfAll q ε η γmax γtmax L tD N)
    (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
    (bROf q ε η γmax γtmax aR vR L tR N)
  linarith [hu, hA N s0, hD N s0, hP N s0, hM N s0, hR N s0]

/-- **`hTele` from the stopped teleology.** On a supported stopped path with the same
start, the conjunction of the five good events implies `EpochConcGood`, provided the
gated drift control and the threshold inequalities hold. -/
theorem hTele_of_stopped_incA_incDegH {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (L : ℕ) (ω : Fin (L + 1) → State N) (s0 : State N)
    {δA δd tA tD ΔA Δd : ℝ}
    (hstart : ω 0 = s0)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (hdrift : StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L ΔA Δd ω)
    (hδA : tA + ΔA ≤ δA) (hδd : tD + Δd ≤ δd)
    (bP bM bR : (Fin (L + 1) → State N) → Prop) :
    EpochMartingaleGood
      (bAOf q ε η γ γt L (fun _ => tA) N)
      (bDOfAll q ε η γ γt L (fun _ => tD) N) bP bM bR ω →
    EpochConcGood δA δd s0 (ω (Fin.last L)) := by
  intro hgood
  refine epochConcGood_of_stopped_incA_incDegH q hq0 hq1 L ω s0 hstart hsupp ?_ ?_ hdrift hδA hδd
  · simpa [bAOf, evA] using hgood.1
  · intro v
    simpa [bDOfAll, evDegH] using hgood.2.1 v

/-- **End-to-end epoch concentration mass bound.** The five bad-set mass bounds and the
supported `hTele` implication give `EpochConcGoodMassBound`, with the gated drift control
and the threshold inequalities as the only extra hypotheses. The passage from the
supported implication to the full path space uses `massOf_filter_mono_support`. -/
theorem epochConcGoodMassBound_of_five_freedman_support
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD tP tM tR : ℕ → ℝ} {errA errD errP errM errR : ℕ → ℝ}
    {iM : (N : ℕ) → Fin N} {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    {ΔA Δd : ℕ → ℕ → ℝ}
    (hA : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η γmax γtmax L tA N ω)) ≤ errA N)
    (hD : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η γmax γtmax L tD N ω)) ≤ errD N)
    (hP : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bPOf q ε η γmax γtmax L tP N ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bMOf q ε η γmax γtmax iM L tM N ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bROf q ε η γmax γtmax aR vR L tR N ω)) ≤ errR N)
    (hdrift : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0).support →
      StoppedEpochDriftControl (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N)
        (ΔA N k) (Δd N k) ω)
    (hδA : ∀ (N k : ℕ), tA N + ΔA N k ≤ δA N k)
    (hδd : ∀ (N k : ℕ), tD N + Δd N k ≤ δd N k) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errP N + errM N + errR N) := by
  classical
  intro k N s0 hgood hstop
  have hu := massOf_not_epochMartingaleGood_le
    (μ := OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
    (bAOf q ε η γmax γtmax L tA N) (bDOfAll q ε η γmax γtmax L tD N)
    (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
    (bROf q ε η γmax γtmax aR vR L tR N)
  have hupper : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochMartingaleGood
          (bAOf q ε η γmax γtmax L tA N) (bDOfAll q ε η γmax γtmax L tD N)
          (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) ω)) ≤
      errA N + errD N + errP N + errM N + errR N := by
    linarith [hu, hA N s0, hD N s0, hP N s0, hM N s0, hR N s0]
  calc OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N)))))
      ≤ OffendedVoterModel.Foundations.Probability.massOf
          (OffendedVoterModel.Foundations.Probability.pathPMF
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
          (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
            ¬ EpochMartingaleGood
              (bAOf q ε η γmax γtmax L tA N) (bDOfAll q ε η γmax γtmax L tD N)
              (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
              (bROf q ε η γmax γtmax aR vR L tR N) ω)) := by
        apply OffendedVoterModel.Foundations.Probability.massOf_filter_mono_support
        intro ω hω hECG hEMG
        exact hECG (hTele_of_stopped_incA_incDegH q hq0 hq1 (L N) ω s0
          (OffendedVoterModel.Foundations.Probability.pathPMF_support_zero
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0 hω)
          hω (hdrift k N s0 ω hω) (hδA N k) (hδd N k)
          (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) hEMG)
    _ ≤ errA N + errD N + errP N + errM N + errR N := hupper

/-- Per-step bound for the gated `A` drift. -/
theorem norm_gatedDriftA_step_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} {s : State N} (hs : ¬ bootstrapStop q ε η γ γt N s) (hN : 2 ≤ N) :
    ‖((1 - q) / (s.discordantEdges.card : ℝ)) •
        (discAdjMatrix s -
          ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)‖ ≤ 4 := by
  have hne := discordantEdges_nonempty_of_not_bootstrapStop hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hd1 : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  obtain ⟨hc0, hc1⟩ := deletionCoef_bounds q hq0 hq1 s hne
  have hAd : ‖discAdjMatrix s‖ ≤ 2 * (s.discordantEdges.card : ℝ) := l2_opNorm_discAdjMatrix_le s
  have hJ : ‖onesMatrix N‖ ≤ (N : ℝ) := l2_opNorm_onesMatrix_le
  have hsplit : ‖discAdjMatrix s -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ ≤
      2 * (s.discordantEdges.card : ℝ) +
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * (N : ℝ) := by
    calc ‖discAdjMatrix s -
          ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖
        ≤ ‖discAdjMatrix s‖ + ‖((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ :=
          norm_sub_le _ _
      _ ≤ 2 * (s.discordantEdges.card : ℝ) +
          ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * (N : ℝ) := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          gcongr
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  have hNdiv : (N : ℝ) / (Nat.choose N 2 : ℝ) ≤ 2 := by
    rw [hCN]
    have hden : (0:ℝ) < (N:ℝ) * ((N:ℝ) - 1) / 2 := by
      have : (0:ℝ) < (N:ℝ) - 1 := by linarith
      positivity
    rw [div_le_iff₀ hden]
    nlinarith [hN2, hNpos.le]
  have hkey : (1 - q) / (s.discordantEdges.card : ℝ) *
      (2 * (s.discordantEdges.card : ℝ) +
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * (N : ℝ)) ≤ 4 := by
    have h1 : (1 - q) / (s.discordantEdges.card : ℝ) *
        (2 * (s.discordantEdges.card : ℝ)) ≤ 2 := by
      rw [show (1 - q) / (s.discordantEdges.card : ℝ) *
          (2 * (s.discordantEdges.card : ℝ)) =
          2 * ((1 - q) / (s.discordantEdges.card : ℝ) * (s.discordantEdges.card : ℝ)) by ring,
        div_mul_cancel₀ _ (ne_of_gt hd)]
      linarith
    have h2 : (1 - q) / (s.discordantEdges.card : ℝ) *
        (((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * (N : ℝ)) ≤ 2 := by
      rw [show (1 - q) / (s.discordantEdges.card : ℝ) *
          (((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * (N : ℝ)) =
          (1 - q) * ((N : ℝ) / (Nat.choose N 2 : ℝ)) by
        field_simp]
      nlinarith [hq0, hq1, hNdiv]
    nlinarith [h1, h2]
  nlinarith [hsplit, hkey, hc0]

/-- Per-step bound for the gated degree drift. -/
theorem abs_gatedDriftD_step_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} {s : State N} (hs : ¬ bootstrapStop q ε η γ γt N s) (hN : 2 ≤ N)
    (v : Fin N) :
    |((1 - q) / (s.discordantEdges.card : ℝ)) *
        (discRowSum s v -
          ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1))| ≤
      (N : ℝ) + 1 := by
  have hne := discordantEdges_nonempty_of_not_bootstrapStop hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hd1 : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  obtain ⟨hc0, hc1⟩ := deletionCoef_bounds q hq0 hq1 s hne
  obtain ⟨hrow0, hrow1⟩ := discRowSum_bounds s v
  have hz0 : 0 ≤ ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1) := by
    have : (0:ℝ) ≤ (N:ℝ) - 1 := by linarith
    positivity
  have hinner : |discRowSum s v -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)| ≤
      (N : ℝ) + ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1) := by
    rw [abs_le]
    constructor <;> nlinarith [hrow0, hrow1, hz0]
  rw [abs_mul, abs_of_nonneg hc0]
  have hkey : (1 - q) / (s.discordantEdges.card : ℝ) *
      ((N : ℝ) + ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)) ≤
      (N : ℝ) + 1 := by
    have h1 : (1 - q) / (s.discordantEdges.card : ℝ) * (N : ℝ) ≤ (N : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith [hq0, hq1, hd1, hNpos.le]
    have h2 : (1 - q) / (s.discordantEdges.card : ℝ) *
        (((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)) ≤ 1 := by
      rw [show (1 - q) / (s.discordantEdges.card : ℝ) *
          (((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)) =
          (1 - q) * (((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)) by
        field_simp]
      have hle : ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ) ≤ 1 := by
        rw [div_le_one hC]
        nlinarith [hCN, hN2]
      nlinarith [hq0, hq1, hle]
    nlinarith [h1, h2]
  nlinarith [hinner, hkey, hc0]

/-- **The stopped drift control is provable with explicit constants.** The operator-norm
drift is at most `4L` and the per-vertex degree drift at most `(N+1)L`, by the per-step
bounds and the triangle inequality. -/
theorem stoppedEpochDriftControl_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (L : ℕ) (ω : Fin (L + 1) → State N) :
    StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
      (4 * (L : ℝ)) (((N : ℝ) + 1) * (L : ℝ)) ω := by
  constructor
  · calc ‖∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (discAdjMatrix (ω n.castSucc) -
              (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                onesMatrix N)‖
        ≤ ∑ n : Fin L,
            ‖if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
              else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
                (discAdjMatrix (ω n.castSucc) -
                  (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                    onesMatrix N)‖ := norm_sum_le _ _
      _ ≤ ∑ _n : Fin L, (4 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases h : bootstrapStop q ε η γ γt N (ω n.castSucc)
          · simp [h]
          · simp only [h, ite_false]
            exact norm_gatedDriftA_step_le q hq0 hq1 h hN
      _ = 4 * (L : ℝ) := by simp; ring
  · intro v
    calc |∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1))|
        ≤ ∑ n : Fin L,
            |if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
              else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                (discRowSum (ω n.castSucc) v -
                  ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                    ((N : ℝ) - 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin L, ((N : ℝ) + 1) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases h : bootstrapStop q ε η γ γt N (ω n.castSucc)
          · simp [h]; positivity
          · simp only [h, ite_false]
            exact abs_gatedDriftD_step_le q hq0 hq1 h hN v
      _ = ((N : ℝ) + 1) * (L : ℝ) := by simp; ring

set_option linter.style.haveILetI false in
/-- For `N ≤ 1` every state is absorbed. -/
theorem isAbsorbed_of_le_one {N : ℕ} (hN : N ≤ 1) (s : State N) : s.IsAbsorbed := by
  haveI : Subsingleton (Fin N) := ⟨fun a b => Fin.ext (by omega)⟩
  have hnot : ∀ e, e ∉ s.edges := by
    intro e he
    have hdiag : e.IsDiag := by
      induction e using Sym2.ind with
      | _ a b =>
          rw [Sym2.mk_isDiag_iff]
          exact Subsingleton.elim a b
    exact s.loopless e he hdiag
  have hempty : s.edges = ∅ := by
    ext e
    simp [hnot e]
  simp [State.IsAbsorbed, State.discordantEdges, hempty]

/-- **The stopped drift control, for every `N`.** For `N ≥ 2` it is the per-step bound;
for `N ≤ 1` every state is absorbed and the gated sums vanish. -/
theorem stoppedEpochDriftControl_all {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (L : ℕ) (ω : Fin (L + 1) → State N) :
    StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
      (4 * (L : ℝ)) (((N : ℝ) + 1) * (L : ℝ)) ω := by
  by_cases hN : 2 ≤ N
  · exact stoppedEpochDriftControl_le q hq0 hq1 hN L ω
  · have hN1 : N ≤ 1 := by omega
    have hstop : ∀ n : Fin L, bootstrapStop q ε η γ γt N (ω n.castSucc) :=
      fun n => Or.inl (isAbsorbed_of_le_one hN1 _)
    constructor
    · have hzero : ∀ n : Fin L,
          (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
            else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
              (discAdjMatrix (ω n.castSucc) -
                (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                  onesMatrix N)) = 0 := fun n => by simp [hstop n]
      simp only [hzero, Finset.sum_const_zero, norm_zero]
      positivity
    · intro v
      have hzero : ∀ n : Fin L,
          (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
            else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (discRowSum (ω n.castSucc) v -
                ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                  ((N : ℝ) - 1))) = 0 := fun n => by simp [hstop n]
      simp only [hzero, Finset.sum_const_zero, abs_zero]
      positivity

/-- **End-to-end epoch mass bound with no drift hypothesis.** The gated drift control is
discharged with constants `4L` and `(N+1)L`; the threshold inequalities absorb them. -/
theorem epochConcGoodMassBound_of_five_freedman_noDrift
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD tP tM tR : ℕ → ℝ} {errA errD errP errM errR : ℕ → ℝ}
    {iM : (N : ℕ) → Fin N} {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    (hA : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η γmax γtmax L tA N ω)) ≤ errA N)
    (hD : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η γmax γtmax L tD N ω)) ≤ errD N)
    (hP : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bPOf q ε η γmax γtmax L tP N ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bMOf q ε η γmax γtmax iM L tM N ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bROf q ε η γmax γtmax aR vR L tR N ω)) ≤ errR N)
    (hδA : ∀ (N k : ℕ), tA N + 4 * (L N : ℝ) ≤ δA N k)
    (hδd : ∀ (N k : ℕ), tD N + ((N : ℝ) + 1) * (L N : ℝ) ≤ δd N k) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errP N + errM N + errR N) := by
  exact epochConcGoodMassBound_of_five_freedman_support
    (ΔA := fun N _ => 4 * (L N : ℝ)) (Δd := fun N _ => ((N : ℝ) + 1) * (L N : ℝ))
    hA hD hP hM hR
    (fun k N s0 ω _ => stoppedEpochDriftControl_all q hq0 hq1 (L N) ω) hδA hδd

/-- **`hTele` with the good-start and non-stopped hypotheses carried explicitly.** The
good-start and `¬ bootstrapStop` facts are the ones supplied by the bootstrap composition;
the teleology itself only uses the support, the start equality and the gated drift control. -/
theorem hTele_of_stopped_incA_incDegH_good {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (L : ℕ) (ω : Fin (L + 1) → State N) (s0 : State N)
    {δA δd tA tD ΔA Δd : ℝ} {γs γts : ℕ → ℝ}
    (_hgood : GoodGraph N (γs 0) (γts 0) s0)
    (_hstop : ¬ bootstrapStop q ε η γ γt N s0)
    (hstart : ω 0 = s0)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (hdrift : StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L ΔA Δd ω)
    (hδA : tA + ΔA ≤ δA) (hδd : tD + Δd ≤ δd)
    (bP bM bR : (Fin (L + 1) → State N) → Prop) :
    EpochMartingaleGood
      (bAOf q ε η γ γt L (fun _ => tA) N)
      (bDOfAll q ε η γ γt L (fun _ => tD) N) bP bM bR ω →
    EpochConcGood δA δd s0 (ω (Fin.last L)) :=
  hTele_of_stopped_incA_incDegH q hq0 hq1 L ω s0 hstart hsupp hdrift hδA hδd bP bM bR

end OffendedVoterModel.Proof
