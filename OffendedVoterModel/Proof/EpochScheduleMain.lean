module

public import OffendedVoterModel.Proof.EpochScheduleAbsA
public import OffendedVoterModel.Proof.EpochInitial
public import OffendedVoterModel.Proof.NearBoundaryExit

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace OffendedVoterModel.Proof

/-!
# Helpers for the final `hMain` assembly

The two structural facts used to extend the epoch schedule past the growth phase:
`edgeDensity` lies in `[0,1]`, the adjacency perturbation from `p·J` is at most `N` in
operator norm, and hence `GoodGraph` is automatic once `γ p ≥ 1` and `γt p ≥ 1`.
-/

/-- The edge density is nonnegative. -/
theorem edgeDensity_nonneg' {N : ℕ} (s : State N) : 0 ≤ edgeDensity N s := by
  unfold edgeDensity
  positivity

/-- The edge density is at most one. -/
theorem edgeDensity_le_one' {N : ℕ} (s : State N) : edgeDensity N s ≤ 1 := by
  unfold edgeDensity
  by_cases hN : 2 ≤ N
  · have hpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
    rw [div_le_one hpos]
    have hsub : s.edges ⊆ State.completeEdges N := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, s.loopless e he⟩
    calc (s.edges.card : ℝ) ≤ (State.completeEdges N).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (Nat.choose N 2 : ℝ) := by rw [State.completeEdges_card]
  · have hzero : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, div_zero]
    norm_num

/-- The operator norm of `adjMatrix s - p • J` is at most `N` for `p ∈ [0,1]`. -/
theorem norm_adjMatrix_sub_smul_onesMatrix_le {N : ℕ} (s : State N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖adjMatrix s - p • onesMatrix N‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius _).trans ?_
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  calc ∑ i : Fin N, ∑ j : Fin N, ((adjMatrix s - p • onesMatrix N) i j) ^ 2
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : adjMatrix s i j = 0 ∨ adjMatrix s i j = 1 := by
          unfold adjMatrix
          split_ifs <;> simp
        have h2 : (p • onesMatrix N) i j = p := by
          simp [onesMatrix]
        rw [Matrix.sub_apply, h2]
        rcases h1 with h | h <;> rw [h]
        · nlinarith [hp0, hp1, sq_nonneg (0 - p)]
        · nlinarith [hp0, hp1, sq_nonneg (1 - p)]
    _ = (N : ℝ) ^ 2 := by simp [sq]

/-- If `γ p ≥ 1` and `γt p ≥ 1`, then any state of density `p` satisfies the good-graph
invariant at `(γ, γt)`. -/
theorem goodGraph_of_one_le_mul_density {N : ℕ} {γ γt : ℝ} (s : State N) (hN : 0 < N)
    (hγ : 1 ≤ γ * edgeDensity N s) (hγt : 1 ≤ γt * edgeDensity N s) :
    GoodGraph N γ γt s := by
  have hp0 : 0 ≤ edgeDensity N s := edgeDensity_nonneg' s
  have hp1 : edgeDensity N s ≤ 1 := edgeDensity_le_one' s
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold GoodGraph
  dsimp only
  constructor
  · intro v
    have hdeg0 : (0 : ℝ) ≤ (s.toSimpleGraph.degree v : ℝ) := Nat.cast_nonneg _
    have hdegN : (s.toSimpleGraph.degree v : ℝ) ≤ (N : ℝ) := by
      have hsub : s.toSimpleGraph.neighborFinset v ⊆ Finset.univ.erase v := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun h => hw.ne h.symm
      have hcard : s.toSimpleGraph.neighborFinset v ⊆ Finset.univ.erase v := hsub
      have h1 : (s.toSimpleGraph.neighborFinset v).card ≤ (Finset.univ.erase v).card :=
        Finset.card_le_card hcard
      have h2 : (Finset.univ.erase v).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin]
      have h3 := SimpleGraph.card_neighborFinset_eq_degree (G := s.toSimpleGraph) v
      rw [h3] at h1
      have : (s.toSimpleGraph.degree v : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        rw [← h2]
        exact_mod_cast h1
      have h4 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.sub_le N 1
      linarith
    have hpN0 : 0 ≤ edgeDensity N s * ((N : ℝ) - 1) :=
      mul_nonneg hp0 (by linarith)
    have hpN1 : edgeDensity N s * ((N : ℝ) - 1) ≤ (N : ℝ) - 1 := by
      have h1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
      nlinarith [hp1, h1]
    have htarget : (N : ℝ) ≤ γt * edgeDensity N s * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hγt hN0.le
      nlinarith [h]
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · have htarget : (N : ℝ) ≤ γ * edgeDensity N s * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hγ hN0.le
      nlinarith [h]
    exact (norm_adjMatrix_sub_smul_onesMatrix_le s hp0 hp1).trans htarget

/-- **Per-epoch concentration assembly at a fixed `(N,k)`.** -/
theorem epochConcSched_at {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD : ℕ → ℝ} {ΔA Δd : ℕ → ℕ → ℝ} {errA errD errDrift : ℕ → ℝ}
    {N k : ℕ} {s0 : State N}
    (hδA_le : tA N + ΔA N k ≤ δA N k)
    (hδd_le : tD N + Δd N k ≤ δd N k)
    (hA : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1
          (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bAOf q ε η (γs N (k + 1)) (γts N (k + 1)) L tA N ω)) ≤ errA N)
    (hD : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1
          (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bDOfAll q ε η (γs N (k + 1)) (γts N (k + 1)) L tD N ω)) ≤ errD N)
    (hDrift : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1
          (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ StoppedEpochDriftControl (ε := ε) (η := η)
          (γ := γs N (k + 1)) (γt := γts N (k + 1)) q (L N) (ΔA N k) (Δd N k) ω))
      ≤ errDrift N) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1
          (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))) ≤
      errA N + errD N + errDrift N := by
  let p := OffendedVoterModel.Foundations.Probability.pathPMF
    (stoppedStep q hq0 hq1
      (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0
  let bA : (Fin (L N + 1) → State N) → Prop :=
    bAOf q ε η (γs N (k + 1)) (γts N (k + 1)) L tA N
  let bD : (Fin (L N + 1) → State N) → Prop :=
    bDOfAll q ε η (γs N (k + 1)) (γts N (k + 1)) L tD N
  let bZ : (Fin (L N + 1) → State N) → Prop :=
    StoppedEpochDriftControl (ε := ε) (η := η)
      (γ := γs N (k + 1)) (γt := γts N (k + 1)) q (L N) (ΔA N k) (Δd N k)
  have hmono :
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))) ≤
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ (bA ω ∧ bD ω ∧ bZ ω))) := by
    apply OffendedVoterModel.Foundations.Probability.massOf_filter_mono_support
    intro ω hω hECG ⟨hAω, hDω, hZω⟩
    exact hECG (hTele_of_stopped_incA_incDegH
      (δA := δA N k) (δd := δd N k) (tA := tA N) (tD := tD N)
      (ΔA := ΔA N k) (Δd := Δd N k)
      q hq0 hq1 (L N) ω s0
      (OffendedVoterModel.Foundations.Probability.pathPMF_support_zero
        (stoppedStep q hq0 hq1
          (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0 hω)
      hω hZω (hδA_le) (hδd_le)
      (fun _ => True) (fun _ => True) (fun _ => True)
      ⟨hAω, hDω, trivial, trivial, trivial⟩)
  have hsub :
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ (bA ω ∧ bD ω ∧ bZ ω)) ⊆
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω) ∪
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω)) ∪
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω) := by
    intro ω hω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    tauto
  have h1 := OffendedVoterModel.Foundations.Probability.massOf_le_massOf p hsub
  have h2 := OffendedVoterModel.Foundations.Probability.massOf_union_le p
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω) ∪
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω))
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω))
  have h3 := OffendedVoterModel.Foundations.Probability.massOf_union_le p
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω))
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω))
  have hA' : OffendedVoterModel.Foundations.Probability.massOf p
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω)) ≤ errA N := hA
  have hD' : OffendedVoterModel.Foundations.Probability.massOf p
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω)) ≤ errD N := hD
  have hDrift' : OffendedVoterModel.Foundations.Probability.massOf p
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω)) ≤ errDrift N := hDrift
  change OffendedVoterModel.Foundations.Probability.massOf p
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))) ≤
    errA N + errD N + errDrift N
  calc OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N)))))
      ≤ OffendedVoterModel.Foundations.Probability.massOf p
          (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
            ¬ (bA ω ∧ bD ω ∧ bZ ω))) := hmono
    _ ≤ OffendedVoterModel.Foundations.Probability.massOf p
          ((Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω) ∪
            Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω)) ∪
            Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω)) := h1
    _ ≤ OffendedVoterModel.Foundations.Probability.massOf p
          (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω) ∪
            Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω)) +
          OffendedVoterModel.Foundations.Probability.massOf p
            (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω)) := h2
    _ ≤ (OffendedVoterModel.Foundations.Probability.massOf p
            (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω)) +
          OffendedVoterModel.Foundations.Probability.massOf p
            (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω))) +
          OffendedVoterModel.Foundations.Probability.massOf p
            (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω)) := by
        linarith [h3]
    _ ≤ errA N + errD N + errDrift N := by linarith [hA', hD', hDrift']

set_option maxHeartbeats 1000000 in
/-- **Per-epoch bootstrap at a fixed `(N,k)`.** From the concentration bound at the
scheduled envelope `E_k = γs(k+1)` and the arithmetic budget, the `E_k`-stopped epoch
lands outside `GoodGraph(γs(k+1))` with mass at most `errA + errD + errDrift`. -/
theorem epochStepSched_at {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD : ℕ → ℝ} {ΔA Δd : ℕ → ℕ → ℝ} {errA errD errDrift : ℕ → ℝ}
    {εg : ℝ} (hεg : 0 < εg)
    {N k : ℕ} {s0 : State N}
    (hConc : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1
          (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))) ≤
      errA N + errD N + errDrift N)
    (hγs_step : γs N (k + 1) =
      γs N k * (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2)
    (hγts_step : γts N (k + 1) =
      γts N k * (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2)
    (hγs_nonneg : 0 ≤ γs N k) (hγts_nonneg : 0 ≤ γts N k)
    (hδA_le : δA N k ≤ tA N + ΔA N k) (hδd_le : δd N k ≤ tD N + Δd N k)
    (hδA : tA N + ΔA N k + edgeDensity N s0 *
        ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
      γs N k * edgeDensity N s0 * (N : ℝ) *
        ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))))
    (hδd : tD N + Δd N k ≤
      γts N k * edgeDensity N s0 * (N : ℝ) *
        ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))))
    (hεs0 : εg ≤ edgeDensity N s0) (hε_le : ε ≤ edgeDensity N s0)
    (hεp : ∀ s' : State N, EpochReachable (L N) s0 s' →
      ε ≤ edgeDensity N s0 → εg ≤ edgeDensity N s')
    (hgood : GoodGraph N (γs N k) (γts N k) s0) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1
          (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
      (Finset.univ.filter (fun t : State N =>
        ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t)) ≤
      errA N + errD N + errDrift N := by
  let Es : ℝ := γs N (k + 1)
  let Ets : ℝ := γts N (k + 1)
  have hα : 0 ≤ (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)) := by positivity
  have hγle : γs N k ≤ Es := by
    rw [show Es = γs N (k + 1) from rfl, hγs_step]
    have h1α : (1 : ℝ) ≤
        (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2 := by
      nlinarith [hα]
    simpa using mul_le_mul_of_nonneg_left h1α hγs_nonneg
  have hγtle : γts N k ≤ Ets := by
    rw [show Ets = γts N (k + 1) from rfl, hγts_step]
    have h1α : (1 : ℝ) ≤
        (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2 := by
      nlinarith [hα]
    simpa using mul_le_mul_of_nonneg_left h1α hγts_nonneg
  let K : State N → PMF (State N) :=
    stoppedStep q hq0 hq1 (bootstrapStop q ε η Es Ets N)
  let p : PMF (Fin (L N + 1) → State N) :=
    OffendedVoterModel.Foundations.Probability.pathPMF K (L N) s0
  let bad : Finset (State N) :=
    Finset.univ.filter (fun t : State N =>
      ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t)
  have hmap : p.map (fun ω => ω (Fin.last (L N))) =
      OffendedVoterModel.Foundations.Probability.iterateKernel K (L N) s0 :=
    OffendedVoterModel.Foundations.Probability.pathPMF_map_last _ _ _
  have hGronwall : ∀ (s' : State N),
      EpochConcGood (δA N k) (δd N k) s0 s' →
      EpochReachable (L N) s0 s' →
        γs N k * edgeDensity N s0 * (N : ℝ) + δA N k ≤
          γs N (k + 1) * edgeDensity N s' * (N : ℝ) ∧
        γts N k * edgeDensity N s0 * (N : ℝ) + δd N k ≤
          γts N (k + 1) * edgeDensity N s' * (N : ℝ) := by
    intro s' hconc hreach
    have hεp' : εg ≤ edgeDensity N s' := hεp s' hreach hε_le
    have hδA' : δA N k + edgeDensity N s0 *
        ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
        γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
      linarith [hδA_le, hδA]
    have hδd' : δd N k ≤
        γts N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) :=
      le_trans hδd_le hδd
    rw [hγs_step, hγts_step]
    exact epochGronwallStep_gen (L := L N) (ε := εg) (N := N)
      (by
        by_contra hlt
        have hchoose : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hp0 : edgeDensity N s0 = 0 := by simp [edgeDensity, hchoose]
        linarith [hεg, hεs0, hp0]) hεg
      hγs_nonneg hγts_nonneg hgood hreach hεp' hconc hδA' hδd'
  rw [← hmap, OffendedVoterModel.Proof.massOf_map_eq]
  let Bset : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω =>
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))
  let Cset : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω => ¬ EpochReachable (L N) s0 (ω (Fin.last (L N))))
  have hzero : OffendedVoterModel.Foundations.Probability.massOf p Cset = 0 := by
    exact massOf_pathPMF_not_reachable_eq_zero q hq0 hq1 (L N) s0
  have hsub : (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        (fun ω => ω (Fin.last (L N))) ω ∈ bad)) ⊆ Bset ∪ Cset := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Bset, Cset, bad] at hω ⊢
    by_cases hreach : EpochReachable (L N) s0 (ω (Fin.last (L N)))
    · left
      intro hconc
      exact hω (endpoint_goodGraph_of_epochConcGood hgood hconc
        (hGronwall (ω (Fin.last (L N))) hconc hreach).1
        (hGronwall (ω (Fin.last (L N))) hconc hreach).2)
    · right
      exact hreach
  have hB : OffendedVoterModel.Foundations.Probability.massOf p Bset ≤ errA N + errD N + errDrift N := hConc
  calc OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          (fun ω => ω (Fin.last (L N))) ω ∈ bad))
      ≤ OffendedVoterModel.Foundations.Probability.massOf p (Bset ∪ Cset) :=
        OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub
    _ ≤ OffendedVoterModel.Foundations.Probability.massOf p Bset + OffendedVoterModel.Foundations.Probability.massOf p Cset :=
        OffendedVoterModel.Foundations.Probability.massOf_union_le _ _ _
    _ = OffendedVoterModel.Foundations.Probability.massOf p Bset := by rw [hzero, add_zero]
    _ ≤ errA N + errD N + errDrift N := hB

end OffendedVoterModel.Proof
