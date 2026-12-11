module

public import OffendedVoterModel.Proof.EpochBootstrapDrift
public import OffendedVoterModel.Proof.EpochDriftMassSharp
public import OffendedVoterModel.Foundations.Probability.StoppedKernel

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Scheduled-envelope one-epoch bootstrap

The concentration bound is applied at the *scheduled* envelope `E_k = γs N (k+1)` rather
than at the fixed outer envelope `γmax`. Every unstopped state of the `E_k`-stopped chain
satisfies `GoodGraph E_k` by definition, so the drift control at `E_k` is available without
an annulus argument. The kernel comparison `massOf_iterate_stopped_le_of_stop_subset` then
upgrades the per-epoch `E_k` bound to the fixed-`γmax` chain of `OneEpochBootstrapProp`.
-/

/-- Monotonicity of the good-graph invariant in the two constants. -/
theorem GoodGraph_mono {N : ℕ} {γ γt γ' γt' : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) (hγ : γ ≤ γ') (hγt : γt ≤ γt') :
    GoodGraph N γ' γt' s := by
  have hp : 0 ≤ edgeDensity N s := by unfold edgeDensity; positivity
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  constructor
  · intro v
    exact (h.1 v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγt hp) hN)
  · exact h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hp) hN)

/-- **Scheduled concentration mass bound.** The `E_k = γs(k+1)`-stopped chain's mass on
paths whose endpoint perturbation is not `EpochConcGood` is at most `errConc N`. -/
@[expose] def EpochConcGoodMassBoundSched (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε η : ℝ) (γs γts : ℕ → ℕ → ℝ) (δA δd : ℕ → ℕ → ℝ) (L : ℕ → ℕ)
    (errConc : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (N : ℕ) (s0 : State N),
    GoodGraph N (γs N k) (γts N k) s0 →
    ¬ bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N s0 →
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1
          (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))) ≤ errConc N

/-- **Concentration mass bound at the scheduled envelope.** Same as
`epochConcGoodMassBound_of_drift` with `γmax := γs N (k+1)`, `γtmax := γts N (k+1)`. -/
theorem epochConcGoodMassBoundSched_of_drift
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD : ℕ → ℝ} {ΔA Δd : ℕ → ℕ → ℝ} {errA errD errDrift : ℕ → ℝ}
    (hA : ∀ (k N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η (γs N (k + 1)) (γts N (k + 1)) L tA N ω)) ≤ errA N)
    (hD : ∀ (k N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η (γs N (k + 1)) (γts N (k + 1)) L tD N ω)) ≤ errD N)
    (hDrift : ∀ (k N : ℕ) (s0 : State N),
      ¬ bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N s0 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ StoppedEpochDriftControl (ε := ε) (η := η)
            (γ := γs N (k + 1)) (γt := γts N (k + 1))
            q (L N) (ΔA N k) (Δd N k) ω)) ≤ errDrift N)
    (hδA : ∀ (N k : ℕ), tA N + ΔA N k ≤ δA N k)
    (hδd : ∀ (N k : ℕ), tD N + Δd N k ≤ δd N k) :
    EpochConcGoodMassBoundSched q hq0 hq1 ε η γs γts δA δd L
      (fun N => errA N + errD N + errDrift N) := by
  intro k N s0 _hgood hstop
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
      hω hZω (hδA N k) (hδd N k)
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
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω)) ≤ errA N :=
    hA k N s0
  have hD' : OffendedVoterModel.Foundations.Probability.massOf p
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω)) ≤ errD N :=
    hD k N s0
  have hDrift' : OffendedVoterModel.Foundations.Probability.massOf p
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω)) ≤ errDrift N :=
    hDrift k N s0 hstop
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
/-- **One-epoch bootstrap at the scheduled envelope.** On the `E_k = γs(k+1)`-stopped
chain, the endpoint is in `GoodGraph(γs(k+1))` except with mass at most `err`. -/
theorem oneEpochBootstrapPropSched_of_drift
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ} {tA tD : ℕ → ℝ} {ΔA Δd : ℕ → ℕ → ℝ}
    {errA errD errDrift : ℕ → ℝ}
    {εg : ℝ} (hεg : 0 < εg)
    (hConc : EpochConcGoodMassBoundSched q hq0 hq1 ε η γs γts δA δd L
      (fun N => errA N + errD N + errDrift N))
    (hγs : ∀ N k : ℕ,
      γs N (k + 1) = γs N k * (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2)
    (hγts : ∀ N k : ℕ,
      γts N (k + 1) = γts N k * (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2)
    (hγs_nonneg : ∀ N k : ℕ, 0 ≤ γs N k)
    (hγts_nonneg : ∀ N k : ℕ, 0 ≤ γts N k)
    (hδA_le : ∀ N k : ℕ, δA N k ≤ tA N + ΔA N k)
    (hδd_le : ∀ N k : ℕ, δd N k ≤ tD N + Δd N k)
    (hδA : ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (γs N k) (γts N k) s0 →
      tA N + ΔA N k + edgeDensity N s0 * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
        γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))))
    (hδd : ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (γs N k) (γts N k) s0 →
      tD N + Δd N k ≤
        γts N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))))
    (hεs0 : ∀ (N k : ℕ) (s0 : State N),
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (γs N k) (γts N k) s0 → εg ≤ edgeDensity N s0)
    (hεp : ∀ (N : ℕ) (s0 s' : State N),
      EpochReachable (L N) s0 s' → ε ≤ edgeDensity N s0 → εg ≤ edgeDensity N s') :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      GoodGraph N (γs N k) (γts N k) s0 →
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel
          (stoppedStep q hq0 hq1
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
        (Finset.univ.filter (fun t : State N =>
          ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t)) ≤
        errA N + errD N + errDrift N := by
  filter_upwards [hδA, hδd] with N hδA_N hδd_N
  intro k s0 hgood hnotstopMax
  let Es : ℝ := γs N (k + 1)
  let Ets : ℝ := γts N (k + 1)
  have hα : 0 ≤ (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)) := by positivity
  have hγle : γs N k ≤ Es := by
    rw [show Es = γs N (k + 1) from rfl, hγs N k]
    have h1α : (1 : ℝ) ≤ (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2 := by
      nlinarith [hα]
    simpa using mul_le_mul_of_nonneg_left h1α (hγs_nonneg N k)
  have hγtle : γts N k ≤ Ets := by
    rw [show Ets = γts N (k + 1) from rfl, hγts N k]
    have h1α : (1 : ℝ) ≤ (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2 := by
      nlinarith [hα]
    simpa using mul_le_mul_of_nonneg_left h1α (hγts_nonneg N k)
  have hgoodE : GoodGraph N Es Ets s0 := GoodGraph_mono hgood hγle hγtle
  have hnotstopE : ¬ bootstrapStop q ε η Es Ets N s0 := by
    intro h
    apply hnotstopMax
    rcases h with h | h | h | h
    · exact bootstrapStop_of_absorbed h
    · exact bootstrapStop_of_sparse h
    · exact bootstrapStop_of_nearBoundary h
    · exact bootstrapStop_of_not_good (fun hg => h (GoodGraph_mono hgood hγle hγtle))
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
    have hεp0 : εg ≤ edgeDensity N s0 := hεs0 N k s0 hnotstopMax hgood
    have hp0pos : 0 < edgeDensity N s0 := lt_of_lt_of_le hεg hεp0
    have hN : 2 ≤ N := by
      by_contra hlt
      have hchoose : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hp0 : edgeDensity N s0 = 0 := by
        simp [edgeDensity, hchoose]
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
    have hγ0 : 0 ≤ γs N k := by
      have hnorm : 0 ≤ γs N k * edgeDensity N s0 * (N : ℝ) :=
        le_trans (norm_nonneg _) hgood.2
      have hprod : 0 < edgeDensity N s0 * (N : ℝ) := mul_pos hp0pos hNpos
      have hnorm' : 0 ≤ γs N k * (edgeDensity N s0 * (N : ℝ)) := by linarith
      exact nonneg_of_mul_nonneg_left hnorm' hprod
    have hγt0 : 0 ≤ γts N k := by
      let v0 : Fin N := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hN⟩
      have hdeg : 0 ≤ γts N k * edgeDensity N s0 * (N : ℝ) :=
        le_trans (abs_nonneg _) (hgood.1 v0)
      have hprod : 0 < edgeDensity N s0 * (N : ℝ) := mul_pos hp0pos hNpos
      have hdeg' : 0 ≤ γts N k * (edgeDensity N s0 * (N : ℝ)) := by linarith
      exact nonneg_of_mul_nonneg_left hdeg' hprod
    have hε_le : ε ≤ edgeDensity N s0 := by
      have hns : ¬ Sparse N ε s0 := fun h => hnotstopMax (bootstrapStop_of_sparse h)
      have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s0.edges.card : ℝ) := le_of_not_gt hns
      have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
        exact_mod_cast Nat.choose_pos hN
      rw [edgeDensity, le_div_iff₀ hCpos]
      linarith
    have hεp' : εg ≤ edgeDensity N s' := hεp N s0 s' hreach hε_le
    have hδA' : δA N k + edgeDensity N s0 * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
        γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
      linarith [hδA_le N k, hδA_N k s0 hnotstopMax hgood]
    have hδd' : δd N k ≤
        γts N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) :=
      le_trans (hδd_le N k) (hδd_N k s0 hnotstopMax hgood)
    rw [hγs N k, hγts N k]
    exact epochGronwallStep_gen hN hεg hγ0 hγt0 hgood hreach hεp' hconc hδA' hδd'
  -- Unfold the target as the path mass of the endpoint-bad set.
  rw [← hmap, OffendedVoterModel.Proof.massOf_map_eq]
  let B : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω =>
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))
  let C : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω => ¬ EpochReachable (L N) s0 (ω (Fin.last (L N))))
  have hzero : OffendedVoterModel.Foundations.Probability.massOf p C = 0 := by
    exact massOf_pathPMF_not_reachable_eq_zero q hq0 hq1 (L N) s0
  have hsub : (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        (fun ω => ω (Fin.last (L N))) ω ∈ bad)) ⊆ B ∪ C := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      B, C, bad] at hω ⊢
    by_cases hreach : EpochReachable (L N) s0 (ω (Fin.last (L N)))
    · left
      intro hconc
      exact hω (endpoint_goodGraph_of_epochConcGood hgood hconc
        (hGronwall (ω (Fin.last (L N))) hconc hreach).1
        (hGronwall (ω (Fin.last (L N))) hconc hreach).2)
    · right
      exact hreach
  have hB : OffendedVoterModel.Foundations.Probability.massOf p B ≤ errA N + errD N + errDrift N :=
    hConc k N s0 hgood hnotstopE
  calc OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          (fun ω => ω (Fin.last (L N))) ω ∈ bad))
      ≤ OffendedVoterModel.Foundations.Probability.massOf p (B ∪ C) :=
        OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub
    _ ≤ OffendedVoterModel.Foundations.Probability.massOf p B + OffendedVoterModel.Foundations.Probability.massOf p C :=
        OffendedVoterModel.Foundations.Probability.massOf_union_le _ _ _
    _ = OffendedVoterModel.Foundations.Probability.massOf p B := by rw [hzero, add_zero]
    _ ≤ errA N + errD N + errDrift N := hB

set_option maxHeartbeats 1000000 in
/-- **Fixed-envelope one-epoch bootstrap from the scheduled bound.** The kernel comparison
transfers the per-epoch `γs(k+1)` bound to the fixed `γmax`-stopped chain. -/
theorem oneEpochBootstrapProp_of_drift_sched
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ}
    {errA errD errDrift : ℕ → ℝ}
    (hSched : ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      GoodGraph N (γs N k) (γts N k) s0 →
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel
          (stoppedStep q hq0 hq1
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
        (Finset.univ.filter (fun t : State N =>
          ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t)) ≤
        errA N + errD N + errDrift N)
    (hschedule : ∀ N k, γs N k ≤ γmax ∧ γts N k ≤ γtmax) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      GoodGraph N (γs N k) (γts N k) s0 →
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun t : State N =>
          ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t)) ≤
        errA N + errD N + errDrift N := by
  filter_upwards [hSched] with N hSched_N
  intro k s0 hgood hnotstopMax
  let Bad : Finset (State N) :=
    Finset.univ.filter (fun t : State N =>
      ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t)
  have hγle : γs N (k + 1) ≤ γmax := (hschedule N (k + 1)).1
  have hγtle : γts N (k + 1) ≤ γtmax := (hschedule N (k + 1)).2
  have hsub : ∀ s : State N,
      bootstrapStop q ε η γmax γtmax N s →
        bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N s := by
    intro s h
    rcases h with h | h | h | h
    · exact bootstrapStop_of_absorbed h
    · exact bootstrapStop_of_sparse h
    · exact bootstrapStop_of_nearBoundary h
    · exact bootstrapStop_of_not_good (fun hg => h (GoodGraph_mono hg hγle hγtle))
  have hbad : ∀ s : State N,
      bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N s →
      ¬ bootstrapStop q ε η γmax γtmax N s → s ∈ Bad := by
    intro s h1 h2
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h1 with h | h | h | h
    · exact absurd (bootstrapStop_of_absorbed h) h2
    · exact absurd (bootstrapStop_of_sparse h) h2
    · exact absurd (bootstrapStop_of_nearBoundary h) h2
    · exact h
  exact le_trans
    (OffendedVoterModel.Foundations.Probability.massOf_iterate_stopped_le_of_stop_subset
      (P := stepPMF q hq0 hq1)
      (stop₁ := bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)
      (stop₂ := bootstrapStop q ε η γmax γtmax N) Bad hsub hbad (L N) s0)
    (hSched_N k s0 hgood hnotstopMax)

end OffendedVoterModel.Proof
