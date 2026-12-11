module

public import OffendedVoterModel.Proof.EpochGronwallBridge
public import OffendedVoterModel.Proof.EpochStep

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# One-epoch bootstrap from the drift concentration bound

Feeds the drift concentration mass bound (`EpochConcGoodMassBound`) and the operator
Gronwall bridge (`epochGronwallStep_gen`) into the one-epoch bootstrap
(`OneEpochBootstrapProp`).
-/

set_option maxHeartbeats 1000000 in
/-- **One-epoch bootstrap, conditional on the concentration mass bound (good-start variant).**
Same as `oneEpochBootstrapProp_of_epochConcGood`, except that `hGronwall` additionally
receives `GoodGraph N (γs N k) (γts N k) s0`. -/
theorem oneEpochBootstrapProp_of_epochConcGood_good {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γmax γtmax : ℝ} {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ} {err : ℕ → ℝ}
    (hConc : EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L err)
    (hGronwall : ∀ (k : ℕ) (N : ℕ) (s0 s' : State N),
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (γs N k) (γts N k) s0 →
      EpochConcGood (δA N k) (δd N k) s0 s' →
      EpochReachable (L N) s0 s' →
        γs N k * edgeDensity N s0 * N + δA N k ≤ γs N (k + 1) * edgeDensity N s' * N ∧
        γts N k * edgeDensity N s0 * N + δd N k ≤
          γts N (k + 1) * edgeDensity N s' * N) :
    OneEpochBootstrapProp q hq0 hq1 ε η γmax γtmax γs γts L err := by
  intro k N s0 hgood hnotstop
  let K : State N → PMF (State N) :=
    stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)
  have hmap : (OffendedVoterModel.Foundations.Probability.pathPMF K (L N) s0).map
      (fun ω => ω (Fin.last (L N))) =
      OffendedVoterModel.Foundations.Probability.iterateKernel K (L N) s0 :=
    OffendedVoterModel.Foundations.Probability.pathPMF_map_last K (L N) s0
  rw [← hmap, OffendedVoterModel.Proof.massOf_map_eq]
  set bad : Finset (State N) :=
    Finset.univ.filter (fun t : State N =>
      ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t) with hbad
  set μ : PMF (Fin (L N + 1) → State N) :=
    OffendedVoterModel.Foundations.Probability.pathPMF K (L N) s0 with hμ
  set A : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
      ω (Fin.last (L N)) ∈ bad) with hA
  set B : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N)))) with hB
  set C : Finset (Fin (L N + 1) → State N) :=
    Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
      ¬ EpochReachable (L N) s0 (ω (Fin.last (L N)))) with hC
  have hzero : OffendedVoterModel.Foundations.Probability.massOf μ C = 0 := by
    rw [hC, hμ]
    exact massOf_pathPMF_not_reachable_eq_zero q hq0 hq1 (L N) s0
  have hsub : A ⊆ B ∪ C := by
    intro ω hω
    simp only [hA, hB, hC, hbad, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hω ⊢
    by_cases hreach : EpochReachable (L N) s0 (ω (Fin.last (L N)))
    · left
      intro hconc
      obtain ⟨h1, h2⟩ := hGronwall k N s0 (ω (Fin.last (L N))) hnotstop hgood hconc hreach
      exact hω (endpoint_goodGraph_of_epochConcGood hgood hconc h1 h2)
    · right
      exact hreach
  calc OffendedVoterModel.Foundations.Probability.massOf μ A
      ≤ OffendedVoterModel.Foundations.Probability.massOf μ (B ∪ C) :=
        OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub
    _ ≤ OffendedVoterModel.Foundations.Probability.massOf μ B + OffendedVoterModel.Foundations.Probability.massOf μ C :=
        OffendedVoterModel.Foundations.Probability.massOf_union_le _ _ _
    _ = OffendedVoterModel.Foundations.Probability.massOf μ B := by
        rw [hzero]
        ring
    _ ≤ err N := by
        rw [hB, hμ]
        exact hConc k N s0 hgood hnotstop

/-- **One-epoch bootstrap from the drift concentration bound.** -/
theorem oneEpochBootstrapProp_of_drift
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γmax γtmax : ℝ} {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ} {tA tD : ℕ → ℝ} {ΔA Δd : ℕ → ℝ}
    {errA errD errDrift : ℕ → ℝ}
    {εg : ℝ} (hεg : 0 < εg) (_hεg_le : εg ≤ ε)
    (hConc : EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errDrift N))
    (hγs : ∀ N k : ℕ,
      γs N (k + 1) = γs N k * (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2)
    (hγts : ∀ N k : ℕ,
      γts N (k + 1) = γts N k * (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2)
    (hδA_le : ∀ N k : ℕ, δA N k ≤ tA N + ΔA N)
    (hδd_le : ∀ N k : ℕ, δd N k ≤ tD N + Δd N)
    (hδA : ∀ (N k : ℕ) (s0 : State N),
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (γs N k) (γts N k) s0 →
      tA N + ΔA N + edgeDensity N s0 * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
        γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))))
    (hδd : ∀ (N k : ℕ) (s0 : State N),
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (γs N k) (γts N k) s0 →
      tD N + Δd N ≤
        γts N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))))
    (hεs0 : ∀ (N k : ℕ) (s0 : State N),
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (γs N k) (γts N k) s0 → εg ≤ edgeDensity N s0)
    (hεp : ∀ (N : ℕ) (s0 s' : State N),
      EpochReachable (L N) s0 s' → ε ≤ edgeDensity N s0 → εg ≤ edgeDensity N s') :
    OneEpochBootstrapProp q hq0 hq1 ε η γmax γtmax γs γts L
      (fun N => errA N + errD N + errDrift N) := by
  refine oneEpochBootstrapProp_of_epochConcGood_good hConc ?_
  intro k N s0 s' hnotstop hgood hconc hreach
  have hεp0 : εg ≤ edgeDensity N s0 := hεs0 N k s0 hnotstop hgood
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
    have hns : ¬ Sparse N ε s0 := fun h => hnotstop (bootstrapStop_of_sparse h)
    have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s0.edges.card : ℝ) := le_of_not_gt hns
    have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hN
    rw [edgeDensity, le_div_iff₀ hCpos]
    linarith
  have hεp' : εg ≤ edgeDensity N s' := hεp N s0 s' hreach hε_le
  have hδA' : δA N k + edgeDensity N s0 * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
      γs N k * edgeDensity N s0 * (N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
    linarith [hδA_le N k, hδA N k s0 hnotstop hgood]
  have hδd' : δd N k ≤
      γts N k * edgeDensity N s0 * (N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) :=
    le_trans (hδd_le N k) (hδd N k s0 hnotstop hgood)
  rw [hγs N k, hγts N k]
  exact epochGronwallStep_gen hN hεg hγ0 hγt0 hgood hreach hεp' hconc hδA' hδd'

end OffendedVoterModel.Proof
