module

public import OffendedVoterModel.Proof.EpochDeterministic
public import OffendedVoterModel.Proof.EpochMartingales
public import OffendedVoterModel.Proof.EpochJumpBounds
public import OffendedVoterModel.Foundations.Probability.PathPMF

open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# One-epoch bootstrap from the concentration event

The final assembly of the deterministic endpoint closure, the path-space concentration
mass bound, and the endpoint marginal. It discharges `OneEpochBootstrapProp` modulo the
five Freedman applications (packaged as `EpochConcGoodMassBound`) and the Gronwall
schedule inequalities.
-/

set_option maxHeartbeats 1000000 in
/-- **One-epoch bootstrap, conditional on the concentration mass bound.** On the good
event, the endpoint is in `G_{k+1}`; off it, the mass is controlled by the concentration
bound. -/
theorem oneEpochBootstrapProp_of_epochConcGood {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γmax γtmax : ℝ} {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ} {err : ℕ → ℝ}
    (hConc : EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L err)
    (hGronwall : ∀ (k : ℕ) (N : ℕ) (s0 s' : State N),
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
      obtain ⟨h1, h2⟩ := hGronwall k N s0 (ω (Fin.last (L N))) hconc hreach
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

end OffendedVoterModel.Proof
