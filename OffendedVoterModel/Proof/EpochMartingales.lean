module

public import OffendedVoterModel.Proof.EpochDeterministic
public import OffendedVoterModel.Proof.External.Matrix
public import OffendedVoterModel.Foundations.Probability.PathPMF

open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Epoch concentration events

The five path-level concentration bounds of the epoch (deletion matrix, deleted degrees,
the `phi phi^T` martingale, the `mu phi` martingale, and the row-sum martingales), and
their union bound. The individual bounds are supplied by
`External.DiscreteMatrixFreedmanStatement`; this file only combines them.
-/

/-- The five path-level concentration events. -/
@[expose] def EpochMartingaleGood {N L : ℕ}
    (bA bD bP bM bR : (Fin (L + 1) → State N) → Prop)
    (ω : Fin (L + 1) → State N) : Prop :=
  bA ω ∧ bD ω ∧ bP ω ∧ bM ω ∧ bR ω

/-- **Union bound for the five epoch concentration events.** -/
theorem massOf_not_epochMartingaleGood_le {N L : ℕ} [DecidableEq (State N)]
    (μ : PMF (Fin (L + 1) → State N))
    (bA bD bP bM bR : (Fin (L + 1) → State N) → Prop)
    [DecidablePred bA] [DecidablePred bD] [DecidablePred bP]
    [DecidablePred bM] [DecidablePred bR] :
    OffendedVoterModel.Foundations.Probability.massOf μ
      (Finset.univ.filter (fun ω => ¬ EpochMartingaleGood bA bD bP bM bR ω)) ≤
      OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bA ω)) +
      OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bD ω)) +
      OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bP ω)) +
      OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bM ω)) +
      OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bR ω)) := by
  classical
  have hsub : Finset.univ.filter (fun ω => ¬ EpochMartingaleGood bA bD bP bM bR ω) ⊆
      (((Finset.univ.filter (fun ω => ¬ bA ω) ∪
          Finset.univ.filter (fun ω => ¬ bD ω)) ∪
        Finset.univ.filter (fun ω => ¬ bP ω)) ∪
        Finset.univ.filter (fun ω => ¬ bM ω)) ∪
        Finset.univ.filter (fun ω => ¬ bR ω) := by
    intro ω hω
    simp only [EpochMartingaleGood, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and_or, Finset.mem_union] at hω ⊢
    tauto
  calc OffendedVoterModel.Foundations.Probability.massOf μ
        (Finset.univ.filter (fun ω => ¬ EpochMartingaleGood bA bD bP bM bR ω))
      ≤ OffendedVoterModel.Foundations.Probability.massOf μ
          ((((Finset.univ.filter (fun ω => ¬ bA ω) ∪
              Finset.univ.filter (fun ω => ¬ bD ω)) ∪
            Finset.univ.filter (fun ω => ¬ bP ω)) ∪
            Finset.univ.filter (fun ω => ¬ bM ω)) ∪
            Finset.univ.filter (fun ω => ¬ bR ω)) :=
        OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub
    _ ≤ ((((OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bA ω)) +
            OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bD ω))) +
          OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bP ω))) +
          OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bM ω))) +
          OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bR ω))) := by
        have h1 := OffendedVoterModel.Foundations.Probability.massOf_union_le μ
          (Finset.univ.filter (fun ω => ¬ bA ω))
          (Finset.univ.filter (fun ω => ¬ bD ω))
        have h2 := OffendedVoterModel.Foundations.Probability.massOf_union_le μ
          (Finset.univ.filter (fun ω => ¬ bA ω) ∪ Finset.univ.filter (fun ω => ¬ bD ω))
          (Finset.univ.filter (fun ω => ¬ bP ω))
        have h3 := OffendedVoterModel.Foundations.Probability.massOf_union_le μ
          ((Finset.univ.filter (fun ω => ¬ bA ω) ∪ Finset.univ.filter (fun ω => ¬ bD ω)) ∪
            Finset.univ.filter (fun ω => ¬ bP ω))
          (Finset.univ.filter (fun ω => ¬ bM ω))
        have h4 := OffendedVoterModel.Foundations.Probability.massOf_union_le μ
          (((Finset.univ.filter (fun ω => ¬ bA ω) ∪ Finset.univ.filter (fun ω => ¬ bD ω)) ∪
            Finset.univ.filter (fun ω => ¬ bP ω)) ∪
            Finset.univ.filter (fun ω => ¬ bM ω))
          (Finset.univ.filter (fun ω => ¬ bR ω))
        linarith
    _ = OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bA ω)) +
        OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bD ω)) +
        OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bP ω)) +
        OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bM ω)) +
        OffendedVoterModel.Foundations.Probability.massOf μ (Finset.univ.filter (fun ω => ¬ bR ω)) := by ring

/-- **Epoch concentration mass bound.** The stopped chain's mass on paths whose endpoint
perturbation, measured from the epoch's start `s0`, is not `EpochConcGood` is at most
`errConc N`. The tolerances `δA N k` and `δd N k` may depend on the epoch index, since the
per-epoch error scales with the current good-graph constant. This is the concentration
input consumed by `EpochStep`; it is supplied by the five Freedman applications. -/
@[expose] def EpochConcGoodMassBound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε η γmax γtmax : ℝ) (γs γts : ℕ → ℕ → ℝ) (δA δd : ℕ → ℕ → ℝ) (L : ℕ → ℕ)
    (errConc : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (N : ℕ) (s0 : State N),
    GoodGraph N (γs N k) (γts N k) s0 →
    ¬ bootstrapStop q ε η γmax γtmax N s0 →
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))) ≤ errConc N

/-- **From five Freedman applications to the epoch concentration mass bound.** If the
endpoint perturbation fails only when one of the five concentration events fails, and
each failure has mass at most `errA, ..., errR`, then the concentration mass bound holds
with the sum of the five errors. -/
theorem epochConcGoodMassBound_of_five {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γmax γtmax : ℝ} {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ} {errConc : ℕ → ℝ}
    (bA bD bP bM bR : ∀ N, (Fin (L N + 1) → State N) → Prop)
    (hTele : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))) →
        ¬ EpochMartingaleGood (bA N) (bD N) (bP N) (bM N) (bR N) ω)
    (hMass : ∀ (k N : ℕ) (s0 : State N),
      GoodGraph N (γs N k) (γts N k) s0 →
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ EpochMartingaleGood (bA N) (bD N) (bP N) (bM N) (bR N) ω)) ≤ errConc N) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L errConc := by
  intro k N s0 hgood hstop
  have hsub : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N)))) ⊆
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochMartingaleGood (bA N) (bD N) (bP N) (bM N) (bR N) ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hTele k N s0 ω hω
  exact le_trans (OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub) (hMass k N s0 hgood hstop)

end OffendedVoterModel.Proof
