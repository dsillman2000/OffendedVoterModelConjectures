module

public import OffendedVoterModel.Proof.EpochBootstrap
public import OffendedVoterModel.Proof.EpochCut
public import OffendedVoterModel.Proof.SpinDrift

open scoped BigOperators Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# Deterministic epoch closure

The deterministic transfer step: if a good graph is perturbed by a small net adjacency
and degree error (relative to the density change), then the endpoint is good with
slightly larger constants. This is the unconditional core of the Part B epoch step; the
concentration layer supplies the perturbation bounds.
-/

/-- The net one-epoch perturbation of the good-graph invariants. -/
@[expose] def EpochConcGood {N : ℕ} (δA δd : ℝ) (s s' : State N) : Prop :=
  ‖adjMatrix s' - adjMatrix s -
      (edgeDensity N s' - edgeDensity N s) •
        (Matrix.of fun _ _ => (1 : ℝ))‖ ≤ δA ∧
    ∀ v : Fin N,
      |((s'.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ))
        - (edgeDensity N s' - edgeDensity N s) * ((N : ℝ) - 1)| ≤ δd

/-- **Deterministic good-graph transfer.** A good graph perturbed by a net adjacency
error at most `δA` and a net degree error at most `δd` is good with the larger constants
whenever the Gronwall inequalities hold. -/
theorem goodGraph_of_perturbation {N : ℕ} {γ γt γ' γt' δA δd : ℝ} {s s' : State N}
    (h : GoodGraph N γ γt s)
    (hA : ‖adjMatrix s' - adjMatrix s -
        (edgeDensity N s' - edgeDensity N s) •
          (Matrix.of fun _ _ => (1 : ℝ))‖ ≤ δA)
    (hdeg : ∀ v : Fin N,
      |((s'.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ))
        - (edgeDensity N s' - edgeDensity N s) * ((N : ℝ) - 1)| ≤ δd)
    (hγ : γ * edgeDensity N s * N + δA ≤ γ' * edgeDensity N s' * N)
    (hγt : γt * edgeDensity N s * N + δd ≤ γt' * edgeDensity N s' * N) :
    GoodGraph N γ' γt' s' := by
  have h' : (∀ v : Fin N,
      |(s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)| ≤
        γt * edgeDensity N s * N) ∧
      ‖adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))‖ ≤
        γ * edgeDensity N s * N := h
  constructor
  · intro v
    have h1 := h'.1 v
    have h2 := hdeg v
    have h3 : |(s'.toSimpleGraph.degree v : ℝ) -
        edgeDensity N s' * ((N : ℝ) - 1)| ≤
        δd + γt * edgeDensity N s * N := by
      have hsplit : (s'.toSimpleGraph.degree v : ℝ) -
          edgeDensity N s' * ((N : ℝ) - 1) =
          (((s'.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ))
            - (edgeDensity N s' - edgeDensity N s) * ((N : ℝ) - 1))
          + ((s.toSimpleGraph.degree v : ℝ) -
            edgeDensity N s * ((N : ℝ) - 1)) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add h2 h1)
    linarith
  · have h1 := h'.2
    have h2 := hA
    have hsplit : adjMatrix s' - edgeDensity N s' •
        (Matrix.of fun _ _ => (1 : ℝ)) =
        (adjMatrix s' - adjMatrix s -
          (edgeDensity N s' - edgeDensity N s) •
            (Matrix.of fun _ _ => (1 : ℝ)))
        + (adjMatrix s - edgeDensity N s •
            (Matrix.of fun _ _ => (1 : ℝ))) := by
      ext i j
      simp [Matrix.sub_apply, Matrix.add_apply]
      ring
    rw [hsplit]
    calc ‖(adjMatrix s' - adjMatrix s -
          (edgeDensity N s' - edgeDensity N s) •
            (Matrix.of fun _ _ => (1 : ℝ)))
        + (adjMatrix s - edgeDensity N s •
            (Matrix.of fun _ _ => (1 : ℝ)))‖
        ≤ ‖adjMatrix s' - adjMatrix s -
            (edgeDensity N s' - edgeDensity N s) •
              (Matrix.of fun _ _ => (1 : ℝ))‖
          + ‖adjMatrix s - edgeDensity N s •
              (Matrix.of fun _ _ => (1 : ℝ))‖ := norm_add_le _ _
      _ ≤ δA + γ * edgeDensity N s * N := add_le_add h2 h1
      _ ≤ γ' * edgeDensity N s' * N := by linarith [hγ]

/-- **Endpoint good-graph closure.** If the epoch starts in `G_k` and the net
perturbation satisfies the concentration bound, then the endpoint lies in `G_{k+1}`. -/
theorem endpoint_goodGraph_of_epochConcGood {N : ℕ} {γk γtk γnext γtnext δA δd : ℝ}
    {s s' : State N}
    (hstart : GoodGraph N γk γtk s)
    (hconc : EpochConcGood δA δd s s')
    (hγ : γk * edgeDensity N s * N + δA ≤ γnext * edgeDensity N s' * N)
    (hγt : γtk * edgeDensity N s * N + δd ≤ γtnext * edgeDensity N s' * N) :
    GoodGraph N γnext γtnext s' :=
  goodGraph_of_perturbation hstart hconc.1 hconc.2 hγ hγt

end OffendedVoterModel.Proof
