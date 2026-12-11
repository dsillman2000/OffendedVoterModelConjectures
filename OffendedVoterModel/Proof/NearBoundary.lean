module

public import Mathlib.Basic.Real.Basic
public import OffendedVoterModel.Foundations.FinGraph.Cut
public import OffendedVoterModel.Proof.State
public import OffendedVoterModel.Proof.Events

open scoped BigOperators

public section

namespace OffendedVoterModel.Proof

/-!
# Near-boundary exit: the deterministic graph core (EHS26)

This module isolates the deterministic graph-theoretic part of the Part C
near-boundary exit lemma from the codegree audit. The probabilistic input (that the
cut margin below holds with probability `1 - o(1)` up to the boundary time) is not
asserted here; the theorem below consumes it as an explicit hypothesis.

If `s` is a state in which every nonempty proper cut has more than `T` surviving
edges, and `t` is obtained from `s` by deleting at most `T` edges, then `t` is
connected. This is the precise sense in which a cut margin larger than the remaining
deletion budget prevents disconnection during the exit window.
-/

namespace State

/-- The cut edges of the surviving graph across `S`. -/
@[expose] noncomputable def cutEdges {N : ℕ} (s : State N) (S : Finset (Fin N)) :
    Finset (Sym2 (Fin N)) :=
  OffendedVoterModel.Foundations.FinGraph.cutEdges s.toSimpleGraph S

/-- Edges present in `s` but absent from `t`. For a later state of the chain this is the
set of edges deleted between the two times. -/
@[expose] def deletedEdges {N : ℕ} (s t : State N) : Finset (Sym2 (Fin N)) :=
  s.edges \ t.edges

/-- The Mathlib edge set of `s.toSimpleGraph` is exactly the state's `edges` field. -/
theorem toSimpleGraph_edgeFinset {N : ℕ} (s : State N) :
    s.toSimpleGraph.edgeFinset = s.edges := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    rfl

/-- Deleting edges cannot create new cut edges. -/
theorem cutEdges_mono_of_edges_subset {N : ℕ} {s t : State N}
    (h : t.edges ⊆ s.edges) (S : Finset (Fin N)) :
    t.cutEdges S ⊆ s.cutEdges S := by
  apply OffendedVoterModel.Foundations.FinGraph.cutEdges_mono
  intro u v huv
  exact h huv

/-- **Deterministic near-boundary bridge.** If every nonempty proper cut of `s` has
more than `T` surviving edges, and at most `T` edges are deleted to reach `t`, then
`t` is connected. -/
theorem connected_of_cut_card_gt_deleted {N : ℕ} (hN : 0 < N) {s t : State N} {T : ℕ}
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → S ≠ Finset.univ →
      T < (s.cutEdges S).card)
    (hdel : (s.edges \ t.edges).card ≤ T) :
    t.toSimpleGraph.Connected := by
  classical
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  classical
  apply OffendedVoterModel.Foundations.FinGraph.connected_of_forall_cutEdges_nonempty
  intro S hSne hSproper
  by_contra hempty
  have hsubcut : s.cutEdges S ⊆ s.edges \ t.edges := by
    intro e he
    have hnot : e ∉ t.cutEdges S := fun hmem => hempty ⟨e, hmem⟩
    have hmem := OffendedVoterModel.Foundations.FinGraph.cutEdges_sdiff_subset_deleted (G := s.toSimpleGraph)
      (G' := t.toSimpleGraph) S (Finset.mem_sdiff.mpr ⟨he, hnot⟩)
    rwa [toSimpleGraph_edgeFinset, toSimpleGraph_edgeFinset] at hmem
  have hcard : (s.cutEdges S).card ≤ (s.edges \ t.edges).card :=
    Finset.card_le_card hsubcut
  have hgt : T < (s.cutEdges S).card := hcut S hSne hSproper
  omega

/-- **Near-boundary regularity.** A state is regular for an exit window of `T`
deletions if the minority count is at most `ηN`, the surviving graph still has at
least `ε C(N,2)` edges, and every nonempty proper cut has more than `T` edges. -/
@[expose] def NearBoundaryRegular {N : ℕ} (ε η : ℝ) (T : ℕ) (s : State N) : Prop :=
  (s.zMin : ℝ) ≤ η * (N : ℝ) ∧
    ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) ∧
      ∀ S : Finset (Fin N), S.Nonempty → S ≠ Finset.univ →
        T < (s.cutEdges S).card

/-- **Part C near-boundary exit, deterministic form.** From a near-boundary regular
state, any later state obtained by at most `T` edge deletions is connected. -/
theorem nearBoundary_connected_of_deletions {N : ℕ} (hN : 0 < N) {s t : State N}
    {ε η : ℝ} {T : ℕ} (hreg : NearBoundaryRegular ε η T s)
    (hdel : (s.edges \ t.edges).card ≤ T) :
    t.toSimpleGraph.Connected :=
  connected_of_cut_card_gt_deleted hN hreg.2.2 hdel

/-- **Part C near-boundary exit, terminal form.** If `t` is absorbed and is reached
from a near-boundary regular state by at most `T` edge deletions, then `t` is connected
consensus (`C_N`): it is neither segregation `A_N` nor disconnected consensus `B_N`. -/
theorem eventC_of_nearBoundary_absorbed {N : ℕ} (hN : 0 < N) {s t : State N}
    {ε η : ℝ} {T : ℕ} (hreg : NearBoundaryRegular ε η T s)
    (hdel : (s.edges \ t.edges).card ≤ T) (habs : t.IsAbsorbed) :
    EventC t := by
  have hconn : t.toSimpleGraph.Connected :=
    nearBoundary_connected_of_deletions hN hreg hdel
  rcases absorbed_partition habs with hA | hB | hC
  · exact False.elim (hA.1 hconn)
  · exact False.elim (hB.1 hconn)
  · exact hC

end State

end OffendedVoterModel.Proof
