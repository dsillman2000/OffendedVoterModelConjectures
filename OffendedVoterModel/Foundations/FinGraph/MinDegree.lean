module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

public section

namespace OffendedVoterModel.Foundations.FinGraph

/-!
# Minimum degree forces connectivity (reusable library layer)

A finite graph in which every vertex has more than half of all vertices as neighbours is
connected: two distinct vertices have intersecting neighbourhoods.
-/

/-- If `2 * degree v > |V|` for every vertex `v`, the graph is connected. -/
theorem connected_of_card_lt_two_mul_degree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ v, Fintype.card V < 2 * G.degree v) :
    G.Connected := by
  refine ⟨fun u w => ?_⟩
  by_cases huw : u = w
  · subst huw
    exact SimpleGraph.Reachable.refl u
  · have hu := h u
    have hw := h w
    have hne : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty := by
      apply Finset.inter_nonempty_of_card_lt_card_add_card
        (s := (Finset.univ : Finset V)) (Finset.subset_univ _) (Finset.subset_univ _)
      rw [Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx
    exact hx.1.reachable.trans hx.2.symm.reachable

end OffendedVoterModel.Foundations.FinGraph
