module

public import OffendedVoterModel.Foundations.FinGraph.Cut
public import OffendedVoterModel.Proof.State

public section

namespace OffendedVoterModel.Proof

/-!
# Structure of the absorbing events `A_N`, `B_N`, `C_N` (EHS26)

Paper-specific results for Eichhorn–Hermann–Seiler, "The offended voter model"
(arXiv:2502.18619), Definition 2.1, stated for the `State`s from `OffendedVoterModel.Proof.State`.
Here $A_N$ is segregation, $B_N$ disconnected consensus, and $C_N$ connected consensus.

* `not_connected_of_absorbed_of_zMin_pos`: an absorbed state with $Z^{\min} > 0$ is
  disconnected. This is the **paper-specific instantiation** of the generic lemma
  `OffendedVoterModel.Foundations.FinGraph.exists_adj_crossing_of_connected`, with $p$ = "has opinion 1" so that
  the crossing edge is discordant, contradicting absorption.
* `absorbed_partition`: every absorbed state lies in $A_N$, $B_N$ or $C_N$.
* `events_pairwise_disjoint`: the three events are pairwise disjoint.

Together these say that, for absorbed states, $A_N$, $B_N$, $C_N$ partition the outcomes.
Probabilities of these events (the paper's main theorems and conjectures) are not formalized.
-/

/-- **Paper-specific.** An absorbed state with $Z^{\min} > 0$ cannot be connected: otherwise
the walk between an opinion-1 and an opinion-0 vertex crosses a discordant edge, contradicting
absorption. This is the EHS partition argument instantiated from the generic Lib cut lemma
`exists_adj_crossing_of_connected`. -/
theorem not_connected_of_absorbed_of_zMin_pos {N : ℕ} {s : State N}
    (habs : s.IsAbsorbed) (hpos : 0 < s.zMin) :
    ¬ s.toSimpleGraph.Connected := by
  intro hconn
  have h1 : 0 < s.ones.card := lt_of_lt_of_le hpos (Nat.min_le_left _ _)
  have h2 : 0 < N - s.ones.card := lt_of_lt_of_le hpos (Nat.min_le_right _ _)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
  have hltN : s.ones.card < N := by omega
  have hlt : s.ones.card < (Finset.univ : Finset (Fin N)).card := by
    simpa using hltN
  obtain ⟨v, _hvuniv, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨x, y, hxy, hx, hy⟩ :=
    OffendedVoterModel.Foundations.FinGraph.exists_adj_crossing_of_connected
      s.toSimpleGraph (fun w => w ∈ s.ones) hconn hu hv
  have hedges : s(x, y) ∈ s.edges := (SimpleGraph.mem_edgeSet s.toSimpleGraph).mpr hxy
  have hdisc : s(x, y) ∈ s.discordantEdges := by
    rw [State.discordantEdges, Finset.mem_filter]
    exact ⟨hedges, by simp [State.isDiscordant_mk, hx, hy]⟩
  rw [State.IsAbsorbed] at habs
  simp [habs] at hdisc

/-- Exhaustiveness: every absorbed state lies in $A_N$ (segregation), $B_N$ (disconnected
consensus), or $C_N$ (connected consensus). -/
theorem absorbed_partition {N : ℕ} {s : State N} (habs : s.IsAbsorbed) :
    EventA s ∨ EventB s ∨ EventC s := by
  by_cases hz : s.zMin = 0
  · by_cases hc : s.toSimpleGraph.Connected
    · exact Or.inr (Or.inr ⟨hc, hz⟩)
    · exact Or.inr (Or.inl ⟨hc, hz⟩)
  · have hpos : 0 < s.zMin := Nat.pos_of_ne_zero hz
    exact Or.inl ⟨not_connected_of_absorbed_of_zMin_pos habs hpos, hpos⟩

/-- Pairwise disjointness of $A_N$, $B_N$, $C_N$. Holds for every state, absorbed or not: the
events differ in the connectivity of $G_\infty$ and in whether $Z^{\min}_\infty = 0$. -/
theorem events_pairwise_disjoint {N : ℕ} (s : State N) :
    ¬ (EventA s ∧ EventB s) ∧ ¬ (EventA s ∧ EventC s) ∧ ¬ (EventB s ∧ EventC s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨_, hpos⟩, ⟨_, hzero⟩⟩
    omega
  · rintro ⟨⟨hnc, _⟩, ⟨hc, _⟩⟩
    exact hnc hc
  · rintro ⟨⟨hnc, _⟩, ⟨hc, _⟩⟩
    exact hnc hc

end OffendedVoterModel.Proof
