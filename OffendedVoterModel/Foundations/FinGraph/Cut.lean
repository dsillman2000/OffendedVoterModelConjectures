module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

public section

namespace OffendedVoterModel.Foundations.FinGraph

/-!
# Walk-crossing lemmas (generic library layer)

Reusable facts about `SimpleGraph` that mention nothing about the offended voter model: if a
walk starts at a vertex satisfying a predicate $p$ and ends at one that does not, some edge on
the walk crosses from $p$ to $\neg p$.

In the EJP paper (Eichhorn–Hermann–Seiler, "The offended voter model", arXiv:2502.18619) this is
the combinatorial fact behind "an absorbed state with both opinions present is disconnected":
take $p$ to be "has opinion 1" and the crossing edge is discordant. That paper-specific
instantiation lives in `OffendedVoterModel.Proof.Events`
(`not_connected_of_absorbed_of_zMin_pos`); the lemmas here are the generic **Lib** versions.
-/

/-- The set of edges of `G` with exactly one endpoint in `S`. -/
@[expose] def cutSet {V : Type*} [DecidableEq V] (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun x y => decide (x ∈ S) != decide (y ∈ S), by
    intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]⟩

theorem cutSet_mk {V : Type*} [DecidableEq V] (S : Finset V) (x y : V) :
    cutSet S s(x, y) = (decide (x ∈ S) != decide (y ∈ S)) := by
  rw [cutSet, Sym2.lift_mk]

/-- The cut edges of `G` across `S`: edges in `G.edgeFinset` with exactly one endpoint in `S`. -/
@[expose] noncomputable def cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => cutSet S e)

theorem mem_cutEdges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ cutEdges G S ↔ e ∈ G.edgeFinset ∧ cutSet S e = true := by
  simp [cutEdges]

theorem cutEdges_subset_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) :
    cutEdges G S ⊆ G.edgeFinset := by
  intro e he
  exact (mem_cutEdges.mp he).1

/-- Deleting edges cannot create new cut edges. -/
theorem cutEdges_mono {V : Type*} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (h : G' ≤ G) (S : Finset V) :
    cutEdges G' S ⊆ cutEdges G S := by
  intro e he
  rw [mem_cutEdges] at he ⊢
  exact ⟨SimpleGraph.edgeFinset_mono h he.1, he.2⟩

/-- The cut edges lost after deleting edges are among the deleted edges. -/
theorem cutEdges_sdiff_subset_deleted {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] (S : Finset V) :
    cutEdges G S \ cutEdges G' S ⊆ G.edgeFinset \ G'.edgeFinset := by
  intro e he
  rw [Finset.mem_sdiff] at he ⊢
  refine ⟨(mem_cutEdges.mp he.1).1, ?_⟩
  intro he'
  exact he.2 (mem_cutEdges.mpr ⟨he', (mem_cutEdges.mp he.1).2⟩)

/-- The cut across `S` and the cut across its complement are the same edge set. -/
theorem cutEdges_compl {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) :
    cutEdges G Sᶜ = cutEdges G S := by
  classical
  ext e
  rw [mem_cutEdges, mem_cutEdges]
  induction e using Sym2.ind with
  | _ x y =>
    rw [cutSet_mk, cutSet_mk]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

/-- The cut edges of `G` across `S`, counted by the neighbours of vertices of `S`
outside `S`. This is the bridge from the edge-set definition to matrix and degree sums. -/
theorem card_cutEdges_eq_sum_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (cutEdges G S).card = ∑ v ∈ S, (G.neighborFinset v \ S).card := by
  classical
  let pairs : Finset ((v : V) × V) := S.sigma (fun v => G.neighborFinset v \ S)
  let f : ((v : V) × V) → Sym2 V := fun p => s(p.1, p.2)
  have hf_sub : pairs.image f ⊆ cutEdges G S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨v, w⟩, hvw, rfl⟩
    have hv : v ∈ S := (Finset.mem_sigma.mp hvw).1
    have hwmem : w ∈ G.neighborFinset v \ S := (Finset.mem_sigma.mp hvw).2
    have hw : w ∉ S := (Finset.mem_sdiff.mp hwmem).2
    have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hwmem).1
    rw [mem_cutEdges]
    refine ⟨?_, ?_⟩
    · show s(v, w) ∈ G.edgeFinset
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hadj
    · rw [cutSet_mk]
      simp [hv, hw]
  have hf_inj : Set.InjOn f pairs := by
    intro p hp q hq hpq
    have hp1 : p.1 ∈ S := (Finset.mem_sigma.mp hp).1
    have hp2 : p.2 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).2
    have hq1 : q.1 ∈ S := (Finset.mem_sigma.mp hq).1
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exact False.elim (hp2 (h2 ▸ hq1))
  have hf_surj : cutEdges G S ⊆ pairs.image f := by
    intro e he
    rw [mem_cutEdges] at he
    obtain ⟨heEdge, hcross⟩ := he
    induction e using Sym2.ind with
    | _ v w =>
      have hadj : G.Adj v w := by
        simpa [SimpleGraph.mem_edgeFinset] using heEdge
      have hne : (v ∈ S) ≠ (w ∈ S) := by
        have h := hcross
        rw [cutSet_mk] at h
        simpa using h
      by_cases hv : v ∈ S
      · have hw : w ∉ S := by
          intro hw
          exact hne (by simp [hv, hw])
        refine Finset.mem_image.mpr ⟨⟨v, w⟩, ?_, rfl⟩
        exact Finset.mem_sigma.mpr ⟨hv, Finset.mem_sdiff.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hw⟩⟩
      · have hw : w ∈ S := by
          by_contra hw
          exact hne (by simp [hv, hw])
        refine Finset.mem_image.mpr ⟨⟨w, v⟩, ?_, ?_⟩
        · exact Finset.mem_sigma.mpr ⟨hw, Finset.mem_sdiff.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm, hv⟩⟩
        · show s(w, v) = s(v, w)
          exact Sym2.eq_swap
  have hset : pairs.image f = cutEdges G S := Finset.Subset.antisymm hf_sub hf_surj
  rw [← hset, Finset.card_image_of_injOn hf_inj, Finset.card_sigma]

/-- If every nonempty proper cut has at least one edge, the graph is connected. -/
theorem connected_of_forall_cutEdges_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (cutEdges G S).Nonempty) :
    G.Connected := by
  classical
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨u⟩ := ‹Nonempty V›
  refine ⟨u, fun v => ?_⟩
  by_contra huv
  let S : Finset V := Finset.univ.filter (fun x => G.Reachable u x)
  have hSne : S.Nonempty := ⟨u, by simp [S]⟩
  have hvS : v ∉ S := by
    intro hv
    exact huv (by simpa [S] using hv)
  have hSproper : S ≠ Finset.univ := by
    intro hEq
    exact hvS (by rw [hEq]; simp)
  obtain ⟨e, he⟩ := h S hSne hSproper
  rw [mem_cutEdges] at he
  obtain ⟨heEdge, hcross⟩ := he
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x y := by
      simpa [SimpleGraph.mem_edgeFinset] using heEdge
    have hxS : x ∈ S ↔ G.Reachable u x := by simp [S]
    have hyS : y ∈ S ↔ G.Reachable u y := by simp [S]
    by_cases hx : x ∈ S
    · have hy : y ∉ S := by
        intro hy
        simp [cutSet_mk, hx, hy] at hcross
      have hreach : G.Reachable u y := (hxS.mp hx).trans hadj.reachable
      exact hy (hyS.mpr hreach)
    · have hy : y ∈ S := by
        by_contra hy
        simp [cutSet_mk, hx, hy] at hcross
      have hreach : G.Reachable u x := (hyS.mp hy).trans hadj.symm.reachable
      exact hx (hxS.mpr hreach)

/-- **Generic (Lib).** Any walk from a vertex satisfying $p$ to one failing $p$ crosses an edge
$x \sim y$ with $p(x)$ and $\neg p(y)$. This is mathlib's `Walk.exists_boundary_dart` with
the boundary set $\{x \mid p x\}$; the paper's discordant edge is $p = (\cdot \in Z)$. -/
theorem exists_adj_crossing_walk {V : Type*} (G : SimpleGraph V) (p : V → Prop)
    {u v : V} (w : G.Walk u v) (hu : p u) (hv : ¬ p v) :
    ∃ x y : V, G.Adj x y ∧ p x ∧ ¬ p y := by
  obtain ⟨d, hd, hx, hy⟩ := w.exists_boundary_dart {x | p x} hu hv
  exact ⟨d.toProd.1, d.toProd.2, d.adj, hx, hy⟩

/-- **Generic (Lib).** Connected-graph version of `exists_adj_crossing_walk`: if $p$ holds
somewhere and fails somewhere in a connected graph, some edge crosses the boundary of $p$.
Obtained by extracting a walk from connectivity and applying the walk lemma. -/
theorem exists_adj_crossing_of_connected {V : Type*} (G : SimpleGraph V) (p : V → Prop)
    (hconn : G.Connected) {u v : V} (hu : p u) (hv : ¬ p v) :
    ∃ x y : V, G.Adj x y ∧ p x ∧ ¬ p y := by
  obtain ⟨w⟩ := hconn.preconnected u v
  exact exists_adj_crossing_walk G p w hu hv

end OffendedVoterModel.Foundations.FinGraph
