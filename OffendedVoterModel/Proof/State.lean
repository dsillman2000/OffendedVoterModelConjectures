module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Sym.Sym2

public section

namespace OffendedVoterModel.Proof

/-!
# States and events of the offended voter model (EHS26)

Paper-specific finite layer for Eichhorn–Hermann–Seiler, "The offended voter model",
Electron. J. Probab. 31 (2026), paper 4 (arXiv:2502.18619).

In the paper, $N$ individuals sit on the vertex set $\Lambda_N = \{1,\dots,N\}$, initially
joined by the edges $E_N$ of the complete graph; each holds opinion $0$ or $1$. Along a
discordant edge (endpoints with opposite opinions), with voting probability $q$ the endpoints
agree (here `adoptOne` / `adoptZero`), and with probability $1-q$ the edge is permanently
deleted (`deleteEdge`). The process is *absorbed* when no discordant edge remains.

We encode a configuration as a `State N` with the opinion-1 set (the paper's $Z$, with
$Z_n = |Z|$) and the present edge set kept in **separate** fields, so that the paper's
overloaded $Z \setminus \{x,y\}$ notation cannot be conflated. Derived quantities:

* `toSimpleGraph`: the current population graph $G_n = (\Lambda_N, Z_n \cap E_N)$;
* `isDiscordant` / `discordantEdges` / `IsAbsorbed`: discordance and absorption;
* `zCount`, `zMin`: $Z_n$ and $Z^{\min}_n = \min(Z_n, N - Z_n)$;
* `balancedInit`: complete graph with $\lfloor N/2 \rfloor$ opinion-1 vertices;
* `EventA` / `EventB` / `EventC`: the paper's final-state classes $A_N$ (segregation),
  $B_N$ (disconnected consensus), $C_N$ (connected consensus) of Definition 2.1.

This module is the finite combinatorial layer only; the stochastic dynamics and the
conditional proof of the paper's conjectures live in `OffendedVoterModel/Proof/`. Generic
graph lemmas used here live in `OffendedVoterModel.Foundations.FinGraph`.
-/

/-- A configuration of the offended voter model on $\Lambda_N = \mathrm{Fin}\,N$. The field
`ones` is the paper's opinion-1 set $Z$ and `edges` is the set of undirected edges still
present, a subset of the complete-graph edges $E_N$ with no loops. Keeping these as separate
fields makes the paper's overloaded $Z \setminus \{x,y\}$ notation impossible to conflate. -/
structure State (N : ℕ) where
  /-- Vertices holding opinion 1: the paper's $Z$, of size $Z_n = |Z|$. -/
  ones : Finset (Fin N)
  /-- Undirected edges still present: a subset of the complete-graph edges $E_N$. -/
  edges : Finset (Sym2 (Fin N))
  /-- No present edge is a loop: every edge joins two distinct vertices of $\Lambda_N$. -/
  loopless : ∀ e ∈ edges, ¬ e.IsDiag
  deriving DecidableEq

/-- A state is determined by its two finite fields; the loopless proof is a proposition. -/
instance (N : ℕ) : Finite (State N) := by
  let f : State N → Finset (Fin N) × Finset (Sym2 (Fin N)) := fun s => (s.ones, s.edges)
  exact Finite.of_injective f (by
    intro a b h
    cases a with
    | mk ao ae al =>
      cases b with
      | mk bo be bl =>
        simp [f] at h
        rcases h with ⟨h1, h2⟩
        subst bo
        subst be
        rfl)

/-- A finite enumeration of the states. -/
noncomputable instance (N : ℕ) : Fintype (State N) := Fintype.ofFinite (State N)

namespace State

variable {N : ℕ}

/-- The present population graph $G_n = (\Lambda_N, Z_n \cap E_N)$ as a Mathlib `SimpleGraph`.
Connectivity of $G_\infty$ is what distinguishes $A_N$ and $B_N$ from $C_N$. -/
@[expose] def toSimpleGraph (s : State N) : SimpleGraph (Fin N) where
  Adj u v := s(u, v) ∈ s.edges
  symm := ⟨fun u v h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h => s.loopless s(u, u) h (by simp [Sym2.mk_isDiag_iff])⟩

instance (s : State N) : DecidableRel s.toSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (s(u, v) ∈ s.edges))

/-- An edge $\{x,y\}$ is *discordant* iff exactly one endpoint lies in $Z$ (equivalently
$|Z \cap \{x,y\}| = 1$). Defined on `Sym2`, so the test is independent of edge orientation. -/
@[expose] def isDiscordant (s : State N) : Sym2 (Fin N) → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ s.ones) != decide (v ∈ s.ones), by
    intro u v
    by_cases hu : u ∈ s.ones <;> by_cases hv : v ∈ s.ones <;> simp [hu, hv]⟩

lemma isDiscordant_mk (s : State N) (u v : Fin N) :
    s.isDiscordant s(u, v) = (decide (u ∈ s.ones) != decide (v ∈ s.ones)) := by
  rw [State.isDiscordant, Sym2.lift_mk]

/-- The discordant edges that are currently present in the graph. -/
@[expose] def discordantEdges (s : State N) : Finset (Sym2 (Fin N)) :=
  s.edges.filter (fun e => s.isDiscordant e)

/-- *Absorption*: the state has no present discordant edge, so no further event can change
it (the process has reached its terminal configuration). -/
@[expose] def IsAbsorbed (s : State N) : Prop :=
  s.discordantEdges = ∅

instance (s : State N) : Decidable s.IsAbsorbed :=
  inferInstanceAs (Decidable (s.discordantEdges = ∅))

/-- Number of opinion-1 vertices, the paper's $Z_n$. -/
@[expose] def zCount (s : State N) : ℕ := s.ones.card

/-- Minority opinion count, $Z^{\min}_n = \min(Z_n, N - Z_n)$. It equals $0$ exactly when all
vertices share one opinion (consensus). -/
@[expose] def zMin (s : State N) : ℕ := min s.ones.card (N - s.ones.card)

/-- The edge set $E_N$ of the complete graph on $\Lambda_N$: all non-diagonal `Sym2` elements. -/
@[expose] def completeEdges (N : ℕ) : Finset (Sym2 (Fin N)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

/-- The complete graph has $`\binom N2`$ edges. -/
theorem completeEdges_card (N : ℕ) : (completeEdges N).card = Nat.choose N 2 := by
  have h : completeEdges N = (⊤ : SimpleGraph (Fin N)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [completeEdges]
  rw [h, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Initial state: complete graph $E_N$ on $\Lambda_N$ with arbitrary opinion-1 set `ones`. -/
@[expose] def completeInit (N : ℕ) (ones : Finset (Fin N)) : State N where
  ones := ones
  edges := completeEdges N
  loopless _e he := (Finset.mem_filter.mp he).2

/-- The complete-graph start has `zCount = ones.card`. -/
theorem completeInit_zCount (N : ℕ) (ones : Finset (Fin N)) :
    zCount (completeInit N ones) = ones.card := rfl

/-- The complete-graph start has $\binom N2$ edges. -/
theorem completeInit_edges_card (N : ℕ) (ones : Finset (Fin N)) :
    (completeInit N ones).edges.card = Nat.choose N 2 :=
  completeEdges_card N

/-- Initial state: complete graph $E_N$ on $\Lambda_N$ with a balanced start, $\lfloor N/2
\rfloor$ vertices holding opinion 1 (those with index $< N/2$). -/
@[expose] def balancedInit (N : ℕ) : State N where
  ones := Finset.univ.filter (fun i : Fin N => i.val < N / 2)
  edges := completeEdges N
  loopless _e he := (Finset.mem_filter.mp he).2

/-- The balanced start has exactly $\lfloor N/2\rfloor$ opinion-1 vertices. -/
theorem balancedInit_zCount (N : ℕ) : zCount (balancedInit N) = N / 2 := by
  unfold zCount balancedInit
  rw [Fin.card_filter_val_lt]
  exact min_eq_right (Nat.div_le_self N 2)

/-- Voting step (probability $q/2$ in the paper): both endpoints of $e$ adopt opinion $1$;
the edge remains. -/
@[expose] def adoptOne (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones ∪ e.toFinset
  edges := s.edges
  loopless := s.loopless

/-- Voting step (probability $q/2$ in the paper): both endpoints of $e$ adopt opinion $0$;
the edge remains. -/
@[expose] def adoptZero (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones \ e.toFinset
  edges := s.edges
  loopless := s.loopless

/-- Offence step (probability $1-q$ in the paper): delete only the edge $e$; opinions are
unchanged. -/
@[expose] def deleteEdge (s : State N) (e : Sym2 (Fin N)) : State N where
  ones := s.ones
  edges := s.edges.erase e
  loopless e' he' := s.loopless e' (Finset.mem_of_mem_erase he')

/-- Deleting an edge that is present decreases the edge count by one. -/
theorem edges_card_deleteEdge (s : State N) {e : Sym2 (Fin N)} (he : e ∈ s.edges) :
    (s.deleteEdge e).edges.card = s.edges.card - 1 := by
  unfold deleteEdge
  rw [Finset.card_erase_of_mem he]

/-- Adopting opinion 1 on a discordant edge increases $Z$ by exactly one. -/
theorem zCount_adoptOne (s : State N) {e : Sym2 (Fin N)} (he : s.isDiscordant e = true) :
    (s.adoptOne e).zCount = s.zCount + 1 := by
  revert he
  refine Sym2.ind ?_ e
  intro u v he
  simp only [isDiscordant_mk] at he
  by_cases hu : u ∈ s.ones <;> by_cases hv : v ∈ s.ones <;> simp [hu, hv] at he ⊢
  · unfold adoptOne zCount
    rw [Sym2.toFinset_mk_eq]
    simp [hu, hv]
  · unfold adoptOne zCount
    rw [Sym2.toFinset_mk_eq]
    simp [hu, hv]

/-- Adopting opinion 0 on a discordant edge decreases $Z$ by exactly one. -/
theorem zCount_adoptZero (s : State N) {e : Sym2 (Fin N)} (he : s.isDiscordant e = true) :
    (s.adoptZero e).zCount = s.zCount - 1 := by
  revert he
  refine Sym2.ind ?_ e
  intro u v he
  simp only [isDiscordant_mk] at he
  by_cases hu : u ∈ s.ones <;> by_cases hv : v ∈ s.ones <;> simp [hu, hv] at he ⊢
  · unfold adoptZero zCount
    rw [Sym2.toFinset_mk_eq]
    rw [Finset.card_sdiff]
    simp [hu, hv]
  · unfold adoptZero zCount
    rw [Sym2.toFinset_mk_eq]
    rw [Finset.card_sdiff]
    simp [hu, hv]

/-- The product of opinion-class sizes equals $Z^{\min}(N - Z^{\min})$. -/
theorem zCount_mul_sub_eq_zMin (s : State N) :
    s.ones.card * (N - s.ones.card) = s.zMin * (N - s.zMin) := by
  unfold zMin
  have hle : s.ones.card ≤ N := by
    simpa using Finset.card_le_univ s.ones
  by_cases h : s.ones.card ≤ N - s.ones.card
  · simp [min_eq_left h]
  · have h' : N - s.ones.card ≤ s.ones.card := by omega
    rw [min_eq_right h', show N - (N - s.ones.card) = s.ones.card by omega, Nat.mul_comm]

/-- In an absorbed state, no edge connects `s.ones` to `s.onesᶜ`, so at least
$Z^{\min}(N - Z^{\min})$ edges of the complete graph are missing. -/
theorem edges_card_add_zMin_le_of_absorbed (s : State N) (habs : s.IsAbsorbed) :
    s.edges.card + s.zMin * (N - s.zMin) ≤ Nat.choose N 2 := by
  rw [← completeEdges_card N, ← zCount_mul_sub_eq_zMin s]
  let cross : Finset (Sym2 (Fin N)) :=
    (s.ones ×ˢ s.onesᶜ).image (fun p => s(p.1, p.2))
  have hsub_edges : s.edges ⊆ completeEdges N := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.loopless e he⟩
  have hsub_cross : cross ⊆ completeEdges N := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    have hu : u ∈ s.ones := (Finset.mem_product.mp huv).1
    have hv : v ∉ s.ones := by
      simpa using (Finset.mem_product.mp huv).2
    have hne : u ≠ v := fun h => hv (h ▸ hu)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hne]⟩
  have hdisj : Disjoint s.edges cross := by
    rw [Finset.disjoint_left]
    intro e heE heC
    rcases Finset.mem_image.mp heC with ⟨⟨u, v⟩, huv, rfl⟩
    have hu : u ∈ s.ones := (Finset.mem_product.mp huv).1
    have hv : v ∉ s.ones := by
      simpa using (Finset.mem_product.mp huv).2
    have hdisc : s.isDiscordant s(u, v) = true := by
      simp [isDiscordant_mk, hu, hv]
    have hmem : s(u, v) ∈ s.discordantEdges :=
      Finset.mem_filter.mpr ⟨heE, hdisc⟩
    have hempty : s.discordantEdges = ∅ := habs
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  have hcard_cross : cross.card = s.ones.card * (N - s.ones.card) := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
    · intro p hp q hq hpq
      have hp1 : p.1 ∈ s.ones := (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∉ s.ones := by simpa using (Finset.mem_product.mp hp).2
      have hq1 : q.1 ∈ s.ones := (Finset.mem_product.mp hq).1
      have hq2 : q.2 ∉ s.ones := by simpa using (Finset.mem_product.mp hq).2
      have hpair := Sym2.eq_iff.mp hpq
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact hp2 (h2 ▸ hq1)
  have hunion : s.edges ∪ cross ⊆ completeEdges N := Finset.union_subset hsub_edges hsub_cross
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hcard_cross] at hle
  exact hle

/-- Minimum vertex degree $D^{\min}$ of the graph `s.toSimpleGraph` (or `0` if `N = 0`). -/
@[expose] def minDegree (s : State N) : ℕ :=
  s.toSimpleGraph.minDegree

/-- Every vertex has degree at least `s.minDegree`. -/
theorem minDegree_le_degree (s : State N) (v : Fin N) :
    s.minDegree ≤ s.toSimpleGraph.degree v :=
  s.toSimpleGraph.minDegree_le_degree v

/-- Lower bound on discordant edges in terms of $Z^{\min}$ and $D^{\min}$:
$|E_d(s)| \ge Z^{\min}(s)\,(D^{\min}(s) - Z^{\min}(s))$. -/
theorem discordantEdges_card_ge_zMin_mul_minDegree (s : State N) :
    s.zMin * (s.minDegree - s.zMin) ≤ s.discordantEdges.card := by
  let A : Finset (Fin N) :=
    if s.ones.card ≤ N - s.ones.card then s.ones else s.onesᶜ
  have hA_card : A.card = s.zMin := by
    unfold zMin A
    split_ifs with h
    · exact (min_eq_left h).symm
    · have hle : N - s.ones.card ≤ s.ones.card := by omega
      rw [Finset.card_compl, Fintype.card_fin]
      exact (min_eq_right hle).symm
  have hA_disc : ∀ u v : Fin N, u ∈ A → v ∉ A → s.isDiscordant s(u, v) = true := by
    intro u v hu hv
    unfold A at hu hv
    split_ifs at hu hv
    · simp [isDiscordant_mk, hu, hv]
    · have hu' : u ∉ s.ones := by simpa using hu
      have hv' : v ∈ s.ones := by simpa using hv
      simp [isDiscordant_mk, hu', hv']
  let pairs : Finset ((u : Fin N) × Fin N) :=
    A.sigma (fun u => s.toSimpleGraph.neighborFinset u \ A)
  let f : ((u : Fin N) × Fin N) → Sym2 (Fin N) := fun p => s(p.1, p.2)
  have hf_sub : pairs.image f ⊆ s.discordantEdges := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    have hu : u ∈ A := (Finset.mem_sigma.mp huv).1
    have hv_mem : v ∈ s.toSimpleGraph.neighborFinset u \ A := (Finset.mem_sigma.mp huv).2
    have hv_nbr : v ∈ s.toSimpleGraph.neighborFinset u := (Finset.mem_sdiff.mp hv_mem).1
    have hv_notA : v ∉ A := (Finset.mem_sdiff.mp hv_mem).2
    have hadj : s.toSimpleGraph.Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv_nbr
    have heE : s(u, v) ∈ s.edges := hadj
    exact Finset.mem_filter.mpr ⟨heE, hA_disc u v hu hv_notA⟩
  have hf_inj : Set.InjOn f pairs := by
    intro p hp q hq hpq
    have hp1 : p.1 ∈ A := (Finset.mem_sigma.mp hp).1
    have hp2 : p.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).2
    have hq1 : q.1 ∈ A := (Finset.mem_sigma.mp hq).1
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exfalso; exact hp2 (h2 ▸ hq1)
  have hcard_pairs : s.zMin * (s.minDegree - s.zMin) ≤ pairs.card := by
    rw [Finset.card_sigma, ← hA_card]
    have hsum_le : ∀ (T : Finset (Fin N)) (k : ℕ) (g : Fin N → ℕ),
        (∀ u ∈ T, k ≤ g u) → T.card * k ≤ ∑ u ∈ T, g u := by
      intro T k g hg
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.add_mul, Nat.one_mul]
        have := hg a (Finset.mem_insert_self a T)
        have := ih (fun u hu => hg u (Finset.mem_insert_of_mem hu))
        omega
    apply hsum_le
    intro u _
    have h1 : s.toSimpleGraph.degree u - A.card ≤
        (s.toSimpleGraph.neighborFinset u \ A).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : s.toSimpleGraph.neighborFinset u ⊆
          (s.toSimpleGraph.neighborFinset u \ A) ∪ A := by
        intro v hv
        by_cases hvA : v ∈ A
        · exact Finset.mem_union_right _ hvA
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
      have hle := le_trans (Finset.card_le_card hsub)
        (Finset.card_union_le (s.toSimpleGraph.neighborFinset u \ A) A)
      omega
    have h2 : s.minDegree - A.card ≤ s.toSimpleGraph.degree u - A.card :=
      Nat.sub_le_sub_right (s.minDegree_le_degree u) A.card
    omega
  calc s.zMin * (s.minDegree - s.zMin)
      ≤ pairs.card := hcard_pairs
    _ = (pairs.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ s.discordantEdges.card := Finset.card_le_card hf_sub

end State

/-- Paper Definition 2.1: *segregation* $A_N$: the final graph $G_\infty$ is disconnected and
$Z^{\min}_\infty > 0$. Both opinions survive, with local consensus on each component. -/
@[expose] def EventA {N : ℕ} (s : State N) : Prop :=
  ¬ s.toSimpleGraph.Connected ∧ 0 < s.zMin

/-- Paper Definition 2.1: *disconnected consensus* $B_N$: all vertices share one opinion,
$Z^{\min}_\infty = 0$, but the final graph $G_\infty$ is disconnected. -/
@[expose] def EventB {N : ℕ} (s : State N) : Prop :=
  ¬ s.toSimpleGraph.Connected ∧ s.zMin = 0

/-- Paper Definition 2.1: *connected consensus* $C_N$: all vertices share one opinion,
$Z^{\min}_\infty = 0$, and the final graph $G_\infty$ is connected. -/
@[expose] def EventC {N : ℕ} (s : State N) : Prop :=
  s.toSimpleGraph.Connected ∧ s.zMin = 0

end OffendedVoterModel.Proof
