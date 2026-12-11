module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import OffendedVoterModel.Foundations.Probability.PMF
public import OffendedVoterModel.Proof.State
public import OffendedVoterModel.Proof.Events

open scoped BigOperators ENNReal NNReal

set_option maxHeartbeats 2000000

public section

namespace OffendedVoterModel.Proof

noncomputable instance (N : ℕ) : DecidablePred (fun s : State N => s.IsAbsorbed ∧ EventA s) := fun _ => Classical.propDecidable _
noncomputable instance (N : ℕ) : DecidablePred (fun s : State N => s.IsAbsorbed ∧ EventB s) := fun _ => Classical.propDecidable _
noncomputable instance (N : ℕ) : DecidablePred (fun s : State N => s.IsAbsorbed ∧ EventC s) := fun _ => Classical.propDecidable _
noncomputable instance (N : ℕ) : DecidablePred (@EventA N) := fun _ => Classical.propDecidable _
noncomputable instance (N : ℕ) : DecidablePred (@EventB N) := fun _ => Classical.propDecidable _
noncomputable instance (N : ℕ) : DecidablePred (@EventC N) := fun _ => Classical.propDecidable _

/-!
# Offended voter dynamics (EHS26)

The finite-state Markov chain of the paper: a discordant edge is chosen uniformly
at random, then with probability $q/2$ each endpoint adopts the other's opinion,
and with probability $1-q$ the edge is deleted. Absorption is proved with finite
`PMF` sums and a decreasing edge-count rank; the one-step estimates hold for every
discordant edge, so they survive averaging over the uniform choice.
-/

/-- The three-outcome distribution on `Fin 3` with weights $q/2$, $q/2$, $1-q$. -/
@[expose] noncomputable def outcomePMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (Fin 3) := by
  let aq : NNReal := ⟨q / 2, by positivity⟩
  let bq : NNReal := ⟨1 - q, by linarith⟩
  refine PMF.ofFintype
    (fun i => if i = 0 then (aq : ENNReal) else if i = 1 then (aq : ENNReal) else (bq : ENNReal)) ?_
  rw [Fin.sum_univ_three]
  norm_num
  change (aq : ENNReal) + (aq : ENNReal) + (bq : ENNReal) = ((1 : NNReal) : ENNReal)
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  congr 1
  apply NNReal.coe_injective
  change (q / 2) + (q / 2) + (1 - q) = (1 : ℝ)
  ring

/-- The `0` outcome has mass $q/2$. -/
theorem outcomePMF_zero (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (outcomePMF q hq0 hq1 (0 : Fin 3)).toReal = q / 2 := by
  unfold outcomePMF
  simp
  change ((NNReal.mk (q / 2) (by positivity) : NNReal) : ENNReal).toReal = q / 2
  exact ENNReal.coe_toReal _

/-- The `1` outcome has mass $q/2$. -/
theorem outcomePMF_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (outcomePMF q hq0 hq1 (1 : Fin 3)).toReal = q / 2 := by
  unfold outcomePMF
  simp
  change ((NNReal.mk (q / 2) (by positivity) : NNReal) : ENNReal).toReal = q / 2
  exact ENNReal.coe_toReal _

/-- The deletion outcome has mass $1-q$. -/
theorem outcomePMF_two (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (outcomePMF q hq0 hq1 (2 : Fin 3)).toReal = 1 - q := by
  unfold outcomePMF
  simp
  change ((NNReal.mk (1 - q) (by linarith) : NNReal) : ENNReal).toReal = 1 - q
  exact ENNReal.coe_toReal _

/-- One step of the offended voter chain. -/
@[expose] noncomputable def stepPMF {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) : PMF (State N) :=
  if h : s.discordantEdges.Nonempty then
    (OffendedVoterModel.Foundations.Probability.uniformOfFinset s.discordantEdges h).bind (fun e =>
      (outcomePMF q hq0 hq1).bind (fun i =>
        PMF.pure (match i with
          | 0 => s.adoptOne e
          | 1 => s.adoptZero e
          | _ => s.deleteEdge e)))
  else PMF.pure s

/-- The chain after `n` steps. -/
@[expose] noncomputable def chainPMF {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : State N) (n : ℕ) : PMF (State N) :=
  OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n s₀

/-- Absorbed states are fixed by the chain. -/
theorem stepPMF_fixed_of_absorbed {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hs : s.IsAbsorbed) : stepPMF q hq0 hq1 s = PMF.pure s := by
  have hne : ¬ s.discordantEdges.Nonempty := by
    simpa [State.IsAbsorbed] using hs
  simp [stepPMF, hne]

/-- States whose edge count has dropped by at least `k`, or which are absorbed. -/
@[expose] noncomputable def reachedSet {N : ℕ} (s₀ : State N) (k : ℕ) : Finset (State N) :=
  Finset.univ.filter (fun t => t.edges.card + k ≤ s₀.edges.card ∨ t.IsAbsorbed)

/-- From a reached state, the next step lands in the next reached set with mass at
least $1-q$: a deletion always decreases the edge count, and absorbed states stay. -/
theorem stepPMF_reached_mass {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ t : State N) (k : ℕ) (ht : t ∈ reachedSet s₀ k) :
    1 - q ≤ OffendedVoterModel.Foundations.Probability.massOf (stepPMF q hq0 hq1 t) (reachedSet s₀ (k + 1)) := by
  have ht' := Finset.mem_filter.mp ht
  have htle_or := ht'.2
  by_cases habs : t.IsAbsorbed
  · have hstep := stepPMF_fixed_of_absorbed q hq0 hq1 t habs
    rw [hstep]
    unfold OffendedVoterModel.Foundations.Probability.massOf
    have hmem : t ∈ reachedSet s₀ (k + 1) := by
      simp [reachedSet, habs]
    rw [Finset.sum_eq_single_of_mem t hmem]
    · simp [PMF.pure_apply]
      linarith
    · intro b hb hbt
      simp [PMF.pure_apply, hbt]
  · have htle : t.edges.card + k ≤ s₀.edges.card := by
      rcases htle_or with h | h
      · exact h
      · exact False.elim (habs h)
    have hne : t.discordantEdges.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      simpa [State.IsAbsorbed] using habs)
    have hstep : stepPMF q hq0 hq1 t =
        (OffendedVoterModel.Foundations.Probability.uniformOfFinset t.discordantEdges hne).bind (fun e =>
          (outcomePMF q hq0 hq1).bind (fun i =>
            PMF.pure (match i with
              | 0 => t.adoptOne e
              | 1 => t.adoptZero e
              | _ => t.deleteEdge e))) := by
      simp [stepPMF, hne]
    rw [hstep]
    apply OffendedVoterModel.Foundations.Probability.massOf_uniformOfFinset_bind_ge
    intro e he
    by_cases hslack : t.edges.card + (k + 1) ≤ s₀.edges.card
    · rw [OffendedVoterModel.Foundations.Probability.massOf_bind (p := outcomePMF q hq0 hq1)
        (K := fun i => PMF.pure (match i with
          | 0 => t.adoptOne e
          | 1 => t.adoptZero e
          | _ => t.deleteEdge e)) (s := reachedSet s₀ (k + 1))]
      rw [Fin.sum_univ_three]
      norm_num
      have h0nonneg : 0 ≤ (outcomePMF q hq0 hq1 (0 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.adoptOne e)) (reachedSet s₀ (k + 1)) := by exact mul_nonneg ENNReal.toReal_nonneg (OffendedVoterModel.Foundations.Probability.massOf_nonneg _ _)
      have h1nonneg : 0 ≤ (outcomePMF q hq0 hq1 (1 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.adoptZero e)) (reachedSet s₀ (k + 1)) := by exact mul_nonneg ENNReal.toReal_nonneg (OffendedVoterModel.Foundations.Probability.massOf_nonneg _ _)
      have h2le : (outcomePMF q hq0 hq1 (2 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.deleteEdge e)) (reachedSet s₀ (k + 1)) = 1 - q := by
        rw [outcomePMF_two]
        have he_edges : e ∈ t.edges := (Finset.mem_filter.mp he).1
        have hdel_card : (t.deleteEdge e).edges.card = t.edges.card - 1 :=
          State.edges_card_deleteEdge t he_edges
        have hmem : t.deleteEdge e ∈ reachedSet s₀ (k + 1) := by
          simp [reachedSet]
          left
          rw [hdel_card]
          omega
        unfold OffendedVoterModel.Foundations.Probability.massOf
        rw [Finset.sum_eq_single_of_mem _ hmem]
        · simp [PMF.pure_apply]
        · intro b hb hbt
          simp [PMF.pure_apply, hbt]
      rw [h2le]
      have hsum : 0 ≤ (outcomePMF q hq0 hq1 (0 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.adoptOne e)) (reachedSet s₀ (k + 1)) +
          (outcomePMF q hq0 hq1 (1 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.adoptZero e)) (reachedSet s₀ (k + 1)) :=
        add_nonneg h0nonneg h1nonneg
      linarith
    · have htight : t.edges.card + k = s₀.edges.card := by omega
      have he_edges : e ∈ t.edges := (Finset.mem_filter.mp he).1
      have hcardpos : 0 < t.edges.card := Finset.card_pos.mpr ⟨e, he_edges⟩
      have hdel_card : (t.deleteEdge e).edges.card = t.edges.card - 1 :=
        State.edges_card_deleteEdge t he_edges
      have hdel_mem : t.deleteEdge e ∈ reachedSet s₀ (k + 1) := by
        simp [reachedSet]
        left
        rw [hdel_card]
        omega
      rw [OffendedVoterModel.Foundations.Probability.massOf_bind (p := outcomePMF q hq0 hq1)
        (K := fun i => PMF.pure (match i with
          | 0 => t.adoptOne e
          | 1 => t.adoptZero e
          | _ => t.deleteEdge e)) (s := reachedSet s₀ (k + 1))]
      rw [Fin.sum_univ_three]
      norm_num
      have h0nonneg : 0 ≤ (outcomePMF q hq0 hq1 (0 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.adoptOne e)) (reachedSet s₀ (k + 1)) := by exact mul_nonneg ENNReal.toReal_nonneg (OffendedVoterModel.Foundations.Probability.massOf_nonneg _ _)
      have h1nonneg : 0 ≤ (outcomePMF q hq0 hq1 (1 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.adoptZero e)) (reachedSet s₀ (k + 1)) := by exact mul_nonneg ENNReal.toReal_nonneg (OffendedVoterModel.Foundations.Probability.massOf_nonneg _ _)
      have h2eq : (outcomePMF q hq0 hq1 (2 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.deleteEdge e)) (reachedSet s₀ (k + 1)) = 1 - q := by
        rw [outcomePMF_two]
        unfold OffendedVoterModel.Foundations.Probability.massOf
        rw [Finset.sum_eq_single_of_mem _ hdel_mem]
        · simp [PMF.pure_apply]
        · intro b hb hbt
          simp [PMF.pure_apply, hbt]
      rw [h2eq]
      have hsum : 0 ≤ (outcomePMF q hq0 hq1 (0 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.adoptOne e)) (reachedSet s₀ (k + 1)) +
          (outcomePMF q hq0 hq1 (1 : Fin 3)).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (t.adoptZero e)) (reachedSet s₀ (k + 1)) :=
        add_nonneg h0nonneg h1nonneg
      linarith

/-- After `k` steps, the mass of reached states is at least $(1-q)^k$. -/
theorem reached_mass_ge {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : State N) (k : ℕ) :
    (1 - q) ^ k ≤ OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 s₀ k) (reachedSet s₀ k) := by
  induction k with
  | zero =>
      have hmass : OffendedVoterModel.Foundations.Probability.massOf (PMF.pure s₀) (reachedSet s₀ 0) = 1 := by
        unfold OffendedVoterModel.Foundations.Probability.massOf
        have hmem : s₀ ∈ reachedSet s₀ 0 := by simp [reachedSet]
        rw [Finset.sum_eq_single_of_mem s₀ hmem]
        · simp [PMF.pure_apply]
        · intro b hb hbs
          simp [PMF.pure_apply, hbs]
      change 1 ≤ OffendedVoterModel.Foundations.Probability.massOf (PMF.pure s₀) (reachedSet s₀ 0)
      rw [hmass]
  | succ k ih =>
      have hnext : chainPMF q hq0 hq1 s₀ (k + 1) =
          (chainPMF q hq0 hq1 s₀ k).bind (stepPMF q hq0 hq1) := by
        rfl
      have hstep := OffendedVoterModel.Foundations.Probability.massOf_bind (chainPMF q hq0 hq1 s₀ k)
        (stepPMF q hq0 hq1) (reachedSet s₀ (k + 1))
      have hpoint : ∀ t : State N,
          (chainPMF q hq0 hq1 s₀ k t).toReal *
              OffendedVoterModel.Foundations.Probability.massOf (stepPMF q hq0 hq1 t) (reachedSet s₀ (k + 1)) ≥
            (if t ∈ reachedSet s₀ k then (1 - q) * (chainPMF q hq0 hq1 s₀ k t).toReal else 0) := by
        intro t
        by_cases ht : t ∈ reachedSet s₀ k
        · simp [ht]
          have hm := stepPMF_reached_mass q hq0 hq1 s₀ t k ht
          have hp : 0 ≤ (chainPMF q hq0 hq1 s₀ k t).toReal := ENNReal.toReal_nonneg
          nlinarith [mul_le_mul_of_nonneg_left hm hp]
        · simp [ht]
          exact mul_nonneg ENNReal.toReal_nonneg (OffendedVoterModel.Foundations.Probability.massOf_nonneg _ _)
      calc
        (1 - q) ^ (k + 1) = (1 - q) ^ k * (1 - q) := by ring
        _ ≤ OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 s₀ k) (reachedSet s₀ k) * (1 - q) := by
              exact mul_le_mul_of_nonneg_right ih (by linarith)
        _ = ∑ t ∈ reachedSet s₀ k, (1 - q) * (chainPMF q hq0 hq1 s₀ k t).toReal := by
              unfold OffendedVoterModel.Foundations.Probability.massOf
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro t ht
              ring
        _ ≤ ∑ t ∈ reachedSet s₀ k, (chainPMF q hq0 hq1 s₀ k t).toReal *
              OffendedVoterModel.Foundations.Probability.massOf (stepPMF q hq0 hq1 t) (reachedSet s₀ (k + 1)) := by
              apply Finset.sum_le_sum
              intro t ht
              have hm := stepPMF_reached_mass q hq0 hq1 s₀ t k ht
              have hp : 0 ≤ (chainPMF q hq0 hq1 s₀ k t).toReal := ENNReal.toReal_nonneg
              nlinarith [mul_le_mul_of_nonneg_left hm hp]
        _ ≤ ∑ t : State N, (chainPMF q hq0 hq1 s₀ k t).toReal *
              OffendedVoterModel.Foundations.Probability.massOf (stepPMF q hq0 hq1 t) (reachedSet s₀ (k + 1)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro t ht
                exact Finset.mem_univ t
              · intro t htuniv htnmem
                exact mul_nonneg ENNReal.toReal_nonneg (OffendedVoterModel.Foundations.Probability.massOf_nonneg _ _)
        _ = OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 s₀ (k + 1)) (reachedSet s₀ (k + 1)) := by
              rw [hnext, hstep]

/-- Iterating the macro kernel `M` steps is the same as `M` blocks of the original kernel. -/
theorem iterateKernel_macro {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (m M : ℕ) :
    OffendedVoterModel.Foundations.Probability.iterateKernel (OffendedVoterModel.Foundations.Probability.iterateKernel
      (stepPMF q hq0 hq1) M) m s =
      OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) (M * m) s := by
  induction m with
  | zero => simp [OffendedVoterModel.Foundations.Probability.iterateKernel]
  | succ m ih =>
      rw [OffendedVoterModel.Foundations.Probability.iterateKernel]
      rw [ih]
      rw [OffendedVoterModel.Foundations.Probability.iterateKernel_bind_iterateKernel]
      congr 1

/-- The non-absorbed mass tends to zero for $0<q\le1$. -/
theorem nonAbsorbed_tendsto_zero {N : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : State N) :
    Filter.Tendsto (fun n : ℕ => OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le s₀ n)
      (Finset.univ.filter (fun t => ¬ t.IsAbsorbed))) Filter.atTop (nhds 0) := by
  let K : State N → PMF (State N) := stepPMF (N := N) q hq0.le hq1.le
  let M : ℕ := Nat.choose N 2 + 1
  let r : ℝ := (1 - q) ^ M
  have hrpos : 0 < r := pow_pos (by linarith) _
  have hrle : r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hfix_macro : ∀ a : State N, a.IsAbsorbed →
      OffendedVoterModel.Foundations.Probability.iterateKernel K M a = PMF.pure a := by
    intro a ha
    induction M with
    | zero => rfl
    | succ M ih =>
        rw [OffendedVoterModel.Foundations.Probability.iterateKernel]
        rw [ih]
        rw [PMF.pure_bind]
        exact stepPMF_fixed_of_absorbed q hq0.le hq1.le a ha
  have hreach : ∀ a : State N, ¬ a.IsAbsorbed → r ≤
      OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel K M a)
        (Finset.univ.filter (fun t => t.IsAbsorbed)) := by
    intro a ha
    have hreached := reached_mass_ge q hq0.le hq1.le a M
    have hsub : reachedSet a M ⊆ Finset.univ.filter (fun t => t.IsAbsorbed) := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases habs : t.IsAbsorbed
      · exact habs
      · have hle : t.edges.card + M ≤ a.edges.card := by
          rcases ht'.2 with h | h
          · exact h
          · exact False.elim (habs h)
        have htoolarge : a.edges.card < M := by
          have heq : a.edges ⊆ State.completeEdges N := by
            intro e he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, a.loopless e he⟩
          have hcard : a.edges.card ≤ Nat.choose N 2 := by
            calc
              a.edges.card ≤ (State.completeEdges N).card := Finset.card_le_card heq
              _ = Nat.choose N 2 := State.completeEdges_card N
          dsimp [M]
          omega
        omega
    have hmono := OffendedVoterModel.Foundations.Probability.massOf_le_massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel K M a) hsub
    exact le_trans hreached hmono
  have hmacro : Filter.Tendsto (fun m : ℕ =>
      OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel
        (OffendedVoterModel.Foundations.Probability.iterateKernel K M) m s₀)
        (Finset.univ.filter (fun t => ¬ t.IsAbsorbed))) Filter.atTop (nhds 0) :=
    OffendedVoterModel.Foundations.Probability.prob_not_absorbed_tendsto_zero
      (OffendedVoterModel.Foundations.Probability.iterateKernel K M) (fun t : State N => t.IsAbsorbed)
      hfix_macro r hrpos hrle hreach s₀
  have hsubseq : Filter.Tendsto (fun m : ℕ => OffendedVoterModel.Foundations.Probability.massOf
      (chainPMF q hq0.le hq1.le s₀ (M * m)) (Finset.univ.filter (fun t => ¬ t.IsAbsorbed)))
      Filter.atTop (nhds 0) := by
    have h := hmacro
    apply h.congr'
    filter_upwards with m
    simp only [chainPMF]
    rw [iterateKernel_macro]
  have huanti : Antitone (fun n : ℕ => OffendedVoterModel.Foundations.Probability.massOf
      (chainPMF q hq0.le hq1.le s₀ n) (Finset.univ.filter (fun t => ¬ t.IsAbsorbed))) := by
    refine antitone_nat_of_succ_le ?_
    intro n
    have hmono := OffendedVoterModel.Foundations.Probability.massOf_mono_of_fixed K
      (Finset.univ.filter (fun t : State N => t.IsAbsorbed))
      (by intro a ha; exact stepPMF_fixed_of_absorbed q hq0.le hq1.le a (Finset.mem_filter.mp ha).2) s₀ n
    have hsplit_n := OffendedVoterModel.Foundations.Probability.massOf_add_compl (chainPMF q hq0.le hq1.le s₀ n)
      (fun t : State N => t.IsAbsorbed)
    have hsplit_s := OffendedVoterModel.Foundations.Probability.massOf_add_compl (chainPMF q hq0.le hq1.le s₀ (n+1))
      (fun t : State N => t.IsAbsorbed)
    change OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le s₀ (n + 1)) _ ≤
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le s₀ n) _
    dsimp [chainPMF] at hmono hsplit_n hsplit_s ⊢
    linarith
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨m0, hm0⟩ := (Metric.tendsto_atTop.1 hsubseq) ε hε
  refine ⟨M * m0, ?_⟩
  intro n hn
  have hle : (fun n => OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le s₀ n)
      (Finset.univ.filter (fun t => ¬ t.IsAbsorbed))) n ≤
      (fun n => OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le s₀ n)
        (Finset.univ.filter (fun t => ¬ t.IsAbsorbed))) (M * m0) := huanti hn
  have hnear := hm0 m0 le_rfl
  rw [Real.dist_eq] at hnear ⊢
  simp only [sub_zero] at hnear ⊢
  rw [abs_of_nonneg (OffendedVoterModel.Foundations.Probability.massOf_nonneg
    (chainPMF q hq0.le hq1.le s₀ (M * m0))
    (Finset.univ.filter (fun t => ¬ t.IsAbsorbed)))] at hnear
  rw [abs_of_nonneg (OffendedVoterModel.Foundations.Probability.massOf_nonneg
    (chainPMF q hq0.le hq1.le s₀ n)
    (Finset.univ.filter (fun t => ¬ t.IsAbsorbed)))]
  exact lt_of_le_of_lt hle hnear

/-- Limiting mass at an absorbed state: the supremum of the chain's mass there. -/
@[expose] noncomputable def terminalStatePMF {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ s : State N) : ℝ :=
  sSup ((fun n : ℕ => ((chainPMF q hq0 hq1 s₀ n) s).toReal) '' Set.univ)

/-- The absorbed states in $A_N$, $B_N$, $C_N$. -/
@[expose] noncomputable def absA (N : ℕ) : Finset (State N) := by
  classical
  exact Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventA s)
@[expose] noncomputable def absB (N : ℕ) : Finset (State N) := by
  classical
  exact Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventB s)
@[expose] noncomputable def absC (N : ℕ) : Finset (State N) := by
  classical
  exact Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventC s)

/-- Probability of segregation $A_N$ in the terminal state. -/
@[expose] noncomputable def probA (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ℝ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventA s),
    terminalStatePMF q hq0 hq1 (State.balancedInit N) s

/-- Probability of disconnected consensus $B_N$ in the terminal state. -/
@[expose] noncomputable def probB (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ℝ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventB s),
    terminalStatePMF q hq0 hq1 (State.balancedInit N) s

/-- Probability of connected consensus $C_N$ in the terminal state. -/
@[expose] noncomputable def probC (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ℝ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventC s),
    terminalStatePMF q hq0 hq1 (State.balancedInit N) s

/-- Absorbed states whose surviving graph is disconnected: the complement of $C_N$. -/
@[expose] noncomputable def absDisconnected (N : ℕ) : Finset (State N) := by
  classical
  exact Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ ¬ s.toSimpleGraph.Connected)

/-- Probability that the terminal graph is disconnected, i.e. of $A_N \cup B_N$. -/
@[expose] noncomputable def probDisconnected (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ℝ := by
  classical
  exact ∑ s ∈ absDisconnected N, terminalStatePMF q hq0 hq1 (State.balancedInit N) s

/-- Absorbed disconnected states with at least $\varepsilon\binom N2$ surviving edges. -/
@[expose] noncomputable def absDenseDisconnected (N : ℕ) (ε : ℝ) : Finset (State N) := by
  classical
  exact (absDisconnected N).filter (fun s : State N =>
    ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ))

/-- Terminal probability of a disconnected graph with at least $\varepsilon\binom N2$ edges. -/
@[expose] noncomputable def probDenseDisconnected (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε : ℝ) : ℝ := by
  classical
  exact ∑ s ∈ absDenseDisconnected N ε, terminalStatePMF q hq0 hq1 (State.balancedInit N) s

/-- The minority-count condition of EHS's $\varepsilon$-consensus:
$Z^{\min} \le \varepsilon N$.

EHS (p. 4) additionally require a largest connected component of size at least
$(1-\varepsilon)N$. Without that clause this event is strictly larger than their
$C_N^\varepsilon$: a disconnected consensus with many components qualifies here and not
there. -/
@[expose] def EventMinorityAtMostEps {N : ℕ} (ε : ℝ) (s : State N) : Prop :=
  (s.zMin : ℝ) ≤ ε * (N : ℝ)

/-- The absorbed states satisfying the minority-count condition. -/
@[expose] noncomputable def absMinorityAtMostEps (N : ℕ) (ε : ℝ) : Finset (State N) := by
  classical
  exact Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventMinorityAtMostEps ε s)

/-- Dense connected consensus $C_N \cap \{D^{\min}_\infty \ge \kappa N\}$ (Theorem 3.4). -/
@[expose] def EventCDense {N : ℕ} (κ : ℝ) (s : State N) : Prop :=
  EventC s ∧ κ * (N : ℝ) ≤ (s.minDegree : ℝ)

/-- The absorbed states in dense connected consensus. -/
@[expose] noncomputable def absCDense (N : ℕ) (κ : ℝ) : Finset (State N) := by
  classical
  exact Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventCDense κ s)

/-- Probability of dense connected consensus in the terminal state, starting from the
complete graph with initial opinion-1 set `ones`. -/
@[expose] noncomputable def probCDense (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ones : Finset (Fin N)) (κ : ℝ) : ℝ :=
  ∑ s ∈ absCDense N κ, terminalStatePMF q hq0 hq1 (State.completeInit N ones) s

/-- Probability that the terminal state satisfies the minority-count condition, starting
from the complete graph with initial opinion-1 set `ones`. This is the probability of a
strictly larger event than EHS's $C_N^\varepsilon$. -/
@[expose] noncomputable def probMinorityAtMostEps (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ones : Finset (Fin N)) (ε : ℝ) : ℝ :=
  ∑ s ∈ absMinorityAtMostEps N ε, terminalStatePMF q hq0 hq1 (State.completeInit N ones) s

/-- The chain's mass on absorbed minority-count states is below `probMinorityAtMostEps`. -/
theorem probMinorityAtMostEps_ge_chain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ones : Finset (Fin N)) (ε : ℝ) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.completeInit N ones) n)
      (absMinorityAtMostEps N ε) ≤
    probMinorityAtMostEps N q hq0 hq1 ones ε := by
  classical
  unfold probMinorityAtMostEps
  apply Finset.sum_le_sum
  intro s _
  let f : ℕ → ℝ := fun n => ((chainPMF q hq0 hq1 (State.completeInit N ones) n) s).toReal
  have hbdd : BddAbove (f '' Set.univ) := by
    refine ⟨1, ?_⟩
    rintro y ⟨m, -, rfl⟩
    have hle : OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.completeInit N ones) m) {s} ≤
        OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.completeInit N ones) m) Finset.univ :=
      OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ (by simp)
    unfold f
    unfold OffendedVoterModel.Foundations.Probability.massOf at hle
    simp at hle
    have huniv := OffendedVoterModel.Foundations.Probability.massOf_univ (chainPMF q hq0 hq1 (State.completeInit N ones) m)
    unfold OffendedVoterModel.Foundations.Probability.massOf at huniv
    linarith
  have hmem : f n ∈ f '' Set.univ := ⟨n, Set.mem_univ n, rfl⟩
  change ((chainPMF q hq0 hq1 (State.completeInit N ones) n) s).toReal ≤ sSup (f '' Set.univ)
  exact le_csSup hbdd hmem

/-- `probMinorityAtMostEps` is at most $1$. -/
theorem probMinorityAtMostEps_le_one {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ones : Finset (Fin N)) (ε : ℝ) :
    probMinorityAtMostEps N q hq0 hq1 ones ε ≤ 1 := by
  classical
  let s₀ := State.completeInit N ones
  let f : State N → ℕ → ℝ := fun s n => ((chainPMF q hq0 hq1 s₀ n) s).toReal
  have hmono : ∀ s : State N, s.IsAbsorbed → Monotone (f s) := by
    intro s hs
    refine monotone_nat_of_le_succ ?_
    intro n
    have hm := OffendedVoterModel.Foundations.Probability.massOf_mono_of_fixed (stepPMF q hq0 hq1)
      ({s} : Finset (State N))
      (by intro a ha; simp at ha; subst a; exact stepPMF_fixed_of_absorbed q hq0 hq1 s hs)
      s₀ n
    unfold OffendedVoterModel.Foundations.Probability.massOf at hm
    simp at hm
    simpa [chainPMF, f] using hm
  have hbdd : ∀ s : State N, BddAbove (Set.range (f s)) := by
    intro s
    refine ⟨1, ?_⟩
    rintro y ⟨n, rfl⟩
    have hle := OffendedVoterModel.Foundations.Probability.massOf_le_massOf
      (chainPMF q hq0 hq1 s₀ n) (by simp : ({s} : Finset (State N)) ⊆ Finset.univ)
    unfold OffendedVoterModel.Foundations.Probability.massOf at hle
    simp at hle
    have huniv := OffendedVoterModel.Foundations.Probability.massOf_univ (chainPMF q hq0 hq1 s₀ n)
    unfold OffendedVoterModel.Foundations.Probability.massOf at huniv
    linarith
  have htend : ∀ s ∈ absMinorityAtMostEps N ε,
      Filter.Tendsto (f s) Filter.atTop (nhds (terminalStatePMF q hq0 hq1 s₀ s)) := by
    intro s hs
    have habs : s.IsAbsorbed := (by simpa [absMinorityAtMostEps] using hs : s.IsAbsorbed ∧ EventMinorityAtMostEps ε s).1
    apply tendsto_atTop_isLUB (hmono s habs)
    simpa [terminalStatePMF, f] using (isLUB_csSup (Set.range_nonempty (f s)) (hbdd s))
  have htend_sum : Filter.Tendsto (fun n : ℕ => ∑ s ∈ absMinorityAtMostEps N ε, f s n) Filter.atTop
      (nhds (∑ s ∈ absMinorityAtMostEps N ε, terminalStatePMF q hq0 hq1 s₀ s)) := by
    have hsubset : ∀ t : Finset (State N), t ⊆ absMinorityAtMostEps N ε →
        Filter.Tendsto (fun n : ℕ => ∑ s ∈ t, f s n) Filter.atTop
          (nhds (∑ s ∈ t, terminalStatePMF q hq0 hq1 s₀ s)) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (htend a (ht (Finset.mem_insert_self a t))).add
          (ih (Finset.Subset.trans (Finset.subset_insert a t) ht))
    exact hsubset (absMinorityAtMostEps N ε) Finset.Subset.rfl
  have hle_one : ∀ n : ℕ, ∑ s ∈ absMinorityAtMostEps N ε, f s n ≤ 1 := by
    intro n
    have hle := OffendedVoterModel.Foundations.Probability.massOf_le_massOf
      (chainPMF q hq0 hq1 s₀ n) (Finset.subset_univ (absMinorityAtMostEps N ε))
    have huniv := OffendedVoterModel.Foundations.Probability.massOf_univ (chainPMF q hq0 hq1 s₀ n)
    unfold OffendedVoterModel.Foundations.Probability.massOf at hle huniv
    simpa [f] using le_trans hle (le_of_eq huniv)
  exact le_of_tendsto htend_sum (Filter.Eventually.of_forall hle_one)

/-- The chain's mass on absorbed $A_N$ states is below the terminal probability. -/
theorem probA_ge_chain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) n)
      (Finset.univ.filter (fun s : State N => s.IsAbsorbed ∧ EventA s)) ≤
    probA N q hq0 hq1 := by
  classical
  unfold probA
  apply Finset.sum_le_sum
  intro s hs
  let f : ℕ → ℝ := fun n => ((chainPMF q hq0 hq1 (State.balancedInit N) n) s).toReal
  have hbdd : BddAbove (f '' Set.univ) := by
    refine ⟨1, ?_⟩
    rintro y ⟨m, -, rfl⟩
    have hle : OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) m) {s} ≤
        OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) m) Finset.univ :=
      OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ (by simp)
    unfold f
    unfold OffendedVoterModel.Foundations.Probability.massOf at hle
    simp at hle
    have huniv := OffendedVoterModel.Foundations.Probability.massOf_univ (chainPMF q hq0 hq1 (State.balancedInit N) m)
    unfold OffendedVoterModel.Foundations.Probability.massOf at huniv
    linarith
  have hmem : f n ∈ f '' Set.univ := ⟨n, Set.mem_univ n, rfl⟩
  change ((chainPMF q hq0 hq1 (State.balancedInit N) n) s).toReal ≤ sSup (f '' Set.univ)
  exact le_csSup hbdd hmem

/-- The chain's mass at an absorbed state is monotone in time. -/
theorem chain_mass_mono_of_absorbed {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hs : s.IsAbsorbed) :
    Monotone (fun n : ℕ => ((chainPMF q hq0 hq1 (State.balancedInit N) n) s).toReal) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  have hmono := OffendedVoterModel.Foundations.Probability.massOf_mono_of_fixed (stepPMF q hq0 hq1)
    ({s} : Finset (State N))
    (by intro a ha; simp at ha; subst a; exact stepPMF_fixed_of_absorbed q hq0 hq1 s hs)
    (State.balancedInit N) n
  unfold OffendedVoterModel.Foundations.Probability.massOf at hmono
  simp at hmono
  simpa [chainPMF] using hmono

/-- The absorbed states split into the three final-event classes. -/
theorem absorbed_finset_partition (N : ℕ) :
    Finset.univ.filter (fun t : State N => t.IsAbsorbed) = absA N ∪ absB N ∪ absC N := by
  ext t
  unfold absA absB absC
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro ht
    rcases absorbed_partition ht with hA | hB | hC
    · exact Or.inl (Or.inl ⟨ht, hA⟩)
    · exact Or.inl (Or.inr ⟨ht, hB⟩)
    · exact Or.inr ⟨ht, hC⟩
  · intro ht
    rcases ht with (⟨htab, _⟩ | ⟨htab, _⟩) | ⟨htab, _⟩ <;> exact htab

/-- Every absorbed disconnected state is either segregation or disconnected consensus. -/
theorem absA_union_absB_eq_absDisconnected (N : ℕ) :
    absA N ∪ absB N = absDisconnected N := by
  classical
  unfold absA absB absDisconnected
  rw [← Finset.filter_or]
  congr 1
  funext s
  by_cases habs : s.IsAbsorbed
  · by_cases hc : s.toSimpleGraph.Connected
    · simp [habs, hc, EventA, EventB]
    · by_cases hz : State.zMin s = 0
      · simp [habs, hc, hz, EventA, EventB]
      · have hz' : ¬ (State.zMin s = 0) := by omega
        have hz0 : 0 < State.zMin s := by omega
        simp [habs, hc, hz', hz0, EventA, EventB]
  · simp [habs, EventA, EventB]

/-- The terminal mass of disconnected graphs is `probA + probB`. -/
theorem probA_add_probB_eq_probDisconnected {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    probA N q hq0 hq1 + probB N q hq0 hq1 = probDisconnected N q hq0 hq1 := by
  classical
  unfold probA probB probDisconnected absDisconnected
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases habs : s.IsAbsorbed
  · by_cases hc : s.toSimpleGraph.Connected
    · simp [habs, hc, EventA, EventB]
    · by_cases hz : State.zMin s = 0
      · simp [habs, hc, hz, EventA, EventB]
      · have hz0 : 0 < State.zMin s := by omega
        have hz' : ¬ (State.zMin s = 0) := by omega
        simp [habs, hc, hz', hz0, EventA, EventB]
  · simp [habs, EventA, EventB]

/-- The mass of an absorbed state at any finite time is at most its terminal mass. -/
theorem chain_mass_le_terminal {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (s : State N) :
    ((chainPMF q hq0 hq1 (State.balancedInit N) n) s).toReal ≤
      terminalStatePMF q hq0 hq1 (State.balancedInit N) s := by
  let f : ℕ → ℝ := fun m => ((chainPMF q hq0 hq1 (State.balancedInit N) m) s).toReal
  have hbdd : BddAbove (f '' Set.univ) := by
    refine ⟨1, ?_⟩
    rintro y ⟨m, -, rfl⟩
    have hle : OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) m) {s} ≤
        OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) m) Finset.univ :=
      OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ (by simp)
    unfold f
    unfold OffendedVoterModel.Foundations.Probability.massOf at hle
    simp at hle
    have huniv := OffendedVoterModel.Foundations.Probability.massOf_univ (chainPMF q hq0 hq1 (State.balancedInit N) m)
    unfold OffendedVoterModel.Foundations.Probability.massOf at huniv
    linarith
  have hmem : f n ∈ f '' Set.univ := ⟨n, Set.mem_univ n, rfl⟩
  change ((chainPMF q hq0 hq1 (State.balancedInit N) n) s).toReal ≤ sSup (f '' Set.univ)
  exact le_csSup hbdd hmem

/-- Monotonicity of the mass at an absorbed state, from an arbitrary start. -/
theorem chain_mass_mono_of_absorbed_from {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : State N) (s : State N) (hs : s.IsAbsorbed) :
    Monotone (fun n : ℕ => ((chainPMF q hq0 hq1 s₀ n) s).toReal) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  have hmono := OffendedVoterModel.Foundations.Probability.massOf_mono_of_fixed (stepPMF q hq0 hq1)
    ({s} : Finset (State N))
    (by intro a ha; simp at ha; subst a; exact stepPMF_fixed_of_absorbed q hq0 hq1 s hs)
    s₀ n
  unfold OffendedVoterModel.Foundations.Probability.massOf at hmono
  simp at hmono
  simpa [chainPMF] using hmono

/-- The mass of a finite set of absorbed states converges to the sum of their terminal
masses. -/
theorem tendsto_massOf_chain_absorbed {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : State N) (ss : Finset (State N)) (hss : ∀ a ∈ ss, a.IsAbsorbed) :
    Filter.Tendsto (fun n : ℕ => OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 s₀ n) ss)
      Filter.atTop (nhds (∑ s ∈ ss, terminalStatePMF q hq0 hq1 s₀ s)) := by
  classical
  let f : State N → ℕ → ℝ := fun s n => ((chainPMF q hq0 hq1 s₀ n) s).toReal
  have hbdd : ∀ s : State N, BddAbove (Set.range (f s)) := by
    intro s
    refine ⟨1, ?_⟩
    rintro y ⟨n, rfl⟩
    have hle : (chainPMF q hq0 hq1 s₀ n s).toReal ≤
        ∑ a, (chainPMF q hq0 hq1 s₀ n a).toReal := by
      have h := OffendedVoterModel.Foundations.Probability.massOf_le_massOf
        (chainPMF q hq0 hq1 s₀ n) (Finset.subset_univ ({s} : Finset (State N)))
      unfold OffendedVoterModel.Foundations.Probability.massOf at h
      simpa [Finset.sum_singleton] using h
    have huniv : (∑ a, (chainPMF q hq0 hq1 s₀ n a).toReal) = 1 := by
      have h := OffendedVoterModel.Foundations.Probability.massOf_univ (chainPMF q hq0 hq1 s₀ n)
      simpa [OffendedVoterModel.Foundations.Probability.massOf] using h
    linarith
  have htend_f : ∀ s : State N, s.IsAbsorbed → Filter.Tendsto (f s) Filter.atTop
      (nhds (terminalStatePMF q hq0 hq1 s₀ s)) := by
    intro s hs
    apply tendsto_atTop_isLUB (chain_mass_mono_of_absorbed_from q hq0 hq1 s₀ s hs)
    simpa [terminalStatePMF, f] using (isLUB_csSup (Set.range_nonempty (f s)) (hbdd s))
  have htend_subset : ∀ (t : Finset (State N)), (∀ a ∈ t, a.IsAbsorbed) →
      Filter.Tendsto (fun n : ℕ => ∑ a ∈ t, f a n) Filter.atTop
        (nhds (∑ a ∈ t, terminalStatePMF q hq0 hq1 s₀ a)) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        have haabs : a.IsAbsorbed := ht a (Finset.mem_insert_self a t)
        have hrest : ∀ b ∈ t, b.IsAbsorbed := by intro b hb; exact ht b (by simp [hb])
        simp only [Finset.sum_insert ha]
        exact (htend_f a haabs).add (ih hrest)
  simpa [OffendedVoterModel.Foundations.Probability.massOf, f] using (htend_subset ss hss)

/-- The finite-time mass of dense disconnected states is below the terminal probability. -/
theorem probDenseDisconnected_ge_chain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε : ℝ) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) n)
      (absDenseDisconnected N ε) ≤
      probDenseDisconnected N q hq0 hq1 ε := by
  classical
  unfold probDenseDisconnected OffendedVoterModel.Foundations.Probability.massOf
  exact Finset.sum_le_sum fun s _ => chain_mass_le_terminal q hq0 hq1 n s

/-- `A_N` and `B_N` are disjoint on absorbed states. -/
theorem absA_disjoint_absB (N : ℕ) : Disjoint (absA N) (absB N) := by
  rw [Finset.disjoint_left]
  intro t htA htB
  have hpos : 0 < State.zMin t := ((by simpa [absA] using htA : t.IsAbsorbed ∧ EventA t).2).2
  have hzero : State.zMin t = 0 := ((by simpa [absB] using htB : t.IsAbsorbed ∧ EventB t).2).2
  unfold State.zMin at hpos hzero
  omega

/-- `A_N ∪ B_N` is disjoint from `C_N`. -/
theorem absAB_disjoint_absC (N : ℕ) : Disjoint (absA N ∪ absB N) (absC N) := by
  rw [Finset.disjoint_left]
  intro t htAB htC
  have hCconn := ((by simpa [absC] using htC : t.IsAbsorbed ∧ EventC t).2).1
  rcases Finset.mem_union.mp htAB with htA | htB
  · have hAconn := ((by simpa [absA] using htA : t.IsAbsorbed ∧ EventA t).2).1
    exact hAconn hCconn
  · have hBconn := ((by simpa [absB] using htB : t.IsAbsorbed ∧ EventB t).2).1
    exact hBconn hCconn

theorem prob_partition {N : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    probA N q hq0.le hq1.le + probB N q hq0.le hq1.le + probC N q hq0.le hq1.le = 1 := by
  let f : (State N) → ℕ → ℝ := fun s n =>
    ((chainPMF q hq0.le hq1.le (State.balancedInit N) n) s).toReal
  have hmono_f : ∀ s : State N, s.IsAbsorbed → Monotone (f s) := by
    intro s hs
    exact chain_mass_mono_of_absorbed q hq0.le hq1.le s hs
  have hbdd_f : ∀ s : State N, BddAbove (Set.range (f s)) := by
    intro s
    refine ⟨1, ?_⟩
    rintro y ⟨n, rfl⟩
    have hle := OffendedVoterModel.Foundations.Probability.massOf_le_massOf
      (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (by simp : ({s} : Finset (State N)) ⊆ Finset.univ)
    unfold OffendedVoterModel.Foundations.Probability.massOf at hle
    simp at hle
    have huniv := OffendedVoterModel.Foundations.Probability.massOf_univ (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
    unfold OffendedVoterModel.Foundations.Probability.massOf at huniv
    linarith
  have htend_f : ∀ s : State N, s.IsAbsorbed →
      Filter.Tendsto (f s) Filter.atTop (nhds (terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s)) := by
    intro s hs
    apply tendsto_atTop_isLUB (hmono_f s hs)
    simpa [terminalStatePMF] using (isLUB_csSup (Set.range_nonempty (f s)) (hbdd_f s))
  have htend_abs : ∀ (ss : Finset (State N)), (∀ a ∈ ss, a.IsAbsorbed) →
      Filter.Tendsto (fun n : ℕ => OffendedVoterModel.Foundations.Probability.massOf
        (chainPMF q hq0.le hq1.le (State.balancedInit N) n) ss) Filter.atTop
        (nhds (∑ s ∈ ss, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s)) := by
    intro ss hss
    have htend_subset : ∀ (t : Finset (State N)), (∀ a ∈ t, a.IsAbsorbed) →
        Filter.Tendsto (fun n : ℕ => ∑ a ∈ t, f a n) Filter.atTop
          (nhds (∑ a ∈ t, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) a)) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
          have haabs : a.IsAbsorbed := ht a (by simp)
          have hrest : ∀ b ∈ t, b.IsAbsorbed := by intro b hb; exact ht b (by simp [hb])
          simp only [Finset.sum_insert ha]
          exact (htend_f a haabs).add (ih hrest)
    simpa [OffendedVoterModel.Foundations.Probability.massOf, f] using (htend_subset ss hss)
  have htendA : Filter.Tendsto (fun n : ℕ => OffendedVoterModel.Foundations.Probability.massOf
      (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absA N)) Filter.atTop
      (nhds (∑ s ∈ absA N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s)) := by
    apply htend_abs
    intro a ha
    exact (by simpa [absA] using ha : a.IsAbsorbed ∧ EventA a).1
  have htendB : Filter.Tendsto (fun n : ℕ => OffendedVoterModel.Foundations.Probability.massOf
      (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absB N)) Filter.atTop
      (nhds (∑ s ∈ absB N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s)) := by
    apply htend_abs
    intro a ha
    exact (by simpa [absB] using ha : a.IsAbsorbed ∧ EventB a).1
  have htendC : Filter.Tendsto (fun n : ℕ => OffendedVoterModel.Foundations.Probability.massOf
      (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absC N)) Filter.atTop
      (nhds (∑ s ∈ absC N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s)) := by
    apply htend_abs
    intro a ha
    exact (by simpa [absC] using ha : a.IsAbsorbed ∧ EventC a).1
  have htot_non : Filter.Tendsto (fun n : ℕ => OffendedVoterModel.Foundations.Probability.massOf
      (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
      (Finset.univ.filter (fun t : State N => t.IsAbsorbed))) Filter.atTop (nhds 1) := by
    have hnon := nonAbsorbed_tendsto_zero q hq0 hq1 (State.balancedInit N)
    have hlim : Filter.Tendsto (fun n : ℕ => 1 -
        OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
          (Finset.univ.filter (fun t : State N => ¬ t.IsAbsorbed))) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub hnon)
    apply hlim.congr'
    filter_upwards with n
    have hs := OffendedVoterModel.Foundations.Probability.massOf_add_compl
      (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (fun t : State N => t.IsAbsorbed)
    linarith
  have hABC_eq : ∀ n : ℕ,
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
        (Finset.univ.filter (fun t : State N => t.IsAbsorbed)) =
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absA N) +
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absB N) +
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absC N) := by
    intro n
    unfold OffendedVoterModel.Foundations.Probability.massOf
    rw [absorbed_finset_partition N, Finset.sum_union (absAB_disjoint_absC N),
      Finset.sum_union (absA_disjoint_absB N)]
  have hABC_tend := (htendA.add htendB).add htendC
  have hABC_one : Filter.Tendsto (fun n : ℕ =>
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absA N) +
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absB N) +
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (absC N))
      Filter.atTop (nhds 1) := by
    apply htot_non.congr'
    exact Filter.Eventually.of_forall hABC_eq
  have heq : (∑ s ∈ absA N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s) +
      (∑ s ∈ absB N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s) +
      (∑ s ∈ absC N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s) = 1 :=
    tendsto_nhds_unique hABC_tend hABC_one
  change (∑ s ∈ absA N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s) +
      (∑ s ∈ absB N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s) +
      (∑ s ∈ absC N, terminalStatePMF q hq0.le hq1.le (State.balancedInit N) s) = 1
  exact heq


/-- The finite-time mass of connected-consensus states is below `probC`. -/
theorem probC_ge_chain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) n) (absC N) ≤
      probC N q hq0 hq1 := by
  classical
  unfold probC absC OffendedVoterModel.Foundations.Probability.massOf
  exact Finset.sum_le_sum fun s _ => chain_mass_le_terminal q hq0 hq1 n s

/-- The absorbed mass splits into disconnected states and connected consensus. -/
theorem massOf_absorbed_split {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) n)
      (Finset.univ.filter (fun s : State N => s.IsAbsorbed)) =
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) n) (absDisconnected N) +
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 (State.balancedInit N) n) (absC N) := by
  classical
  have hset : Finset.univ.filter (fun s : State N => s.IsAbsorbed) =
      absDisconnected N ∪ absC N := by
    rw [absorbed_finset_partition N, absA_union_absB_eq_absDisconnected N]
  have hdisj : Disjoint (absDisconnected N) (absC N) := by
    rw [← absA_union_absB_eq_absDisconnected N]
    exact absAB_disjoint_absC N
  rw [hset]
  unfold OffendedVoterModel.Foundations.Probability.massOf
  rw [Finset.sum_union hdisj]

/-- The terminal disconnected probability is bounded by the finite-time disconnected mass plus
the not-yet-absorbed mass. -/
theorem probDisconnected_le_mass_add_notAbsorbed {N : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) :
    probDisconnected N q hq0.le hq1.le ≤
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
        (absDisconnected N) +
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
        (Finset.univ.filter (fun s : State N => ¬ s.IsAbsorbed)) := by
  classical
  have hAB := probA_add_probB_eq_probDisconnected (N := N) q hq0.le hq1.le
  have hpart := prob_partition (N := N) q hq0 hq1
  have hC := probC_ge_chain (N := N) q hq0.le hq1.le n
  have hsplit := massOf_absorbed_split (N := N) q hq0.le hq1.le n
  have hcompl := OffendedVoterModel.Foundations.Probability.massOf_add_compl
    (chainPMF q hq0.le hq1.le (State.balancedInit N) n) (fun s : State N => s.IsAbsorbed)
  linarith

end OffendedVoterModel.Proof
