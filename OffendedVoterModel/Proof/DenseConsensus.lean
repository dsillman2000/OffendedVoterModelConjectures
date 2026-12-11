module

public import OffendedVoterModel.Proof.Delayed
public import OffendedVoterModel.Proof.Clock
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators ENNReal

public section

namespace OffendedVoterModel.Proof

open OffendedVoterModel.Foundations.Probability OffendedVoterModel.Foundations.FinGraph

/-!
# Theorem 3.4: Dense connected consensus (Section 6.2)

For $\kappa \in (0,1)$, $\delta > 0$, $(1 - q_N) \in O(N^{-\delta})$, and arbitrary initial
opinions `ones : ∀ N, Finset (Fin N)`, the offended voter model reaches connected consensus
with minimum degree at least $\kappa N$ with probability tending to $1$.
-/

/-! ### Section 1: Lower-bounding `probCDense` by the delayed chain -/

/-- `probCDense` is at most $1$. -/
theorem probCDense_le_one {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ones : Finset (Fin N)) (κ : ℝ) :
    probCDense N q hq0 hq1 ones κ ≤ 1 := by
  classical
  let s₀ := State.completeInit N ones
  let f : State N → ℕ → ℝ := fun s n => ((chainPMF q hq0 hq1 s₀ n) s).toReal
  have hmono : ∀ s : State N, s.IsAbsorbed → Monotone (f s) := by
    intro s hs
    refine monotone_nat_of_le_succ ?_
    intro n
    have hm := massOf_mono_of_fixed (stepPMF q hq0 hq1)
      ({s} : Finset (State N))
      (by intro a ha; simp at ha; subst a; exact stepPMF_fixed_of_absorbed q hq0 hq1 s hs)
      s₀ n
    unfold massOf at hm
    simp at hm
    simpa [chainPMF, f] using hm
  have hbdd : ∀ s : State N, BddAbove (Set.range (f s)) := by
    intro s
    refine ⟨1, ?_⟩
    rintro y ⟨n, rfl⟩
    have hle := massOf_le_massOf
      (chainPMF q hq0 hq1 s₀ n) (by simp : ({s} : Finset (State N)) ⊆ Finset.univ)
    unfold massOf at hle
    simp at hle
    have huniv := massOf_univ (chainPMF q hq0 hq1 s₀ n)
    unfold massOf at huniv
    linarith
  have htend : ∀ s ∈ absCDense N κ,
      Filter.Tendsto (f s) Filter.atTop (nhds (terminalStatePMF q hq0 hq1 s₀ s)) := by
    intro s hs
    have habs : s.IsAbsorbed := (by simpa [absCDense] using hs : s.IsAbsorbed ∧ EventCDense κ s).1
    apply tendsto_atTop_isLUB (hmono s habs)
    simpa [terminalStatePMF, f] using (isLUB_csSup (Set.range_nonempty (f s)) (hbdd s))
  have htend_sum : Filter.Tendsto (fun n : ℕ => ∑ s ∈ absCDense N κ, f s n) Filter.atTop
      (nhds (∑ s ∈ absCDense N κ, terminalStatePMF q hq0 hq1 s₀ s)) := by
    have hsubset : ∀ t : Finset (State N), t ⊆ absCDense N κ →
        Filter.Tendsto (fun n : ℕ => ∑ s ∈ t, f s n) Filter.atTop
          (nhds (∑ s ∈ t, terminalStatePMF q hq0 hq1 s₀ s)) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (htend a (ht (Finset.mem_insert_self a t))).add
          (ih (Finset.Subset.trans (Finset.subset_insert a t) ht))
    exact hsubset (absCDense N κ) Finset.Subset.rfl
  have hle_one : ∀ n : ℕ, ∑ s ∈ absCDense N κ, f s n ≤ 1 := by
    intro n
    have hle := massOf_le_massOf (chainPMF q hq0 hq1 s₀ n) (Finset.subset_univ (absCDense N κ))
    have huniv := massOf_univ (chainPMF q hq0 hq1 s₀ n)
    unfold massOf at hle huniv
    simpa [f] using le_trans hle (le_of_eq huniv)
  exact le_of_tendsto htend_sum (Filter.Eventually.of_forall hle_one)

/-- `terminalStatePMF q hq0 hq1 s₀ s` is non-negative. -/
theorem terminalStatePMF_nonneg {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ s : State N) : 0 ≤ terminalStatePMF q hq0 hq1 s₀ s := by
  unfold terminalStatePMF
  exact Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg)

/-- From an absorbed state `s`, `chainPMF` stays at `s` forever. -/
theorem chainPMF_of_absorbed {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s : State N} (hs : s.IsAbsorbed) (n : ℕ) :
    chainPMF q hq0 hq1 s n = PMF.pure s := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (chainPMF q hq0 hq1 s n).bind (stepPMF q hq0 hq1) = PMF.pure s
      rw [ih, PMF.pure_bind]
      exact stepPMF_fixed_of_absorbed q hq0 hq1 s hs

/-- For an absorbed state `s`, `terminalStatePMF q hq0 hq1 s s = 1`. -/
theorem terminalStatePMF_self_of_absorbed {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s : State N} (hs : s.IsAbsorbed) :
    terminalStatePMF q hq0 hq1 s s = 1 := by
  unfold terminalStatePMF
  have hconst : ∀ n : ℕ, ((chainPMF q hq0 hq1 s n) s).toReal = 1 := by
    intro n
    rw [chainPMF_of_absorbed q hq0 hq1 hs n]
    simp [PMF.pure_apply]
  have hrange : (fun n : ℕ => ((chainPMF q hq0 hq1 s n) s).toReal) '' Set.univ = {1} := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩; exact hconst n
    · intro hy; exact ⟨0, by rw [hconst 0, hy]⟩
  rw [hrange, csSup_singleton]

/-- `terminalStatePMF · s` is harmonic for `stepPMF` when `s.IsAbsorbed`. -/
theorem terminalStatePMF_harmonic_stepPMF {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : State N) {s : State N} (hs : s.IsAbsorbed) :
    terminalStatePMF q hq0 hq1 s₀ s =
      expect (stepPMF q hq0 hq1 s₀) (fun u => terminalStatePMF q hq0 hq1 u s) := by
  have htend : ∀ u : State N,
      Filter.Tendsto (fun n : ℕ => ((chainPMF q hq0 hq1 u n) s).toReal)
        Filter.atTop (nhds (terminalStatePMF q hq0 hq1 u s)) := by
    intro u
    have hmono : Monotone (fun n : ℕ => ((chainPMF q hq0 hq1 u n) s).toReal) := by
      refine monotone_nat_of_le_succ ?_
      intro n
      have hm := massOf_mono_of_fixed (stepPMF q hq0 hq1) ({s} : Finset (State N))
        (by intro a ha; simp at ha; subst a; exact stepPMF_fixed_of_absorbed q hq0 hq1 s hs)
        u n
      unfold massOf at hm
      simp at hm
      simpa [chainPMF] using hm
    have hbdd : BddAbove (Set.range (fun n : ℕ => ((chainPMF q hq0 hq1 u n) s).toReal)) := by
      refine ⟨1, ?_⟩
      rintro y ⟨n, rfl⟩
      have hle := massOf_le_massOf (chainPMF q hq0 hq1 u n) (by simp : ({s} : Finset (State N)) ⊆ Finset.univ)
      unfold massOf at hle
      simp at hle
      have huniv := massOf_univ (chainPMF q hq0 hq1 u n)
      unfold massOf at huniv
      linarith
    apply tendsto_atTop_isLUB hmono
    simpa [terminalStatePMF] using (isLUB_csSup (Set.range_nonempty _) hbdd)
  have hL : Filter.Tendsto (fun n : ℕ => ((chainPMF q hq0 hq1 s₀ (n + 1)) s).toReal)
      Filter.atTop (nhds (terminalStatePMF q hq0 hq1 s₀ s)) :=
    (htend s₀).comp (Filter.tendsto_add_atTop_nat 1)
  have hR : Filter.Tendsto (fun n : ℕ =>
      expect (stepPMF q hq0 hq1 s₀) (fun u => ((chainPMF q hq0 hq1 u n) s).toReal))
      Filter.atTop
      (nhds (expect (stepPMF q hq0 hq1 s₀) (fun u => terminalStatePMF q hq0 hq1 u s))) := by
    unfold expect
    have hsub : ∀ t : Finset (State N),
        Filter.Tendsto (fun n : ℕ => ∑ u ∈ t, ((stepPMF q hq0 hq1 s₀ u).toReal *
            ((chainPMF q hq0 hq1 u n) s).toReal)) Filter.atTop
          (nhds (∑ u ∈ t, (stepPMF q hq0 hq1 s₀ u).toReal * terminalStatePMF q hq0 hq1 u s)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          exact (tendsto_const_nhds.mul (htend a)).add ih
    exact hsub Finset.univ
  have heq : ∀ n : ℕ, ((chainPMF q hq0 hq1 s₀ (n + 1)) s).toReal =
      expect (stepPMF q hq0 hq1 s₀) (fun u => ((chainPMF q hq0 hq1 u n) s).toReal) := by
    intro n
    have h1 : chainPMF q hq0 hq1 s₀ (n + 1) =
        (stepPMF q hq0 hq1 s₀).bind (fun u => chainPMF q hq0 hq1 u n) :=
      iterateKernel_succ_left (stepPMF q hq0 hq1) s₀ n
    have h2 : ((chainPMF q hq0 hq1 s₀ (n + 1)) s).toReal =
        massOf (chainPMF q hq0 hq1 s₀ (n + 1)) {s} := by
      unfold massOf; simp
    rw [h2, h1, massOf_bind]
    unfold expect
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold massOf; simp
  exact tendsto_nhds_unique hL (hR.congr (fun n => (heq n).symm))

/-- Expectation under `delayedStep` in terms of `stepPMF` and the current state. -/
theorem expect_delayedStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (f : State N → ℝ) :
    if _h : s.discordantEdges.Nonempty then
      expect (delayedStep q hq0 hq1 s) f =
        ((s.discordantEdges.card : ℝ) / ((State.completeEdges N).card : ℝ)) *
          expect (stepPMF q hq0 hq1 s) f +
        (1 - (s.discordantEdges.card : ℝ) / ((State.completeEdges N).card : ℝ)) * f s
    else
      expect (delayedStep q hq0 hq1 s) f = f s := by
  split_ifs with hdisc
  · have hsub : s.discordantEdges ⊆ State.completeEdges N := by
      intro e he
      have he_edges : e ∈ s.edges := (Finset.mem_filter.mp he).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, s.loopless e he_edges⟩
    have hcomp_ne : (State.completeEdges N).Nonempty := hdisc.mono hsub
    have hcomp_pos : (0 : ℝ) < (State.completeEdges N).card :=
      Nat.cast_pos.mpr hcomp_ne.card_pos
    have hdel : delayedStep q hq0 hq1 s =
        (uniformOfFinset (State.completeEdges N) hcomp_ne).bind (fun e =>
          (outcomePMF q hq0 hq1).bind (fun i => PMF.pure (delayedUpdate s e i))) := by
      simp [delayedStep, hcomp_ne]
    have hstep : stepPMF q hq0 hq1 s =
        (uniformOfFinset s.discordantEdges hdisc).bind (fun e =>
          (outcomePMF q hq0 hq1).bind (fun i =>
            PMF.pure (match i with
              | 0 => s.adoptOne e
              | 1 => s.adoptZero e
              | _ => s.deleteEdge e))) := by
      unfold stepPMF
      split_ifs
      rfl
    rw [hdel, expect_uniformOfFinset_bind, hstep, expect_uniformOfFinset_bind]
    have hsplit := Finset.sum_sdiff hsub (f := fun e =>
      ((State.completeEdges N).card : ℝ)⁻¹ *
        expect ((outcomePMF q hq0 hq1).bind (fun i => PMF.pure (delayedUpdate s e i))) f)
    rw [← hsplit]
    have hpart1 : ∑ e ∈ s.discordantEdges,
        ((State.completeEdges N).card : ℝ)⁻¹ *
          expect ((outcomePMF q hq0 hq1).bind (fun i => PMF.pure (delayedUpdate s e i))) f =
        ((s.discordantEdges.card : ℝ) / ((State.completeEdges N).card : ℝ)) *
          ∑ e ∈ s.discordantEdges,
            (s.discordantEdges.card : ℝ)⁻¹ *
              expect ((outcomePMF q hq0 hq1).bind (fun i =>
                PMF.pure (match i with
                  | 0 => s.adoptOne e
                  | 1 => s.adoptZero e
                  | _ => s.deleteEdge e))) f := by
      have hdisc_pos : (0 : ℝ) < s.discordantEdges.card := Nat.cast_pos.mpr hdisc.card_pos
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hcongr : ∑ e ∈ s.discordantEdges,
          expect ((outcomePMF q hq0 hq1).bind (fun i => PMF.pure (delayedUpdate s e i))) f =
          ∑ e ∈ s.discordantEdges,
            expect ((outcomePMF q hq0 hq1).bind (fun i =>
              PMF.pure (match i with
                | 0 => s.adoptOne e
                | 1 => s.adoptZero e
                | _ => s.deleteEdge e))) f := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he' : e ∈ s.edges ∧ s.isDiscordant e = true := by
          simpa [State.discordantEdges] using he
        congr 2; funext i
        simp [delayedUpdate, he']
        rfl
      rw [hcongr]
      field_simp
    have hpart2 : ∑ e ∈ State.completeEdges N \ s.discordantEdges,
        ((State.completeEdges N).card : ℝ)⁻¹ *
          expect ((outcomePMF q hq0 hq1).bind (fun i => PMF.pure (delayedUpdate s e i))) f =
        (1 - (s.discordantEdges.card : ℝ) / ((State.completeEdges N).card : ℝ)) * f s := by
      have hcongr : ∑ e ∈ State.completeEdges N \ s.discordantEdges,
          ((State.completeEdges N).card : ℝ)⁻¹ *
            expect ((outcomePMF q hq0 hq1).bind (fun i => PMF.pure (delayedUpdate s e i))) f =
          ∑ _e ∈ State.completeEdges N \ s.discordantEdges,
            ((State.completeEdges N).card : ℝ)⁻¹ * f s := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he_not : ¬ (e ∈ s.edges ∧ s.isDiscordant e = true) := by
          have := (Finset.mem_sdiff.mp he).2
          simpa [State.discordantEdges] using this
        have hupd : ∀ i, delayedUpdate s e i = s := fun i => by simp [delayedUpdate, he_not]
        simp only [hupd, expect_bind, expect_pure]
        rw [← Finset.sum_mul]
        have huniv := massOf_univ (outcomePMF q hq0 hq1)
        unfold massOf at huniv
        rw [huniv, one_mul]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub]
      rw [Nat.cast_sub (Finset.card_le_card hsub)]
      field_simp
    rw [hpart1, hpart2, add_comm]
  · unfold delayedStep
    split_ifs with hcomp
    · rw [expect_uniformOfFinset_bind]
      have hupd : ∀ e ∈ State.completeEdges N, ∀ i, delayedUpdate s e i = s := by
        intro e _ i
        have hnot : ¬ (e ∈ s.edges ∧ s.isDiscordant e = true) := by
          intro h
          exact hdisc ⟨e, Finset.mem_filter.mpr h⟩
        simp [delayedUpdate, hnot]
      have hcongr : ∑ e ∈ State.completeEdges N, ((State.completeEdges N).card : ℝ)⁻¹ *
          expect ((outcomePMF q hq0 hq1).bind (fun i => PMF.pure (delayedUpdate s e i))) f =
          ∑ _e ∈ State.completeEdges N, ((State.completeEdges N).card : ℝ)⁻¹ * f s := by
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [hupd e he, expect_bind, expect_pure]
        rw [← Finset.sum_mul]
        have huniv := massOf_univ (outcomePMF q hq0 hq1)
        unfold massOf at huniv
        rw [huniv, one_mul]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hne0 : ((State.completeEdges N).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hcomp.card_pos.ne'
      field_simp
    · exact expect_pure s f

/-- `terminalStatePMF · s` is harmonic for `delayedStep` when `s.IsAbsorbed`. -/
theorem terminalStatePMF_harmonic_delayedStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : State N) {s : State N} (hs : s.IsAbsorbed) :
    terminalStatePMF q hq0 hq1 s₀ s =
      expect (delayedStep q hq0 hq1 s₀) (fun u => terminalStatePMF q hq0 hq1 u s) := by
  have h := expect_delayedStep q hq0 hq1 s₀ (fun u => terminalStatePMF q hq0 hq1 u s)
  split_ifs at h with hdisc
  · rw [h, ← terminalStatePMF_harmonic_stepPMF q hq0 hq1 s₀ hs]
    ring
  · exact h.symm

/-- For absorbed `s`, `terminalStatePMF q hq0 hq1 s₀ s` equals its expectation under `delayedChain`. -/
theorem terminalStatePMF_eq_expect_delayedChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : State N) {s : State N} (hs : s.IsAbsorbed) (n : ℕ) :
    terminalStatePMF q hq0 hq1 s₀ s =
      expect (delayedChain q hq0 hq1 n s₀) (fun u => terminalStatePMF q hq0 hq1 u s) := by
  induction n with
  | zero =>
      change terminalStatePMF q hq0 hq1 s₀ s =
        expect (PMF.pure s₀) (fun u => terminalStatePMF q hq0 hq1 u s)
      rw [expect_pure]
  | succ n ih =>
      have hnext : delayedChain q hq0 hq1 (n + 1) s₀ =
          (delayedChain q hq0 hq1 n s₀).bind (delayedStep q hq0 hq1) := rfl
      rw [hnext, expect_bind]
      have hcongr : ∑ x : State N, (delayedChain q hq0 hq1 n s₀ x).toReal *
            expect (delayedStep q hq0 hq1 x) (fun u => terminalStatePMF q hq0 hq1 u s) =
          ∑ x : State N, (delayedChain q hq0 hq1 n s₀ x).toReal *
            terminalStatePMF q hq0 hq1 x s := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← terminalStatePMF_harmonic_delayedStep q hq0 hq1 x hs]
      rw [hcongr]
      exact ih

/-- `probCDense` is at least the mass of `absCDense N κ` under `delayedChain` at any time `n`. -/
theorem probCDense_ge_delayedChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ones : Finset (Fin N)) (κ : ℝ) (n : ℕ) :
    massOf (delayedChain q hq0 hq1 n (State.completeInit N ones)) (absCDense N κ) ≤
      probCDense N q hq0 hq1 ones κ := by
  classical
  let s₀ := State.completeInit N ones
  let H : State N → ℝ := fun u => ∑ s ∈ absCDense N κ, terminalStatePMF q hq0 hq1 u s
  have hH_eq : probCDense N q hq0 hq1 ones κ =
      expect (delayedChain q hq0 hq1 n s₀) H := by
    unfold probCDense H expect
    calc ∑ s ∈ absCDense N κ, terminalStatePMF q hq0 hq1 s₀ s
        = ∑ s ∈ absCDense N κ, ∑ u : State N,
            (delayedChain q hq0 hq1 n s₀ u).toReal * terminalStatePMF q hq0 hq1 u s := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs_abs : s.IsAbsorbed :=
            (by simpa [absCDense] using hs : s.IsAbsorbed ∧ EventCDense κ s).1
          exact terminalStatePMF_eq_expect_delayedChain q hq0 hq1 s₀ hs_abs n
      _ = ∑ u : State N, ∑ s ∈ absCDense N κ,
            (delayedChain q hq0 hq1 n s₀ u).toReal * terminalStatePMF q hq0 hq1 u s :=
          Finset.sum_comm
      _ = ∑ u : State N, (delayedChain q hq0 hq1 n s₀ u).toReal *
            ∑ s ∈ absCDense N κ, terminalStatePMF q hq0 hq1 u s := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.mul_sum]
  rw [hH_eq]
  have hmass : massOf (delayedChain q hq0 hq1 n s₀) (absCDense N κ) =
      expect (delayedChain q hq0 hq1 n s₀) (fun u => if u ∈ absCDense N κ then 1 else 0) := by
    have h1 := massOf_filter_eq_expect (delayedChain q hq0 hq1 n s₀) (fun u => u ∈ absCDense N κ)
    simpa [Finset.filter_mem_eq_inter] using h1
  rw [hmass]
  apply expect_mono
  intro u
  split_ifs with hu
  · have hu_abs : u.IsAbsorbed :=
      (by simpa [absCDense] using hu : u.IsAbsorbed ∧ EventCDense κ u).1
    have hle : terminalStatePMF q hq0 hq1 u u ≤ H u := by
      unfold H
      refine Finset.single_le_sum (fun s _ => terminalStatePMF_nonneg q hq0 hq1 u s) hu
    linarith [terminalStatePMF_self_of_absorbed q hq0 hq1 hu_abs]
  · exact Finset.sum_nonneg fun s _ => terminalStatePMF_nonneg q hq0 hq1 u s

/-! ### Section 2: Supermartingale decay of `zCount * (N - zCount)` on the dense event -/

/-- Variance-like opinion potential `z * (N - z)`. -/
@[expose] noncomputable def varPot {N : ℕ} (s : State N) : ℝ :=
  (s.zCount : ℝ) * ((N : ℝ) - (s.zCount : ℝ))

theorem varPot_nonneg {N : ℕ} (s : State N) : 0 ≤ varPot s := by
  unfold varPot
  have hz : s.zCount ≤ N := by
    simpa [State.zCount] using (Finset.card_le_univ s.ones)
  have hz' : (s.zCount : ℝ) ≤ N := by exact_mod_cast hz
  have hz0 : (0 : ℝ) ≤ s.zCount := Nat.cast_nonneg _
  nlinarith

theorem varPot_le_quarter {N : ℕ} (s : State N) : varPot s ≤ (N : ℝ) ^ 2 / 4 := by
  unfold varPot
  nlinarith [sq_nonneg (2 * (s.zCount : ℝ) - N)]

theorem varPot_eq_zMin {N : ℕ} (s : State N) :
    varPot s = (s.zMin : ℝ) * ((N : ℝ) - (s.zMin : ℝ)) := by
  unfold varPot State.zMin State.zCount
  have hz : s.ones.card ≤ N := by simpa using Finset.card_le_univ s.ones
  by_cases h : s.ones.card ≤ N - s.ones.card
  · simp [Nat.min_eq_left h]
  · have h2 : N - s.ones.card ≤ s.ones.card := by omega
    simp only [Nat.min_eq_right h2, Nat.cast_sub hz]
    ring

theorem varPot_le_mul_zMin {N : ℕ} (s : State N) :
    varPot s ≤ (N : ℝ) * (s.zMin : ℝ) := by
  rw [varPot_eq_zMin]
  have hz0 : (0 : ℝ) ≤ s.zMin := Nat.cast_nonneg _
  nlinarith

theorem sub_one_le_varPot_of_zMin_pos {N : ℕ} (hN : 2 ≤ N) {s : State N} (hz : 1 ≤ s.zMin) :
    (N : ℝ) - 1 ≤ varPot s := by
  rw [varPot_eq_zMin]
  have hz1 : (1 : ℝ) ≤ s.zMin := by exact_mod_cast hz
  have hz_le : 2 * s.zMin ≤ N := by
    unfold State.zMin
    omega
  have hz_le' : 2 * (s.zMin : ℝ) ≤ N := by exact_mod_cast hz_le
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [mul_nonneg (by linarith : 0 ≤ (s.zMin : ℝ) - 1)
    (by linarith : 0 ≤ (N : ℝ) - (s.zMin : ℝ) - 1)]

/-- Exact one-step expectation of `varPot` under `delayedStep`. -/
theorem expect_delayedStep_varPot {N : ℕ} (hN : 2 ≤ N) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) :
    expect (delayedStep q hq0 hq1 s) varPot =
      varPot s - q * (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) := by
  have h := expect_delayedStep q hq0 hq1 s varPot
  split_ifs at h with hdisc
  · rw [h, State.completeEdges_card N]
    have hstep_exp : expect (stepPMF q hq0 hq1 s) varPot = varPot s - q := by
      have hstep : stepPMF q hq0 hq1 s =
          (uniformOfFinset s.discordantEdges hdisc).bind (fun e =>
            (outcomePMF q hq0 hq1).bind (fun i =>
              PMF.pure (match i with
                | 0 => s.adoptOne e
                | 1 => s.adoptZero e
                | _ => s.deleteEdge e))) := by
        unfold stepPMF; split_ifs; rfl
      rw [hstep, expect_uniformOfFinset_bind]
      have hcongr : ∑ e ∈ s.discordantEdges, (s.discordantEdges.card : ℝ)⁻¹ *
          expect ((outcomePMF q hq0 hq1).bind (fun i =>
            PMF.pure (match i with
              | 0 => s.adoptOne e
              | 1 => s.adoptZero e
              | _ => s.deleteEdge e))) varPot =
          ∑ _e ∈ s.discordantEdges, (s.discordantEdges.card : ℝ)⁻¹ * (varPot s - q) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he_disc : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
        have hint := zCount_interior_of_discordant s he_disc
        have hz1 : (s.adoptOne e).zCount = s.zCount + 1 := State.zCount_adoptOne s he_disc
        have hz0 : (s.adoptZero e).zCount = s.zCount - 1 := State.zCount_adoptZero s he_disc
        have hzd : (s.deleteEdge e).zCount = s.zCount := rfl
        rw [expect_bind]
        simp only [expect_pure, Fin.sum_univ_three]
        rw [outcomePMF_zero, outcomePMF_one, outcomePMF_two]
        have hcast1 : ((s.adoptOne e).zCount : ℝ) = (s.zCount : ℝ) + 1 := by
          rw [hz1]; push_cast; ring
        have hcast0 : ((s.adoptZero e).zCount : ℝ) = (s.zCount : ℝ) - 1 := by
          rw [hz0, Nat.cast_sub (by omega)]; push_cast; ring
        have hcastd : ((s.deleteEdge e).zCount : ℝ) = (s.zCount : ℝ) := by rw [hzd]
        have hv1 : varPot (s.adoptOne e) = varPot s + ((N : ℝ) - 2 * s.zCount - 1) := by
          unfold varPot; rw [hcast1]; ring
        have hv0 : varPot (s.adoptZero e) = varPot s - ((N : ℝ) - 2 * s.zCount + 1) := by
          unfold varPot; rw [hcast0]; ring
        have hvd : varPot (s.deleteEdge e) = varPot s := by
          unfold varPot; rw [hcastd]
        change (s.discordantEdges.card : ℝ)⁻¹ *
            ((q / 2) * varPot (s.adoptOne e) + (q / 2) * varPot (s.adoptZero e) +
              (1 - q) * varPot (s.deleteEdge e)) =
          (s.discordantEdges.card : ℝ)⁻¹ * (varPot s - q)
        rw [hv1, hv0, hvd]
        ring
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hne0 : (s.discordantEdges.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hdisc.card_pos.ne'
      field_simp
    rw [hstep_exp]
    have hch : 0 < (Nat.choose N 2 : ℝ) := by
      have : 0 < Nat.choose N 2 := Nat.choose_pos hN
      exact_mod_cast this
    field_simp
    ring
  · have hcard : s.discordantEdges.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hdisc)
    rw [h, hcard]
    simp

/-- Dense-degree predicate on an edge set: every vertex has degree at least `κ' * N`. -/
@[expose] def goodEdges (κ' : ℝ) (N : ℕ) (E : Finset (Sym2 (Fin N))) : Prop :=
  ∀ v : Fin N, κ' * (N : ℝ) ≤ (degIn N v E : ℝ)

theorem goodEdges_mono {κ' : ℝ} {N : ℕ} {E₁ E₂ : Finset (Sym2 (Fin N))}
    (hsub : E₁ ⊆ E₂) (hgood : goodEdges κ' N E₁) : goodEdges κ' N E₂ := by
  intro v
  exact (hgood v).trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub))

theorem minDegree_ge_of_goodEdges {κ' : ℝ} {N : ℕ} (hN : 1 ≤ N) {s : State N}
    {E : Finset (Sym2 (Fin N))} (hsub : E ⊆ s.edges) (hgood : goodEdges κ' N E) :
    κ' * (N : ℝ) ≤ (s.minDegree : ℝ) := by
  have hgood_s := goodEdges_mono hsub hgood
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨v, hv⟩ := s.toSimpleGraph.exists_minimal_degree_vertex
  have hmin : s.minDegree = s.toSimpleGraph.degree v := hv
  rw [hmin, toSimpleGraph_degree_eq]
  exact hgood_s v

/-- Conditional one-step contraction of `varPot` when `E ⊆ s.edges` satisfies `goodEdges κ' N E`. -/
theorem expect_delayedStep_varPot_le_of_goodEdges {N : ℕ} (hN : 2 ≤ N)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {κ' : ℝ} (hκ' : 1 / 2 < κ') {s : State N} {E : Finset (Sym2 (Fin N))}
    (hsub : E ⊆ s.edges) (hgood : goodEdges κ' N E) :
    expect (delayedStep q hq0 hq1 s) varPot ≤
      (1 - 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2) * varPot s := by
  rw [expect_delayedStep_varPot hN q hq0 hq1 s]
  have hmin : κ' * (N : ℝ) ≤ (s.minDegree : ℝ) :=
    minDegree_ge_of_goodEdges (by omega) hsub hgood
  have hz_le : 2 * s.zMin ≤ N := by unfold State.zMin; omega
  have hz_le' : (s.zMin : ℝ) ≤ (N : ℝ) / 2 := by
    have : 2 * (s.zMin : ℝ) ≤ N := by exact_mod_cast hz_le
    linarith
  have hdiff : (κ' - 1 / 2) * (N : ℝ) ≤ ((s.minDegree - s.zMin : ℕ) : ℝ) := by
    by_cases hle : s.zMin ≤ s.minDegree
    · rw [Nat.cast_sub hle]
      linarith
    · have : (s.minDegree : ℝ) < (s.zMin : ℝ) := by exact_mod_cast Nat.lt_of_not_le hle
      linarith
  have hdisc_ge : (s.zMin : ℝ) * ((κ' - 1 / 2) * (N : ℝ)) ≤ (s.discordantEdges.card : ℝ) := by
    have h1 : (s.zMin : ℝ) * ((s.minDegree - s.zMin : ℕ) : ℝ) ≤ (s.discordantEdges.card : ℝ) := by
      exact_mod_cast State.discordantEdges_card_ge_zMin_mul_minDegree s
    exact (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)).trans h1
  have hvar_ge : varPot s * (κ' - 1 / 2) ≤ (s.discordantEdges.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (varPot_le_mul_zMin s) (by linarith : 0 ≤ κ' - 1 / 2)
    have h2 : (N : ℝ) * (s.zMin : ℝ) * (κ' - 1 / 2) = (s.zMin : ℝ) * ((κ' - 1 / 2) * (N : ℝ)) := by
      ring
    linarith
  have hch_pos : (0 : ℝ) < Nat.choose N 2 := by
    exact_mod_cast Nat.choose_pos hN
  have hch_le : (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have h1 : Nat.choose N 2 * 2 ≤ N * N := by
      rw [Nat.choose_two_right]
      exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1))
    have h2 : (Nat.choose N 2 : ℝ) * 2 ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast h1
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdiv : 2 * (κ' - 1 / 2) * varPot s / (N : ℝ) ^ 2 ≤
      (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) := by
    calc 2 * (κ' - 1 / 2) * varPot s / (N : ℝ) ^ 2
        = (varPot s * (κ' - 1 / 2)) / ((N : ℝ) ^ 2 / 2) := by ring
      _ ≤ (s.discordantEdges.card : ℝ) / ((N : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_right hvar_ge (by positivity)
      _ ≤ (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hch_pos hch_le
  have hqdiv : 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 * varPot s ≤
      q * (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) := by
    calc 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 * varPot s
        = q * (2 * (κ' - 1 / 2) * varPot s / (N : ℝ) ^ 2) := by ring
      _ ≤ q * ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv hq0
      _ = q * (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) := by ring
  linarith

/-- Potential on the coupled chain: `varPot s` on the dense event `goodEdges κ' N E`, else `0`. -/
@[expose] noncomputable def denseVarPot (κ' : ℝ) (N : ℕ)
    (x : State N × Finset (Sym2 (Fin N))) : ℝ :=
  by classical exact if goodEdges κ' N x.2 then varPot x.1 else 0

theorem denseVarPot_nonneg (κ' : ℝ) (N : ℕ) (x : State N × Finset (Sym2 (Fin N))) :
    0 ≤ denseVarPot κ' N x := by
  classical
  unfold denseVarPot
  split_ifs
  · exact varPot_nonneg x.1
  · exact le_rfl

/-- One-step supermartingale inequality for `denseVarPot` under `coupledDelayedStep`. -/
theorem expect_coupledDelayedStep_denseVarPot_le {N : ℕ} (hN : 2 ≤ N)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {κ' : ℝ} (hκ' : 1 / 2 < κ')
    {x : State N × Finset (Sym2 (Fin N))} (hx : x.2 ⊆ x.1.edges) :
    expect (coupledDelayedStep q hq0 hq1 x) (denseVarPot κ' N) ≤
      (1 - 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2) * denseVarPot κ' N x := by
  classical
  by_cases hgood : goodEdges κ' N x.2
  · have hle1 : expect (coupledDelayedStep q hq0 hq1 x) (denseVarPot κ' N) ≤
        expect (coupledDelayedStep q hq0 hq1 x) (fun y => varPot y.1) := by
      apply expect_mono
      intro y
      unfold denseVarPot
      split_ifs
      · exact le_rfl
      · exact varPot_nonneg y.1
    have hmap : expect (coupledDelayedStep q hq0 hq1 x) (fun y => varPot y.1) =
        expect (delayedStep q hq0 hq1 x.1) varPot := by
      rw [← coupledDelayedStep_map_fst q hq0 hq1 x]
      unfold PMF.map
      rw [expect_bind]
      unfold expect
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact (expect_pure y.1 varPot).symm
    have hle2 := expect_delayedStep_varPot_le_of_goodEdges hN q hq0 hq1 hκ' hx hgood
    have hdx : denseVarPot κ' N x = varPot x.1 := by unfold denseVarPot; simp [hgood]
    rw [hdx]
    exact hle1.trans (hmap ▸ hle2)
  · have hzero : ∀ y ∈ (coupledDelayedStep q hq0 hq1 x).support, denseVarPot κ' N y = 0 := by
      intro y hy
      have hsub : y.2 ⊆ x.2 := by
        unfold coupledDelayedStep at hy
        split_ifs at hy with hcomp
        · simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨e, _, i, _, rfl⟩ := hy
          split_ifs
          · exact Finset.erase_subset _ _
          · exact le_rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact le_rfl
      have hnot : ¬ goodEdges κ' N y.2 := fun hg => hgood (goodEdges_mono hsub hg)
      unfold denseVarPot
      simp [hnot]
    have hexp : expect (coupledDelayedStep q hq0 hq1 x) (denseVarPot κ' N) = 0 := by
      unfold expect
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ (coupledDelayedStep q hq0 hq1 x).support
      · simp [hzero y hy]
      · have : coupledDelayedStep q hq0 hq1 x y = 0 := by
          simpa [PMF.mem_support_iff] using hy
        simp [this]
    have hdx : denseVarPot κ' N x = 0 := by unfold denseVarPot; simp [hgood]
    rw [hexp, hdx, mul_zero]

/-- Multi-step expectation decay of `denseVarPot` along `coupledDelayedChain`. -/
theorem expect_coupledDelayedChain_denseVarPot_le {N : ℕ} (hN : 2 ≤ N)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {κ' : ℝ} (hκ' : 1 / 2 < κ') (hκ'1 : κ' < 1)
    (x₀ : State N × Finset (Sym2 (Fin N))) (hx₀ : x₀.2 ⊆ x₀.1.edges) (n : ℕ) :
    expect (coupledDelayedChain q hq0 hq1 n x₀) (denseVarPot κ' N) ≤
      (1 - 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2) ^ n * ((N : ℝ) ^ 2 / 4) := by
  set r : ℝ := 1 - 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 with hr
  have hr0 : 0 ≤ r := by
    rw [hr]
    have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hnum : 2 * q * (κ' - 1 / 2) ≤ 1 := by nlinarith
    have hdiv : 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 ≤ 1 / 4 := by
      calc 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
    linarith
  induction n with
  | zero =>
      change expect (PMF.pure x₀) (denseVarPot κ' N) ≤ r ^ 0 * ((N : ℝ) ^ 2 / 4)
      rw [expect_pure, pow_zero, one_mul]
      unfold denseVarPot
      split_ifs
      · exact varPot_le_quarter x₀.1
      · positivity
  | succ n ih =>
      have hnext : coupledDelayedChain q hq0 hq1 (n + 1) x₀ =
          (coupledDelayedChain q hq0 hq1 n x₀).bind (coupledDelayedStep q hq0 hq1) := rfl
      rw [hnext, expect_bind]
      have hpoint : ∑ x : State N × Finset (Sym2 (Fin N)),
            (coupledDelayedChain q hq0 hq1 n x₀ x).toReal *
              expect (coupledDelayedStep q hq0 hq1 x) (denseVarPot κ' N) ≤
          ∑ x : State N × Finset (Sym2 (Fin N)),
            (coupledDelayedChain q hq0 hq1 n x₀ x).toReal * (r * denseVarPot κ' N x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ (coupledDelayedChain q hq0 hq1 n x₀).support
        · have hsub := deletionGraph_subset_state q hq0 hq1 n x₀ hx₀ hx
          exact mul_le_mul_of_nonneg_left
            (expect_coupledDelayedStep_denseVarPot_le hN q hq0 hq1 hκ' hsub)
            ENNReal.toReal_nonneg
        · have : coupledDelayedChain q hq0 hq1 n x₀ x = 0 := by
            simpa [PMF.mem_support_iff] using hx
          simp [this]
      refine hpoint.trans ?_
      have hsum : ∑ x : State N × Finset (Sym2 (Fin N)),
            (coupledDelayedChain q hq0 hq1 n x₀ x).toReal * (r * denseVarPot κ' N x) =
          r * expect (coupledDelayedChain q hq0 hq1 n x₀) (denseVarPot κ' N) := by
        unfold expect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum, pow_succ']
      calc r * expect (coupledDelayedChain q hq0 hq1 n x₀) (denseVarPot κ' N)
          ≤ r * (r ^ n * ((N : ℝ) ^ 2 / 4)) := mul_le_mul_of_nonneg_left ih hr0
        _ = (r * r ^ n) * ((N : ℝ) ^ 2 / 4) := by ring

open scoped Classical in
/-- Markov bound: on the dense event `goodEdges κ' N E`, the probability of non-absorption
(`1 ≤ zMin`) at time `n` decays exponentially in `n / N^2`. -/
theorem massOf_goodEdges_and_zMin_pos_le {N : ℕ} (hN : 2 ≤ N)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {κ' : ℝ} (hκ' : 1 / 2 < κ') (hκ'1 : κ' < 1)
    (x₀ : State N × Finset (Sym2 (Fin N))) (hx₀ : x₀.2 ⊆ x₀.1.edges) (n : ℕ) :
    massOf (coupledDelayedChain q hq0 hq1 n x₀)
        (Finset.univ.filter (fun x => goodEdges κ' N x.2 ∧ 1 ≤ x.1.zMin)) ≤
      ((N : ℝ) ^ 2 / (4 * ((N : ℝ) - 1))) *
        Real.exp (- (n : ℝ) * (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2)) := by
  classical
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsub : Finset.univ.filter (fun x : State N × Finset (Sym2 (Fin N)) =>
        goodEdges κ' N x.2 ∧ 1 ≤ x.1.zMin) ⊆
      Finset.univ.filter (fun x : State N × Finset (Sym2 (Fin N)) =>
        (N : ℝ) - 1 ≤ denseVarPot κ' N x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    unfold denseVarPot
    simp only [hx.1, ↓reduceIte]
    exact sub_one_le_varPot_of_zMin_pos hN hx.2
  refine (massOf_le_massOf _ hsub).trans ?_
  refine (massOf_ge_le_expect_div (coupledDelayedChain q hq0 hq1 n x₀)
    (denseVarPot κ' N) ((N : ℝ) - 1) (denseVarPot_nonneg κ' N) hN1).trans ?_
  have hexp := expect_coupledDelayedChain_denseVarPot_le hN q hq0 hq1 hκ' hκ'1 x₀ hx₀ n
  have h1 : 1 - 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 ≤
      Real.exp (- (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2)) := by
    linarith [Real.add_one_le_exp (- (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2))]
  have hbase_nonneg : 0 ≤ 1 - 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 := by
    have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hnum : 2 * q * (κ' - 1 / 2) ≤ 1 := by nlinarith
    have hdiv : 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 ≤ 1 / 4 := by
      calc 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
    linarith
  have hpow : (1 - 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2) ^ n ≤
      Real.exp (- (n : ℝ) * (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2)) := by
    calc (1 - 2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2) ^ n
        ≤ (Real.exp (- (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2))) ^ n :=
          pow_le_pow_left₀ hbase_nonneg h1 n
      _ = Real.exp ((n : ℝ) * (- (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2))) :=
          (Real.exp_nat_mul _ n).symm
      _ = Real.exp (- (n : ℝ) * (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2)) := by ring_nf
  have hexp2 : expect (coupledDelayedChain q hq0 hq1 n x₀) (denseVarPot κ' N) ≤
      Real.exp (- (n : ℝ) * (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2)) * ((N : ℝ) ^ 2 / 4) :=
    hexp.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  calc expect (coupledDelayedChain q hq0 hq1 n x₀) (denseVarPot κ' N) / ((N : ℝ) - 1)
      ≤ (Real.exp (- (n : ℝ) * (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2)) * ((N : ℝ) ^ 2 / 4)) /
          ((N : ℝ) - 1) := div_le_div_of_nonneg_right hexp2 hN1.le
    _ = ((N : ℝ) ^ 2 / (4 * ((N : ℝ) - 1))) *
          Real.exp (- (n : ℝ) * (2 * q * (κ' - 1 / 2) / (N : ℝ) ^ 2)) := by field_simp

/-! ### Section 3: Theorem 3.4 -/

/-- Zero minority count implies absorption (no discordant edges can exist). -/
theorem isAbsorbed_of_zMin_eq_zero {N : ℕ} {s : State N} (hz : s.zMin = 0) :
    s.IsAbsorbed := by
  unfold State.IsAbsorbed State.discordantEdges
  rw [Finset.filter_eq_empty_iff]
  intro e _
  induction e using Sym2.ind with
  | _ u v =>
      simp only [State.isDiscordant_mk]
      unfold State.zMin at hz
      rcases Nat.min_eq_zero_iff.mp hz with h0 | hN
      · have hemp : s.ones = ∅ := Finset.card_eq_zero.mp h0
        simp [hemp]
      · have huniv : s.ones = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hle : s.ones.card ≤ N :=
            (Finset.card_le_univ s.ones).trans_eq (Finset.card_fin N)
          rw [Fintype.card_fin]
          omega
        simp [huniv]

open scoped Classical in
/-- On `goodEdges κ' N E` with `E ⊆ s.edges`, `κ ≤ κ'`, `1/2 < κ'`, and `s.zMin = 0`,
the state `s` lies in `absCDense N κ`. -/
theorem mem_absCDense_of_goodEdges_of_zMin_zero {N : ℕ} (hN : 1 ≤ N)
    {κ κ' : ℝ} (hκκ' : κ ≤ κ') (hκ' : 1 / 2 < κ')
    {s : State N} {E : Finset (Sym2 (Fin N))} (hsub : E ⊆ s.edges)
    (hgood : goodEdges κ' N E) (hz : s.zMin = 0) :
    s ∈ absCDense N κ := by
  simp only [absCDense, Finset.mem_filter, Finset.mem_univ, true_and]
  have habs : s.IsAbsorbed := isAbsorbed_of_zMin_eq_zero hz
  have hgood_s := goodEdges_mono hsub hgood
  have hconn : s.toSimpleGraph.Connected := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    apply connected_of_card_lt_two_mul_degree
    intro v
    have hv := hgood_s v
    rw [← toSimpleGraph_degree_eq] at hv
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlt : (N : ℝ) < 2 * (s.toSimpleGraph.degree v : ℝ) := by nlinarith
    rw [Fintype.card_fin]
    exact_mod_cast hlt
  have hmin : κ * (N : ℝ) ≤ (s.minDegree : ℝ) := by
    have h1 := minDegree_ge_of_goodEdges hN hsub hgood
    have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  exact ⟨habs, ⟨⟨hconn, hz⟩, hmin⟩⟩

/-- When `q = 1`, `deletionGraphStep` is the identity (`PMF.pure`). -/
theorem deletionGraphStep_one {N : ℕ} (hq0 : (0 : ℝ) ≤ 1) (hq1 : (1 : ℝ) ≤ 1)
    (E : Finset (Sym2 (Fin N))) :
    deletionGraphStep 1 hq0 hq1 E = PMF.pure E := by
  classical
  unfold deletionGraphStep
  split_ifs with hcomp
  · ext E'
    simp only [PMF.bind_apply, PMF.pure_apply]
    have h2 : outcomePMF 1 hq0 hq1 (2 : Fin 3) = 0 := by
      unfold outcomePMF
      simp only [PMF.ofFintype_apply, Fin.reduceEq, ↓reduceIte]
      exact ENNReal.coe_eq_zero.mpr (Subtype.ext (by norm_num))
    have hsum01 : outcomePMF 1 hq0 hq1 (0 : Fin 3) + outcomePMF 1 hq0 hq1 (1 : Fin 3) = 1 := by
      have htot := (outcomePMF 1 hq0 hq1).tsum_coe
      rw [tsum_fintype (L := SummationFilter.unconditional _), Fin.sum_univ_three] at htot
      simpa [h2] using htot
    have hinner : ∀ e : Sym2 (Fin N),
        (∑' i : Fin 3, outcomePMF 1 hq0 hq1 i *
          (if E' = (if i = 2 then E.erase e else E) then (1 : ENNReal) else 0)) =
        (if E' = E then 1 else 0) := by
      intro e
      rw [tsum_fintype (L := SummationFilter.unconditional _), Fin.sum_univ_three]
      simp only [h2, zero_mul, add_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      by_cases hE : E' = E <;> simp [hE, hsum01]
    have houter : ∀ e : Sym2 (Fin N),
        uniformOfFinset (State.completeEdges N) hcomp e *
          (∑' i : Fin 3, outcomePMF 1 hq0 hq1 i *
            (if E' = (if i = 2 then E.erase e else E) then (1 : ENNReal) else 0)) =
        uniformOfFinset (State.completeEdges N) hcomp e * (if E' = E then 1 else 0) :=
      fun e => congrArg _ (hinner e)
    rw [tsum_fintype (L := SummationFilter.unconditional _)]
    trans (∑ b : Sym2 (Fin N),
      uniformOfFinset (State.completeEdges N) hcomp b * (if E' = E then 1 else 0))
    · convert (Finset.sum_congr rfl fun e _ => houter e)
    · have htot := (uniformOfFinset (State.completeEdges N) hcomp).tsum_coe
      rw [tsum_fintype (L := SummationFilter.unconditional _)] at htot
      rw [← Finset.sum_mul, htot, one_mul]
      convert rfl
  · rfl

/-- When `q = 1`, `deletionGraphChain` stays at `E₀` forever. -/
theorem deletionGraphChain_one {N : ℕ} (hq0 : (0 : ℝ) ≤ 1) (hq1 : (1 : ℝ) ≤ 1)
    (n : ℕ) (E₀ : Finset (Sym2 (Fin N))) :
    deletionGraphChain 1 hq0 hq1 n E₀ = PMF.pure E₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (deletionGraphChain 1 hq0 hq1 n E₀).bind (deletionGraphStep 1 hq0 hq1) = PMF.pure E₀
      rw [ih, PMF.pure_bind]
      exact deletionGraphStep_one hq0 hq1 E₀

/-- **Theorem 3.4 (Dense connected consensus).**
For $\kappa \in (0, 1)$, $\delta > 0$, $(1 - q_N) \in O(N^{-\delta})$, and arbitrary initial
opinion sets `ones : ∀ N, Finset (Fin N)`, with high probability the final graph is connected
and has minimum degree at least $\kappa N$. -/
theorem theorem_3_4 (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (q : ℕ → ℝ) (hq0 : ∀ N, 0 ≤ q N) (hq1 : ∀ N, q N ≤ 1)
    (hq_asymp : Asymptotics.IsBigO Filter.atTop (fun N : ℕ => 1 - q N)
      (fun N : ℕ => (N : ℝ) ^ (-δ)))
    (ones : ∀ N : ℕ, Finset (Fin N)) :
    Filter.Tendsto (fun N : ℕ => probCDense N (q N) (hq0 N) (hq1 N) (ones N) κ)
      Filter.atTop (nhds 1) := by
  classical
  set κ' : ℝ := max κ (2 / 3) with hκ'_def
  have hκκ' : κ ≤ κ' := le_max_left _ _
  have hκ'half : 1 / 2 < κ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hκ'1 : κ' < 1 := max_lt hκ1 (by norm_num)
  have hκ'0 : 0 < κ' := by linarith
  set c : ℝ := κ' - 1 / 2 with hc_def
  have hc0 : 0 < c := by linarith
  set ε' : ℝ := (1 - κ') / 2 with hε'_def
  have hε'0 : 0 < ε' := by linarith
  have hκ'ε' : κ' + ε' < 1 := by linarith
  set n : ℕ → ℕ := fun N => ⌈(2 / c) * (N : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊ with hn_def
  -- 1. Extract O(N^(-δ)) bound and show q N ≥ 1/2 eventually
  obtain ⟨C, hC_bound⟩ := hq_asymp.bound
  set C' : ℝ := max C 1 with hC'_def
  have hC'0 : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq_upper : ∀ᶠ N : ℕ in Filter.atTop, 1 - q N ≤ C' * (N : ℝ) ^ (-δ) := by
    filter_upwards [hC_bound, Filter.eventually_ge_atTop 1] with N hN hN1
    have h1 : 0 ≤ 1 - q N := by linarith [hq1 N]
    have h2 : 0 ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2)
  have hpow_zero : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hq_half : ∀ᶠ N : ℕ in Filter.atTop, 1 / 2 ≤ q N := by
    have hsmall : ∀ᶠ N : ℕ in Filter.atTop, C' * (N : ℝ) ^ (-δ) < 1 / 2 :=
      (hpow_zero.const_mul C').eventually (by
        rw [mul_zero]
        exact gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hq_upper, hsmall] with N h1 h2
    linarith
  -- 2. Show n N ≤ horizon κ' ε' q N whenever q N < 1, eventually
  set L' : ℝ := Real.log (1 / (κ' + ε')) with hL'_def
  have hL'0 : 0 < L' := by
    rw [hL'_def, one_div, Real.log_inv, neg_pos]
    exact Real.log_neg (by linarith) hκ'ε'
  have hlog_o : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ δ)
      Filter.atTop (nhds 0) := by
    have hpow2 : Filter.Tendsto (fun N : ℕ => (2 / δ) * (N : ℝ) ^ (-(δ / 2)))
        Filter.atTop (nhds 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 / δ)
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow2 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      exact div_nonneg (Real.log_nonneg hN1) (Real.rpow_nonneg (by linarith) _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hpow_pos : 0 < (N : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hNpos _
      have hlog_pow : Real.log ((N : ℝ) ^ (δ / 2)) ≤ (N : ℝ) ^ (δ / 2) := by
        linarith [Real.log_le_sub_one_of_pos hpow_pos]
      rw [Real.log_rpow hNpos] at hlog_pow
      have hlog_le : Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := by
        calc Real.log (N : ℝ) = (2 / δ) * ((δ / 2) * Real.log (N : ℝ)) := by field_simp
          _ ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      calc Real.log (N : ℝ) / (N : ℝ) ^ δ
          ≤ ((2 / δ) * (N : ℝ) ^ (δ / 2)) / (N : ℝ) ^ δ :=
            div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hNpos.le _)
        _ = (2 / δ) * ((N : ℝ) ^ (δ / 2) * ((N : ℝ) ^ δ)⁻¹) := by ring
        _ = (2 / δ) * (N : ℝ) ^ (-(δ / 2)) := by
            rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
            ring_nf
  have hhorizon_ev : ∀ᶠ N : ℕ in Filter.atTop,
      q N < 1 → n N ≤ horizon κ' ε' q N := by
    have hratio : ∀ᶠ N : ℕ in Filter.atTop,
        Real.log (N : ℝ) / (N : ℝ) ^ δ < (L' / (2 * C')) / (4 / c) :=
      hlog_o.eventually (gt_mem_nhds (by positivity))
    have hNpow : ∀ᶠ N : ℕ in Filter.atTop,
        1 ≤ (L' / (4 * C')) * (N : ℝ) ^ δ * (N : ℝ) ^ 2 := by
      have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (2 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
      have h1 : ∀ᶠ N : ℕ in Filter.atTop, 4 * C' / L' ≤ (N : ℝ) ^ 2 := by
        filter_upwards [htend.eventually (Filter.eventually_ge_atTop (4 * C' / L'))] with N hN
        simpa [Real.rpow_two] using hN
      have htendδ : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
      have h2 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ (N : ℝ) ^ δ :=
        htendδ.eventually (Filter.eventually_ge_atTop 1)
      filter_upwards [h1, h2] with N hN1 hN2
      have : 1 ≤ (L' / (4 * C')) * (N : ℝ) ^ 2 := by
        rw [← div_le_iff₀' (by positivity)]
        simpa [div_div, mul_comm] using hN1
      nlinarith
    filter_upwards [hq_upper, hratio, hNpow, Filter.eventually_ge_atTop 2]
      with N hqN hrat hNp hN2 hq_lt1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNδpos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
    have hr_pos : 0 < 1 - q N := by linarith
    have hinv_le : (N : ℝ) ^ δ / C' ≤ 1 / (1 - q N) := by
      have h1 : (1 - q N) * (N : ℝ) ^ δ ≤ C' := by
        calc (1 - q N) * (N : ℝ) ^ δ ≤ (C' * (N : ℝ) ^ (-δ)) * (N : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_right hqN hNδpos.le
          _ = C' * ((N : ℝ) ^ (-δ) * (N : ℝ) ^ δ) := by ring
          _ = C' * 1 := by rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
          _ = C' := mul_one C'
      rw [div_le_div_iff₀ hC'0 hr_pos, one_mul]
      linarith
    have hlog_le : (2 / c) * (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤
        (L' / (4 * C')) * (N : ℝ) ^ δ * (N : ℝ) ^ 2 := by
      have h1 : Real.log (N : ℝ) ≤ ((L' / (2 * C')) / (4 / c)) * (N : ℝ) ^ δ := by
        exact (div_lt_iff₀ hNδpos).mp hrat |>.le
      calc (2 / c) * (N : ℝ) ^ 2 * Real.log (N : ℝ)
          ≤ (2 / c) * (N : ℝ) ^ 2 * (((L' / (2 * C')) / (4 / c)) * (N : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (L' / (4 * C')) * (N : ℝ) ^ δ * (N : ℝ) ^ 2 := by field_simp
    have hn_le : (n N : ℝ) ≤ L' / (2 * (1 - q N)) * (N : ℝ) ^ 2 := by
      have hceil : (n N : ℝ) < (2 / c) * (N : ℝ) ^ 2 * Real.log (N : ℝ) + 1 := by
        rw [hn_def]
        exact Nat.ceil_lt_add_one (by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          positivity)
      have h2 : (L' / (2 * C')) * (N : ℝ) ^ δ * (N : ℝ) ^ 2 ≤
          L' / (2 * (1 - q N)) * (N : ℝ) ^ 2 := by
        have : L' / (2 * C') * (N : ℝ) ^ δ = L' / 2 * ((N : ℝ) ^ δ / C') := by ring
        have : L' / (2 * (1 - q N)) = L' / 2 * (1 / (1 - q N)) := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ L' / 2 * (N : ℝ) ^ 2)]
      have hhalf : (L' / (4 * C')) * (N : ℝ) ^ δ * (N : ℝ) ^ 2 + 1 ≤
          (L' / (2 * C')) * (N : ℝ) ^ δ * (N : ℝ) ^ 2 := by
        have : (L' / (2 * C')) * (N : ℝ) ^ δ * (N : ℝ) ^ 2 =
            2 * ((L' / (4 * C')) * (N : ℝ) ^ δ * (N : ℝ) ^ 2) := by ring
        linarith
      linarith
    unfold horizon
    exact Nat.le_floor hn_le
  -- 3. Lower bound on deletion graph mass of goodEdges κ' N at time n N
  -- Use deletionGraph_min_degree_uniform with a dummy q' < 1 (or handle q N < 1 vs q N = 1)
  have hdel_unif : ∃ l : ℝ, 0 < l ∧ ∀ᶠ N : ℕ in Filter.atTop,
      1 - (N : ℝ) * Real.exp (l * (1 - ε' * N / 2)) ≤
        massOf (deletionGraphChain (q N) (hq0 N) (hq1 N) (n N) (State.completeEdges N))
          (Finset.univ.filter (goodEdges κ' N)) := by
    let q' : ℕ → ℝ := fun N => if q N < 1 then q N else 0
    have hq'0 : ∀ N, 0 ≤ q' N := fun N => by dsimp [q']; split_ifs; exacts [hq0 N, le_rfl]
    have hq'1 : ∀ N, q' N < 1 := fun N => by dsimp [q']; split_ifs with h; exacts [h, zero_lt_one]
    obtain ⟨l, hl0, hev⟩ := deletionGraph_min_degree_uniform κ' ε' hκ'0 hε'0 hκ'ε' q' hq'0 hq'1
    refine ⟨l, hl0, ?_⟩
    filter_upwards [hev, hhorizon_ev, Filter.eventually_ge_atTop (⌈1 / (1 - κ')⌉₊ + 1)]
      with N hN hhor hNκ
    by_cases hq_lt1 : q N < 1
    · have hhor' : n N ≤ horizon κ' ε' q' N := by
        simpa [horizon, q', hq_lt1] using hhor hq_lt1
      have hres := hN (n N) hhor'
      have hres' : 1 - (N : ℝ) * Real.exp (l * (1 - ε' * N / 2)) ≤
          massOf (deletionGraphChain (q N) (hq0 N) (hq1 N) (n N) (State.completeEdges N))
            (Finset.univ.filter (fun E => ∀ v : Fin N, κ' * N ≤ (degIn N v E : ℝ))) := by
        simpa [q', hq_lt1] using hres
      refine hres'.trans_eq ?_
      congr 1
      ext E
      simp [goodEdges]
    · have hq_eq1 : q N = 1 := le_antisymm (hq1 N) (not_lt.mp hq_lt1)
      have hchain : deletionGraphChain (q N) (hq0 N) (hq1 N) (n N) (State.completeEdges N) =
          PMF.pure (State.completeEdges N) := by
        simp only [hq_eq1]
        exact deletionGraphChain_one _ _ (n N) (State.completeEdges N)
      rw [hchain]
      have hN1 : 1 ≤ N := by omega
      have hgood_comp : State.completeEdges N ∈ Finset.univ.filter (goodEdges κ' N) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro v
        have hdeg : degIn N v (State.completeEdges N) = N - 1 := by
          change degIn N v (State.completeInit N (ones N)).edges = N - 1
          rw [← toSimpleGraph_degree_eq (State.completeInit N (ones N)) v,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : (State.completeInit N (ones N)).toSimpleGraph.neighborFinset v =
              Finset.univ.erase v := by
            ext w
            rw [SimpleGraph.mem_neighborFinset]
            simp [State.completeInit, State.completeEdges, State.toSimpleGraph, ne_comm]
          rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
        rw [hdeg, Nat.cast_sub hN1, Nat.cast_one]
        have h1 : 1 / (1 - κ') ≤ (N : ℝ) := by
          have : (⌈1 / (1 - κ')⌉₊ : ℝ) ≤ N := by
            have : ⌈1 / (1 - κ')⌉₊ ≤ N := by omega
            exact_mod_cast this
          exact (Nat.le_ceil _).trans this
        have h2 : 1 ≤ (1 - κ') * (N : ℝ) := by
          rwa [div_le_iff₀' (by linarith : 0 < 1 - κ')] at h1
        linarith
      have hmass1 : massOf (PMF.pure (State.completeEdges N))
          (Finset.univ.filter (goodEdges κ' N)) = 1 := by
        unfold massOf
        rw [Finset.sum_eq_single_of_mem _ hgood_comp]
        · simp [PMF.pure_apply]
        · intro b _ hb
          simp [PMF.pure_apply, hb]
      rw [hmass1]
      have hnonneg : 0 ≤ (N : ℝ) * Real.exp (l * (1 - ε' * N / 2)) := by positivity
      linarith
  -- 4. Combine with Markov bound and squeeze to 1
  obtain ⟨l, hl0, hdel_ev⟩ := hdel_unif
  have hdel_tend : Filter.Tendsto (fun N : ℕ =>
      massOf (deletionGraphChain (q N) (hq0 N) (hq1 N) (n N) (State.completeEdges N))
        (Finset.univ.filter (goodEdges κ' N))) Filter.atTop (nhds 1) := by
    set d : ℝ := l * ε' / 2 with hd
    have hd0 : 0 < d := by positivity
    have hx : Filter.Tendsto (fun N : ℕ => d * (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hd0 tendsto_natCast_atTop_atTop
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx).const_mul
      (Real.exp l / d)
    rw [mul_zero] at h1
    have herr : Filter.Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (l * (1 - ε' * N / 2)))
        Filter.atTop (nhds 0) := by
      refine h1.congr (fun N => ?_)
      simp only [Function.comp, pow_one]
      rw [show l * (1 - ε' * (N : ℝ) / 2) = l + -(d * N) by rw [hd]; ring, Real.exp_add]
      field_simp
    have hlow : Filter.Tendsto
        (fun N : ℕ => 1 - (N : ℝ) * Real.exp (l * (1 - ε' * N / 2))) Filter.atTop (nhds 1) := by
      simpa using herr.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hdel_ev ?_
    exact Filter.Eventually.of_forall fun N => by
      have h := massOf_le_massOf
        (deletionGraphChain (q N) (hq0 N) (hq1 N) (n N) (State.completeEdges N))
        (Finset.subset_univ (Finset.univ.filter (goodEdges κ' N)))
      rwa [massOf_univ] at h
  have hmarkov_ev : ∀ᶠ N : ℕ in Filter.atTop,
      massOf (coupledDelayedChain (q N) (hq0 N) (hq1 N) (n N)
          (State.completeInit N (ones N), State.completeEdges N))
        (Finset.univ.filter (fun x => goodEdges κ' N x.2 ∧ 1 ≤ x.1.zMin)) ≤
      1 / (4 * ((N : ℝ) - 1)) := by
    filter_upwards [hq_half, Filter.eventually_ge_atTop 2] with N hqN hN2
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have hm := massOf_goodEdges_and_zMin_pos_le hN2 (q N) (hq0 N) (hq1 N)
      hκ'half hκ'1 (State.completeInit N (ones N), State.completeEdges N) le_rfl (n N)
    refine hm.trans ?_
    have hn_ge : (2 / c) * (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤ (n N : ℝ) := by
      rw [hn_def]
      exact Nat.le_ceil _
    have hexp_arg : 2 * Real.log (N : ℝ) ≤
        (n N : ℝ) * (2 * q N * (κ' - 1 / 2) / (N : ℝ) ^ 2) := by
      have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have h1 : (2 / c) * (N : ℝ) ^ 2 * Real.log (N : ℝ) * (c / (N : ℝ) ^ 2) =
          2 * Real.log (N : ℝ) := by field_simp
      have h2 : c / (N : ℝ) ^ 2 ≤ 2 * q N * (κ' - 1 / 2) / (N : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [← hc_def]
        nlinarith
      calc 2 * Real.log (N : ℝ)
          = (2 / c) * (N : ℝ) ^ 2 * Real.log (N : ℝ) * (c / (N : ℝ) ^ 2) := h1.symm
        _ ≤ (n N : ℝ) * (c / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hn_ge (by positivity)
        _ ≤ (n N : ℝ) * (2 * q N * (κ' - 1 / 2) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have hexp_le : Real.exp (- (n N : ℝ) * (2 * q N * (κ' - 1 / 2) / (N : ℝ) ^ 2)) ≤
        1 / (N : ℝ) ^ 2 := by
      have h1 : Real.exp (- (n N : ℝ) * (2 * q N * (κ' - 1 / 2) / (N : ℝ) ^ 2)) ≤
          Real.exp (- (2 * Real.log (N : ℝ))) := by
        apply Real.exp_le_exp.2
        linarith
      refine h1.trans_eq ?_
      rw [Real.exp_neg, show (2 : ℝ) * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hNpos, one_div]
    calc ((N : ℝ) ^ 2 / (4 * ((N : ℝ) - 1))) *
          Real.exp (- (n N : ℝ) * (2 * q N * (κ' - 1 / 2) / (N : ℝ) ^ 2))
        ≤ ((N : ℝ) ^ 2 / (4 * ((N : ℝ) - 1))) * (1 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 / (4 * ((N : ℝ) - 1)) := by field_simp
  have hinv_zero : Filter.Tendsto (fun N : ℕ => 1 / (4 * ((N : ℝ) - 1))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => 4 * ((N : ℝ) - 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop h1
  have hlow_prob : Filter.Tendsto (fun N : ℕ =>
      massOf (deletionGraphChain (q N) (hq0 N) (hq1 N) (n N) (State.completeEdges N))
        (Finset.univ.filter (goodEdges κ' N)) - 1 / (4 * ((N : ℝ) - 1)))
      Filter.atTop (nhds 1) := by
    simpa using hdel_tend.sub hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_prob tendsto_const_nhds ?_ ?_
  · filter_upwards [hmarkov_ev, Filter.eventually_ge_atTop 1] with N hmarkov hN1
    set x₀ : State N × Finset (Sym2 (Fin N)) :=
      (State.completeInit N (ones N), State.completeEdges N) with hx₀
    set C := coupledDelayedChain (q N) (hq0 N) (hq1 N) (n N) x₀ with hC
    have h1 : massOf (deletionGraphChain (q N) (hq0 N) (hq1 N) (n N) (State.completeEdges N))
          (Finset.univ.filter (goodEdges κ' N)) =
        massOf C (Finset.univ.filter (fun x : State N × Finset (Sym2 (Fin N)) =>
          goodEdges κ' N x.2)) := by
      have hm := (deletionGraph_chain_marginal (q N) (hq0 N) (hq1 N) (n N) x₀).symm
      rw [hm, massOf_map_filter]
    have hsplit : massOf C (Finset.univ.filter (fun x => goodEdges κ' N x.2)) =
        massOf C (Finset.univ.filter (fun x => goodEdges κ' N x.2 ∧ x.1.zMin = 0)) +
        massOf C (Finset.univ.filter (fun x => goodEdges κ' N x.2 ∧ 1 ≤ x.1.zMin)) := by
      unfold massOf
      rw [← Finset.sum_union]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hz : x.1.zMin = 0
        · simp [hz]
        · have hz1 : 1 ≤ x.1.zMin := Nat.pos_of_ne_zero hz
          simp [hz, hz1]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        omega
    have hgood_sub : massOf C (Finset.univ.filter (fun x => goodEdges κ' N x.2 ∧ x.1.zMin = 0)) ≤
        massOf (delayedChain (q N) (hq0 N) (hq1 N) (n N) (State.completeInit N (ones N)))
          (absCDense N κ) := by
      have hm := (delayedChain_marginal (q N) (hq0 N) (hq1 N) (n N) x₀).symm
      rw [hm]
      have habs_eq : absCDense N κ =
          Finset.univ.filter (fun s : State N => s ∈ absCDense N κ) := by
        ext s; simp
      rw [habs_eq, massOf_map_filter]
      apply massOf_filter_mono_support
      intro x hx ⟨hgood, hz0⟩
      have hsub := deletionGraph_subset_state (q N) (hq0 N) (hq1 N) (n N) x₀ le_rfl hx
      exact mem_absCDense_of_goodEdges_of_zMin_zero hN1 hκκ' hκ'half hsub hgood hz0
    have hprob := probCDense_ge_delayedChain (q N) (hq0 N) (hq1 N) (ones N) κ (n N)
    linarith
  · exact Filter.Eventually.of_forall fun N => probCDense_le_one (q N) (hq0 N) (hq1 N) (ones N) κ

end OffendedVoterModel.Proof
