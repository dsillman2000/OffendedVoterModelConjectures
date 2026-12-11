module

public import OffendedVoterModel.Proof.Delayed
public import OffendedVoterModel.Proof.EpochCut
public import OffendedVoterModel.Proof.DenseConsensus

open scoped BigOperators ENNReal Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

open OffendedVoterModel.Foundations.Probability OffendedVoterModel.Foundations.FinGraph

/-!
# Exponential-moment bounds for arbitrary edge subsets in the deletion graph

This file generalizes the exponential-moment bound for the dynamical deletion graph
from vertex degrees (`Delayed.lean`) to arbitrary edge subsets `F ⊆ State.completeEdges N`,
and derives the min-degree and cut-connectivity tails at the near-boundary exit horizon
`⌈N²/8⌉₊`.
-/

/-! ### Part 1: General exponential moment -/

theorem card_inter_erase {N : ℕ} (E F : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) :
    ((E.erase e) ∩ F).card = (E ∩ F).card - (if e ∈ E ∩ F then 1 else 0) := by
  rw [Finset.erase_inter]
  split_ifs with h
  · exact Finset.card_erase_of_mem h
  · rw [Finset.erase_eq_of_notMem h, Nat.sub_zero]

theorem card_inter_erase_cast {N : ℕ} (E F : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) :
    (((E.erase e) ∩ F).card : ℝ) = ((E ∩ F).card : ℝ) - (if e ∈ E ∩ F then 1 else 0) := by
  rw [card_inter_erase]
  split_ifs with h
  · rw [Nat.cast_sub (Finset.card_pos.mpr ⟨e, h⟩), Nat.cast_one]
  · simp

theorem sum_ite_mem_inter {N : ℕ} (E F : Finset (Sym2 (Fin N)))
    (hF : F ⊆ State.completeEdges N) (c : ℝ) :
    ∑ e ∈ State.completeEdges N, (if e ∈ E ∩ F then c else 0) = ((E ∩ F).card : ℝ) * c := by
  rw [Finset.sum_ite_mem]
  have hsub : State.completeEdges N ∩ (E ∩ F) = E ∩ F := by
    apply Finset.inter_eq_right.mpr
    intro e he
    exact hF (Finset.mem_inter.mp he).2
  rw [hsub, Finset.sum_const, nsmul_eq_mul]

/-- Exponential moment of the surviving edge count in `F` after one deletion step. -/
theorem deletionGraphStep_expect_exp_card_inter {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hN : (State.completeEdges N).Nonempty)
    (F : Finset (Sym2 (Fin N))) (hF : F ⊆ State.completeEdges N)
    (E : Finset (Sym2 (Fin N))) (l : ℝ) :
    expect (deletionGraphStep q hq0 hq1 E)
        (fun E' => Real.exp (-(l * ((E' ∩ F).card : ℝ)))) =
      Real.exp (-(l * ((E ∩ F).card : ℝ))) *
        (1 + (1 - q) * ((E ∩ F).card : ℝ) * (Real.exp l - 1) /
          ((State.completeEdges N).card : ℝ)) := by
  rw [deletionGraphStep_expect q hq0 hq1 hN]
  set S := State.completeEdges N
  have hM : (0 : ℝ) < S.card := by exact_mod_cast hN.card_pos
  set d : ℝ := ((E ∩ F).card : ℝ)
  have hterm : ∀ e ∈ S, (S.card : ℝ)⁻¹ * (q * Real.exp (-(l * d)) +
      (1 - q) * Real.exp (-(l * (((E.erase e) ∩ F).card : ℝ)))) =
      (S.card : ℝ)⁻¹ * Real.exp (-(l * d)) * (1 + (1 - q) * (Real.exp l - 1) *
        (if e ∈ E ∩ F then 1 else 0)) := by
    intro e _
    rw [card_inter_erase_cast]
    split_ifs with h
    · have : -(l * (d - 1)) = -(l * d) + l := by ring
      rw [this, Real.exp_add]
      ring
    · simp only [sub_zero]
      ring
  rw [Finset.sum_congr rfl hterm]
  have hsum : ∑ e ∈ S, (S.card : ℝ)⁻¹ * Real.exp (-(l * d)) * (1 + (1 - q) * (Real.exp l - 1) *
        (if e ∈ E ∩ F then 1 else 0)) =
      (S.card : ℝ)⁻¹ * Real.exp (-(l * d)) * (S.card + (1 - q) * (Real.exp l - 1) * d) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Finset.mul_sum, sum_ite_mem_inter E F hF 1]
    ring
  rw [hsum]
  field_simp

/-- One-step bound on the exponential moment of `|E' ∩ F|`. -/
theorem deletionGraphStep_expect_exp_card_inter_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hN : (State.completeEdges N).Nonempty)
    (F : Finset (Sym2 (Fin N))) (hF : F ⊆ State.completeEdges N)
    (E : Finset (Sym2 (Fin N))) (l : ℝ) :
    expect (deletionGraphStep q hq0 hq1 E)
        (fun E' => Real.exp (-(l * ((E' ∩ F).card : ℝ)))) ≤
      Real.exp (-((l - (1 - q) * (Real.exp l - 1) /
        ((State.completeEdges N).card : ℝ)) * ((E ∩ F).card : ℝ))) := by
  rw [deletionGraphStep_expect_exp_card_inter q hq0 hq1 hN F hF]
  set x : ℝ := (1 - q) * ((E ∩ F).card : ℝ) * (Real.exp l - 1) /
    ((State.completeEdges N).card : ℝ) with hx
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc Real.exp (-(l * ((E ∩ F).card : ℝ))) * (1 + x)
      ≤ Real.exp (-(l * ((E ∩ F).card : ℝ))) * Real.exp x :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add, hx]
        congr 1
        ring

/-- Geometric decay of the exponential moment of the surviving count in `F`. -/
theorem deletionGraphChain_expect_exp_card_inter_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hN : (State.completeEdges N).Nonempty)
    (F : Finset (Sym2 (Fin N))) (hF : F ⊆ State.completeEdges N)
    (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hc : (1 - q) * (1 + Λ) / ((State.completeEdges N).card : ℝ) ≤ 1)
    (n : ℕ) (E : Finset (Sym2 (Fin N))) :
    ∀ l : ℝ, 0 ≤ l → l ≤ Λ →
      expect (deletionGraphChain q hq0 hq1 n E)
        (fun E' => Real.exp (-(l * ((E' ∩ F).card : ℝ)))) ≤
        Real.exp (-(l * ((1 - (1 - q) * (1 + Λ) / ((State.completeEdges N).card : ℝ)) ^ n *
          ((E ∩ F).card : ℝ)))) := by
  set M : ℝ := ((State.completeEdges N).card : ℝ) with hMdef
  have hM : 0 < M := by rw [hMdef]; exact_mod_cast hN.card_pos
  set c : ℝ := (1 - q) * (1 + Λ) / M with hcdef
  have hq' : 0 ≤ 1 - q := by linarith
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hd0 : ∀ E' : Finset (Sym2 (Fin N)), (0 : ℝ) ≤ ((E' ∩ F).card : ℝ) :=
    fun _ => Nat.cast_nonneg _
  have hpow : ∀ k : ℕ, 0 ≤ (1 - c) ^ k := fun k => pow_nonneg (by linarith) k
  induction n with
  | zero =>
      intro l _ _
      simp [deletionGraphChain, iterateKernel, expect_pure]
  | succ n ih =>
      intro l hl0 hlΛ
      have hbind : deletionGraphChain q hq0 hq1 (n + 1) E =
          (deletionGraphChain q hq0 hq1 n E).bind (deletionGraphStep q hq0 hq1) := rfl
      rw [hbind, expect_bind]
      set l' : ℝ := l - (1 - q) * (Real.exp l - 1) / M with hl'
      have hl1 : |l| ≤ 1 := by rw [abs_of_nonneg hl0]; linarith
      have hexp := abs_le.mp (Real.abs_exp_sub_one_sub_id_le hl1)
      have hexp1 : Real.exp l - 1 ≤ l * (1 + Λ) := by nlinarith [hexp.2]
      have hexp0 : 0 ≤ Real.exp l - 1 := by linarith [Real.add_one_le_exp l]
      have ha : (1 - q) * (Real.exp l - 1) / M ≤ c * l := by
        rw [hcdef, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hM.le
        have := mul_le_mul_of_nonneg_left hexp1 hq'
        nlinarith
      have ha0 : 0 ≤ (1 - q) * (Real.exp l - 1) / M := by positivity
      have hl'ge : l * (1 - c) ≤ l' := by rw [hl']; nlinarith
      have hl'0 : 0 ≤ l' := le_trans (mul_nonneg hl0 (by linarith)) hl'ge
      have hl'le : l' ≤ Λ := by rw [hl']; linarith
      have hstep : ∀ x : Finset (Sym2 (Fin N)),
          expect (deletionGraphStep q hq0 hq1 x)
            (fun E' => Real.exp (-(l * ((E' ∩ F).card : ℝ)))) ≤
            Real.exp (-(l' * ((x ∩ F).card : ℝ))) :=
        fun x => deletionGraphStep_expect_exp_card_inter_le q hq0 hq1 hN F hF x l
      calc ∑ x, ((deletionGraphChain q hq0 hq1 n E) x).toReal *
            expect (deletionGraphStep q hq0 hq1 x)
              (fun E' => Real.exp (-(l * ((E' ∩ F).card : ℝ))))
          ≤ ∑ x, ((deletionGraphChain q hq0 hq1 n E) x).toReal *
            Real.exp (-(l' * ((x ∩ F).card : ℝ))) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hstep x) ENNReal.toReal_nonneg
        _ = expect (deletionGraphChain q hq0 hq1 n E)
              (fun E' => Real.exp (-(l' * ((E' ∩ F).card : ℝ)))) := rfl
        _ ≤ Real.exp (-(l' * ((1 - c) ^ n * ((E ∩ F).card : ℝ)))) := ih l' hl'0 hl'le
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          apply neg_le_neg
          have h1 := mul_le_mul_of_nonneg_right hl'ge
            (mul_nonneg (hpow n) (hd0 E))
          calc l * ((1 - c) ^ (n + 1) * ((E ∩ F).card : ℝ))
              = l * (1 - c) * ((1 - c) ^ n * ((E ∩ F).card : ℝ)) := by ring
            _ ≤ _ := h1

/-! ### Part 2: Markov tail for an arbitrary edge subset -/

/-- Markov tail for the surviving count in `F`. -/
theorem deletionGraph_card_inter_tail {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN : (State.completeEdges N).Nonempty) (F : Finset (Sym2 (Fin N)))
    (hF : F ⊆ State.completeEdges N) (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hc : (1 - q) * (1 + Λ) / ((State.completeEdges N).card : ℝ) ≤ 1)
    (n : ℕ) (E : Finset (Sym2 (Fin N))) {l m : ℝ} (hl0 : 0 ≤ l) (hlΛ : l ≤ Λ) :
    massOf (deletionGraphChain q hq0 hq1 n E)
        (Finset.univ.filter (fun E' : Finset (Sym2 (Fin N)) =>
          ((E' ∩ F).card : ℝ) < m)) ≤
      Real.exp (l * m - l * ((1 - (1 - q) * (1 + Λ) /
        ((State.completeEdges N).card : ℝ)) ^ n * ((E ∩ F).card : ℝ))) := by
  refine (massOf_lt_le_exp_mul_expect (deletionGraphChain q hq0 hq1 n E)
    (fun E' => ((E' ∩ F).card : ℝ)) m l hl0).trans ?_
  have h1 := deletionGraphChain_expect_exp_card_inter_le q hq0 hq1 hN F hF Λ hΛ0 hΛ1 hc n E l hl0 hlΛ
  calc Real.exp (l * m) * expect (deletionGraphChain q hq0 hq1 n E)
        (fun E' => Real.exp (-(l * ((E' ∩ F).card : ℝ))))
      ≤ Real.exp (l * m) * Real.exp (-(l * ((1 - (1 - q) * (1 + Λ) /
          ((State.completeEdges N).card : ℝ)) ^ n * ((E ∩ F).card : ℝ)))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1

/-! ### Part 3: Min-degree and connectivity tails at the exit horizon -/

/-- The near-boundary exit horizon. -/
@[expose] noncomputable def exitHorizon (N : ℕ) : ℕ := ⌈(N : ℝ) ^ 2 / 8⌉₊

/-- Retention lower bound at the exit horizon for any `0 ≤ Λ ≤ 1`. -/
theorem retention_exitHorizon_of_le_one {N : ℕ} (hN : 8 ≤ N) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) :
    (1 / 4 : ℝ) ≤ (1 - (1 - q) * (1 + Λ) / (Nat.choose N 2 : ℝ)) ^ exitHorizon N := by
  have hN_real : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hchoose_eq : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have hchoose_pos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    rw [hchoose_eq]; nlinarith
  set c : ℝ := (1 - q) * (1 + Λ) / (Nat.choose N 2 : ℝ) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hT_lt : (exitHorizon N : ℝ) < (N : ℝ) ^ 2 / 8 + 1 := by
    exact Nat.ceil_lt_add_one (by positivity)
  have hT_ge1 : (1 : ℝ) ≤ (exitHorizon N : ℝ) := by
    have : (1 : ℕ) ≤ exitHorizon N := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro h0
      have hle : (N : ℝ) ^ 2 / 8 ≤ (exitHorizon N : ℝ) := Nat.le_ceil _
      rw [h0, Nat.cast_zero] at hle
      nlinarith
    exact_mod_cast this
  have hc_le : c ≤ 4 / ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [hcdef, hchoose_eq, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by nlinarith)
    nlinarith
  have hcT : (exitHorizon N : ℝ) * c ≤ 3 / 4 := by
    calc (exitHorizon N : ℝ) * c
        ≤ ((N : ℝ) ^ 2 / 8 + 1) * (4 / ((N : ℝ) * ((N : ℝ) - 1))) := by
          exact mul_le_mul hT_lt.le hc_le hc0 (by positivity)
      _ = ((N : ℝ) ^ 2 / 2 + 4) / ((N : ℝ) * ((N : ℝ) - 1)) := by ring
      _ ≤ 3 / 4 := by
          rw [div_le_iff₀ (by nlinarith)]
          nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hbern : 1 + (exitHorizon N : ℝ) * (-c) ≤ (1 + (-c)) ^ exitHorizon N :=
    one_add_mul_le_pow (by linarith) (exitHorizon N)
  have h1 : (1 - c) ^ exitHorizon N = (1 + (-c)) ^ exitHorizon N := by ring
  rw [h1]
  linarith

/-- Retention lower bound at the exit horizon. -/
theorem retention_exitHorizon {N : ℕ} (hN : 8 ≤ N) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 / 4 : ℝ) ≤ (1 - (1 - q) * (1 + (1 / 2 : ℝ)) / (Nat.choose N 2 : ℝ)) ^ exitHorizon N :=
  retention_exitHorizon_of_le_one hN q hq0 hq1 (by norm_num) (by norm_num)

/-- **Min-degree tail from `GoodGraph`.** If `s₀` is good at density ≥ ε, then the
deletion graph at the exit horizon has min degree ≥ (ε/32)N outside probability `N e^{-εN/32}`. -/
theorem deletionGraph_minDegree_tail_of_goodGraph {N : ℕ} {q γ γt ε : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 8 ≤ N) (hε : 0 < ε) (hγ : γ + γt ≤ 1 / 4)
    {s₀ : State N} (hgood : GoodGraph N γ γt s₀) (hεp : ε ≤ edgeDensity N s₀) :
    massOf (deletionGraphChain q hq0 hq1 (exitHorizon N) s₀.edges)
      (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
        ¬ goodEdges (ε / 32) N E)) ≤ (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
  have hN_real : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hne : (State.completeEdges N).Nonempty := completeEdges_nonempty (by omega)
  have hcard : ((State.completeEdges N).card : ℝ) = (Nat.choose N 2 : ℝ) := by
    rw [State.completeEdges_card]
  have hp0 : 0 < edgeDensity N s₀ := lt_of_lt_of_le hε hεp
  have hγ0 : 0 ≤ γ := by
    have hnorm := hgood.2
    have h0 : (0 : ℝ) ≤ ‖adjMatrix s₀ - edgeDensity N s₀ • (Matrix.of fun _ _ => (1 : ℝ))‖ :=
      norm_nonneg _
    have hmul : 0 ≤ γ * edgeDensity N s₀ * (N : ℝ) := le_trans h0 hnorm
    have hpN : 0 < edgeDensity N s₀ * (N : ℝ) := by positivity
    nlinarith
  have hγt : γt ≤ 1 / 4 := by linarith
  have hc : (1 - q) * (1 + (1 / 2 : ℝ)) / ((State.completeEdges N).card : ℝ) ≤ 1 := by
    rw [hcard, Nat.cast_choose_two, div_le_iff₀ (by nlinarith)]
    nlinarith
  have hret := retention_exitHorizon hN q hq0 hq1
  rw [← hcard] at hret
  set P := deletionGraphChain q hq0 hq1 (exitHorizon N) s₀.edges
  have hbadv : ∀ v : Fin N, massOf P
      (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
        (degIn N v E : ℝ) < ε / 32 * (N : ℝ))) ≤ Real.exp (-(ε * (N : ℝ) / 32)) := by
    intro v
    have hdeg_eq : ∀ E : Finset (Sym2 (Fin N)),
        degIn N v E = (E ∩ State.incidentEdges N v).card := by
      intro E
      unfold degIn
      rw [Finset.filter_mem_eq_inter]
    have hfilt : Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          (degIn N v E : ℝ) < ε / 32 * (N : ℝ)) =
        Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ((E ∩ State.incidentEdges N v).card : ℝ) < ε / 32 * (N : ℝ)) := by
      ext E; simp [hdeg_eq]
    rw [hfilt]
    refine (deletionGraph_card_inter_tail q hq0 hq1 hne (State.incidentEdges N v)
      (State.incidentEdges_subset N v) (1 / 2) (by norm_num) (by norm_num) hc
      (exitHorizon N) s₀.edges (l := 1 / 2) (m := ε / 32 * (N : ℝ))
      (by norm_num) (le_refl _)).trans ?_
    apply Real.exp_le_exp.2
    have hdeg_s0 : ε * (N : ℝ) / 2 ≤ ((s₀.edges ∩ State.incidentEdges N v).card : ℝ) := by
      rw [← hdeg_eq, ← toSimpleGraph_degree_eq]
      have hv := (abs_le.mp (hgood.1 v)).1
      have h1 : edgeDensity N s₀ * ((N : ℝ) - 1) - γt * edgeDensity N s₀ * (N : ℝ) ≤
          (s₀.toSimpleGraph.degree v : ℝ) := by linarith
      have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 - γt * (N : ℝ) := by nlinarith
      nlinarith
    have hprod : (1 / 4 : ℝ) * (ε * (N : ℝ) / 2) ≤
        (1 - (1 - q) * (1 + (1 / 2 : ℝ)) / ((State.completeEdges N).card : ℝ)) ^ exitHorizon N *
          ((s₀.edges ∩ State.incidentEdges N v).card : ℝ) :=
      mul_le_mul hret hdeg_s0 (by positivity) (le_trans (by norm_num) hret)
    nlinarith
  have hnot : Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) => ¬ goodEdges (ε / 32) N E) =
      Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
        ∃ v ∈ (Finset.univ : Finset (Fin N)), (degIn N v E : ℝ) < ε / 32 * (N : ℝ)) := by
    ext E
    simp [goodEdges]
  rw [hnot]
  refine (massOf_exists_le P (Finset.univ : Finset (Fin N))
    (fun v E => (degIn N v E : ℝ) < ε / 32 * (N : ℝ))).trans ?_
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin N))) => hbadv v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at hsum
  exact hsum

/-- Union-bound sum over all small nonempty vertex subsets. -/
theorem sum_exp_neg_mul_card_le {N : ℕ} (_hN : 8 ≤ N) {θ : ℝ} (_hθ : 0 < θ)
    (hNθ : (N : ℝ) * Real.exp (-θ * (N : ℝ)) ≤ 1 / 2) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
        (fun S => S.Nonempty ∧ 2 * S.card ≤ N),
      Real.exp (-θ * (N : ℝ) * (S.card : ℝ))) ≤ 2 * (N : ℝ) * Real.exp (-θ * (N : ℝ)) := by
  set x : ℝ := Real.exp (-θ * (N : ℝ)) with hxdef
  have hx0 : 0 ≤ x := Real.exp_nonneg _
  have hNx0 : 0 ≤ (N : ℝ) * x := mul_nonneg (Nat.cast_nonneg N) hx0
  have hterm : ∀ S : Finset (Fin N), Real.exp (-θ * (N : ℝ) * (S.card : ℝ)) = x ^ S.card := by
    intro S
    rw [hxdef, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hsub : (Finset.univ : Finset (Finset (Fin N))).filter
      (fun S => S.Nonempty ∧ 2 * S.card ≤ N) ⊆
      (Finset.Icc 1 N).biUnion (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin N))) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    exact ⟨S.card, ⟨Finset.card_pos.mpr hS.1, by omega⟩, rfl⟩
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
          (fun S => S.Nonempty ∧ 2 * S.card ≤ N), x ^ S.card
      ≤ ∑ S ∈ (Finset.Icc 1 N).biUnion
          (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin N))), x ^ S.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hx0 _)
    _ = ∑ k ∈ Finset.Icc 1 N,
          ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)), x ^ S.card := by
        rw [Finset.sum_biUnion]
        intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S hSa hSb
        simp only [Finset.mem_powersetCard] at hSa hSb
        exact hab (hSa.2.symm.trans hSb.2)
    _ = ∑ k ∈ Finset.Icc 1 N, (Nat.choose N k : ℝ) * x ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
            x ^ S.card = x ^ k := by
          intro S hS
          rw [(Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) * x) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [mul_pow]
        have hch : (Nat.choose N k : ℝ) ≤ (N : ℝ) ^ k := by
          exact_mod_cast Nat.choose_le_pow N k
        exact mul_le_mul_of_nonneg_right hch (pow_nonneg hx0 k)
    _ = ((N : ℝ) * x) * ∑ j ∈ Finset.range N, ((N : ℝ) * x) ^ j := by
        rw [Finset.mul_sum]
        have hIcc : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩
            exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            omega
        rw [hIcc, Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ']
    _ ≤ ((N : ℝ) * x) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
        apply mul_le_mul_of_nonneg_left _ hNx0
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ hNx0 hNθ j
    _ ≤ ((N : ℝ) * x) * 2 := by
        apply mul_le_mul_of_nonneg_left _ hNx0
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        have hden : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
        linarith
    _ = 2 * (N : ℝ) * x := by ring

/-- **Connectivity tail from `GoodGraph`.** The deletion graph at the exit horizon is
disconnected with probability at most `2 N e^{-εN/32}`. -/
theorem deletionGraph_disconnected_tail_of_goodGraph {N : ℕ} {q γ γt ε : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 8 ≤ N) (hε : 0 < ε) (hγ : γ + γt ≤ 1 / 4)
    {s₀ : State N} (hgood : GoodGraph N γ γt s₀) (hεp : ε ≤ edgeDensity N s₀) :
    massOf (deletionGraphChain q hq0 hq1 (exitHorizon N) s₀.edges)
      (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
        ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Connected)) ≤
      (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) + (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
  set P := deletionGraphChain q hq0 hq1 (exitHorizon N) s₀.edges
  by_cases hlarge : (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) ≤ 1 / 2
  · have hN_real : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hne : (State.completeEdges N).Nonempty := completeEdges_nonempty (by omega)
    have hcard : ((State.completeEdges N).card : ℝ) = (Nat.choose N 2 : ℝ) := by
      rw [State.completeEdges_card]
    have hc : (1 - q) * (1 + (1 : ℝ)) / ((State.completeEdges N).card : ℝ) ≤ 1 := by
      rw [hcard, Nat.cast_choose_two, div_le_iff₀ (by nlinarith)]
      nlinarith
    have hret := retention_exitHorizon_of_le_one hN q hq0 hq1 (by norm_num : (0 : ℝ) ≤ 1) (le_refl 1)
    rw [← hcard] at hret
    -- Every disconnected edge set `E` has some small nonempty `S` with `E ∩ s₀.cutEdges S = ∅`
    set smallCuts : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.Nonempty ∧ 2 * S.card ≤ N)
    have hsub_ev : Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Connected) ⊆
        Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ∃ S ∈ smallCuts, E ∩ s₀.cutEdges S = ∅) := by
      intro E hE
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
      let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))
      have hconn : ¬ G.Connected := hE
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn
      simp only [not_exists, not_forall] at hconn
      have u : Fin N := ⟨0, by omega⟩
      obtain ⟨v, huv⟩ := hconn u
      let S : Finset (Fin N) := Finset.univ.filter (fun w => G.Reachable u w)
      have huS : u ∈ S := by simp [S]
      have hvS : v ∉ S := by simp [S, huv]
      have hno_cross : ∀ e ∈ E, ¬ cutSet S e := by
        intro e he hcross
        induction e using Sym2.ind with
        | _ x y =>
          rw [cutSet_mk] at hcross
          have hne_xy : x ≠ y := by
            intro hxy
            subst hxy
            simp at hcross
          have hadj : G.Adj x y := by
            simp only [G, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
            exact ⟨he, hne_xy⟩
          have hxS : x ∈ S ↔ G.Reachable u x := by simp [S]
          have hyS : y ∈ S ↔ G.Reachable u y := by simp [S]
          by_cases hx : x ∈ S
          · have hy : y ∈ S := hyS.mpr ((hxS.mp hx).trans hadj.reachable)
            simp [hx, hy] at hcross
          · have hy : y ∈ S := by
              by_contra hy
              simp [hx, hy] at hcross
            have hxu : G.Reachable u x := (hyS.mp hy).trans hadj.symm.reachable
            exact hx (hxS.mpr hxu)
      have hT : ∃ T ∈ smallCuts, ∀ e ∈ E, ¬ cutSet T e := by
        by_cases hsmall : 2 * S.card ≤ N
        · exact ⟨S, by
            simp only [smallCuts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨u, huS⟩, hsmall⟩, hno_cross⟩
        · refine ⟨Sᶜ, ?_, ?_⟩
          · simp only [smallCuts, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨v, by simp [hvS]⟩, ?_⟩
            have hcard_c : Sᶜ.card = N - S.card := by
              rw [Finset.card_compl, Fintype.card_fin]
            have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
            omega
          · intro e he hcross
            apply hno_cross e he
            induction e using Sym2.ind with
            | _ x y =>
              rw [cutSet_mk] at hcross ⊢
              by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy] at hcross ⊢
      obtain ⟨T, hTmem, hTno⟩ := hT
      refine ⟨T, hTmem, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heE, heCut⟩ := Finset.mem_inter.mp he
      change e ∈ OffendedVoterModel.Foundations.FinGraph.cutEdges s₀.toSimpleGraph T at heCut
      rw [OffendedVoterModel.Foundations.FinGraph.mem_cutEdges] at heCut
      exact hTno e heE heCut.2
    have hbadS : ∀ S ∈ smallCuts,
        massOf P (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          E ∩ s₀.cutEdges S = ∅)) ≤ Real.exp (-(ε / 32) * (N : ℝ) * (S.card : ℝ)) := by
      intro S hS
      simp only [smallCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hFsub_s0 : s₀.cutEdges S ⊆ s₀.edges := by
        intro e he
        change e ∈ OffendedVoterModel.Foundations.FinGraph.cutEdges s₀.toSimpleGraph S at he
        rw [OffendedVoterModel.Foundations.FinGraph.mem_cutEdges] at he
        have he_edge := he.1
        rw [SimpleGraph.mem_edgeFinset] at he_edge
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he_edge
          exact he_edge
      have hFsub : s₀.cutEdges S ⊆ State.completeEdges N := by
        intro e he
        have he_s0 : e ∈ s₀.edges := hFsub_s0 he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, s₀.loopless e he_s0⟩
      have hmarkov : massOf P (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
            E ∩ s₀.cutEdges S = ∅)) ≤
          expect P (fun E' => Real.exp (-((1 : ℝ) * ((E' ∩ s₀.cutEdges S).card : ℝ)))) := by
        unfold massOf expect
        calc ∑ E ∈ Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
                E ∩ s₀.cutEdges S = ∅), (P E).toReal
            = ∑ E ∈ Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
                E ∩ s₀.cutEdges S = ∅),
                (P E).toReal * Real.exp (-((1 : ℝ) * ((E ∩ s₀.cutEdges S).card : ℝ))) := by
              apply Finset.sum_congr rfl
              intro E hE
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
              rw [hE]
              simp
          _ ≤ ∑ E : Finset (Sym2 (Fin N)),
                (P E).toReal * Real.exp (-((1 : ℝ) * ((E ∩ s₀.cutEdges S).card : ℝ))) := by
              apply Finset.sum_le_univ_sum_of_nonneg
              intro E
              exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
      refine hmarkov.trans ?_
      have hexp := deletionGraphChain_expect_exp_card_inter_le q hq0 hq1 hne
        (s₀.cutEdges S) hFsub 1 (by norm_num) (le_refl 1) hc (exitHorizon N) s₀.edges
        1 (by norm_num) (le_refl 1)
      refine hexp.trans ?_
      apply Real.exp_le_exp.2
      rw [Finset.inter_eq_right.mpr hFsub_s0]
      have hcut := cut_card_ge_of_goodGraph (s := s₀) (S := S) hgood hεp hγ hN
        (by exact_mod_cast hS.2)
      have hprod : (1 / 4 : ℝ) * (ε / 8 * (N : ℝ) * (S.card : ℝ)) ≤
          (1 - (1 - q) * (1 + (1 : ℝ)) / ((State.completeEdges N).card : ℝ)) ^ exitHorizon N *
            ((s₀.cutEdges S).card : ℝ) :=
        mul_le_mul hret hcut (by positivity) (le_trans (by norm_num) hret)
      linarith
    have h1 : massOf P (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Connected)) ≤
        massOf P (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ∃ S ∈ smallCuts, E ∩ s₀.cutEdges S = ∅)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ev (fun _ _ _ => ENNReal.toReal_nonneg)
    refine h1.trans ?_
    refine (massOf_exists_le P smallCuts (fun S E => E ∩ s₀.cutEdges S = ∅)).trans ?_
    have hsum_le : ∑ S ∈ smallCuts,
          massOf P (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
            E ∩ s₀.cutEdges S = ∅)) ≤
        ∑ S ∈ smallCuts, Real.exp (-(ε / 32) * (N : ℝ) * (S.card : ℝ)) :=
      Finset.sum_le_sum hbadS
    refine hsum_le.trans ?_
    have hNθ : (N : ℝ) * Real.exp (-(ε / 32) * (N : ℝ)) ≤ 1 / 2 := by
      have : -(ε / 32) * (N : ℝ) = -(ε * (N : ℝ) / 32) := by ring
      rw [this]
      exact hlarge
    have hbound := sum_exp_neg_mul_card_le hN (by positivity : 0 < ε / 32) hNθ
    have heq : 2 * (N : ℝ) * Real.exp (-(ε / 32) * (N : ℝ)) =
        (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) + (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
      have : -(ε / 32) * (N : ℝ) = -(ε * (N : ℝ) / 32) := by ring
      rw [this]; ring
    linarith
  · have hle1 : massOf P (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
        ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Connected)) ≤ 1 := by
      have h := massOf_add_compl P (fun E : Finset (Sym2 (Fin N)) =>
        ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Connected)
      have hnonneg : 0 ≤ massOf P (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ¬ ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Connected)) :=
        Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      linarith
    linarith

end OffendedVoterModel.Proof
