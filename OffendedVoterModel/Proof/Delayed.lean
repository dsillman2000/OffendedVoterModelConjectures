module

public import OffendedVoterModel.Proof.Dynamics
public import OffendedVoterModel.Proof.ErdosRenyiDegrees
public import OffendedVoterModel.Foundations.Probability.Expect
public import OffendedVoterModel.Foundations.FinGraph.MinDegree
public import Mathlib.Data.Nat.Choose.Cast

open scoped BigOperators ENNReal

public section

namespace OffendedVoterModel.Proof

open OffendedVoterModel.Foundations.Probability OffendedVoterModel.Foundations.FinGraph

/-!
# The delayed offended voter model and its deletion graph (Section 5)

In the delayed model a pair `e` is drawn uniformly from **all** edges of $K_N$ at every step; the
usual update happens only if `e` is a present discordant edge, otherwise nothing happens. The
*dynamical deletion graph* $E_n$ is coupled to it: the same pair is drawn and the same coin
decides whether it is deleted, irrespective of discordance. Hence $E_n \subseteq$ (edges of the
delayed state at time $n$).

**Remark (law of $E_n$).** $E_n$ is *not* exactly the Erdős–Rényi graph $G(N,p_n)$ with
$p_n = (1-(1-q)/\binom N2)^n$ as sometimes stated: only one edge is drawn per step, so the
presence indicators are negatively correlated (for $N=3$, one step, $q<1$: $P(E_1=K_3)=q$,
whereas $G(3,p_1)$ gives $p_1^3\ne q$). What is true, and proved below, is that each edge is
present with probability exactly $p_n$ (`deletionGraph_edge_prob`), and each vertex degree obeys
a Chernoff-type lower tail (`deletionGraph_degree_lower_tail`), which is all that Lemma 6.6 needs.
-/

/-! ### Kernels -/

/-- The delayed update for a drawn pair `e` and outcome `i`: if `e` is a present discordant edge
use the usual update, otherwise do nothing. -/
@[expose] def delayedUpdate {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin 3) : State N :=
  if e ∈ s.edges ∧ s.isDiscordant e = true then
    (match i with
      | 0 => s.adoptOne e
      | 1 => s.adoptZero e
      | _ => s.deleteEdge e)
  else s

/-- One step of the delayed OV-model: draw a uniform pair from all edges of $K_N$. -/
@[expose] noncomputable def delayedStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) : PMF (State N) :=
  if h : (State.completeEdges N).Nonempty then
    (uniformOfFinset (State.completeEdges N) h).bind (fun e =>
      (outcomePMF q hq0 hq1).bind (fun i => PMF.pure (delayedUpdate s e i)))
  else PMF.pure s

/-- The delayed OV-chain after `n` steps from `s₀`. -/
@[expose] noncomputable def delayedChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (s₀ : State N) : PMF (State N) :=
  iterateKernel (delayedStep q hq0 hq1) n s₀

/-- One step of the dynamical deletion graph: draw a uniform pair of $K_N$ and delete it with
probability $1-q$ (outcome `2`), regardless of discordance. -/
@[expose] noncomputable def deletionGraphStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (E : Finset (Sym2 (Fin N))) : PMF (Finset (Sym2 (Fin N))) :=
  if h : (State.completeEdges N).Nonempty then
    (uniformOfFinset (State.completeEdges N) h).bind (fun e =>
      (outcomePMF q hq0 hq1).bind (fun i => PMF.pure (if i = 2 then E.erase e else E)))
  else PMF.pure E

/-- The deletion graph after `n` steps from `E₀`. -/
@[expose] noncomputable def deletionGraphChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (E₀ : Finset (Sym2 (Fin N))) : PMF (Finset (Sym2 (Fin N))) :=
  iterateKernel (deletionGraphStep q hq0 hq1) n E₀

/-- The joint step: the pair and the outcome are sampled once and update both the delayed state
and the deletion graph. -/
@[expose] noncomputable def coupledDelayedStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : State N × Finset (Sym2 (Fin N))) : PMF (State N × Finset (Sym2 (Fin N))) :=
  if h : (State.completeEdges N).Nonempty then
    (uniformOfFinset (State.completeEdges N) h).bind (fun e =>
      (outcomePMF q hq0 hq1).bind (fun i =>
        PMF.pure (delayedUpdate x.1 e i, if i = 2 then x.2.erase e else x.2)))
  else PMF.pure x

/-- The coupled chain after `n` steps. -/
@[expose] noncomputable def coupledDelayedChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) :
    PMF (State N × Finset (Sym2 (Fin N))) :=
  iterateKernel (coupledDelayedStep q hq0 hq1) n x₀

/-! ### Marginals -/

theorem coupledDelayedStep_map_fst {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : State N × Finset (Sym2 (Fin N))) :
    (coupledDelayedStep q hq0 hq1 x).map Prod.fst = delayedStep q hq0 hq1 x.1 := by
  unfold coupledDelayedStep delayedStep
  split_ifs with h
  · simp [PMF.map_bind, PMF.pure_map]
  · simp [PMF.pure_map]

/-- The second marginal of the coupled step is `deletionGraphStep`. -/
theorem coupledDelayedStep_map_snd {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : State N × Finset (Sym2 (Fin N))) :
    (coupledDelayedStep q hq0 hq1 x).map Prod.snd = deletionGraphStep q hq0 hq1 x.2 := by
  unfold coupledDelayedStep deletionGraphStep
  split_ifs with h
  · simp [PMF.map_bind, PMF.pure_map]
  · simp [PMF.pure_map]

/-- The first marginal of the coupled chain is the delayed chain. -/
theorem delayedChain_marginal {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) :
    (coupledDelayedChain q hq0 hq1 n x₀).map Prod.fst = delayedChain q hq0 hq1 n x₀.1 := by
  induction n with
  | zero => simp [coupledDelayedChain, delayedChain, iterateKernel, PMF.pure_map]
  | succ n ih =>
      have h1 : coupledDelayedChain q hq0 hq1 (n + 1) x₀ =
          (coupledDelayedChain q hq0 hq1 n x₀).bind (coupledDelayedStep q hq0 hq1) := rfl
      have h2 : delayedChain q hq0 hq1 (n + 1) x₀.1 =
          (delayedChain q hq0 hq1 n x₀.1).bind (delayedStep q hq0 hq1) := rfl
      rw [h1, h2, ← ih, PMF.map_bind, PMF.bind_map]
      congr 1
      funext x
      exact coupledDelayedStep_map_fst q hq0 hq1 x

/-- The second marginal of the coupled chain equals the iterated `deletionGraphStep`. -/
theorem deletionGraph_chain_marginal {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) :
    (coupledDelayedChain q hq0 hq1 n x₀).map Prod.snd = deletionGraphChain q hq0 hq1 n x₀.2 := by
  induction n with
  | zero => simp [coupledDelayedChain, deletionGraphChain, iterateKernel, PMF.pure_map]
  | succ n ih =>
      have h1 : coupledDelayedChain q hq0 hq1 (n + 1) x₀ =
          (coupledDelayedChain q hq0 hq1 n x₀).bind (coupledDelayedStep q hq0 hq1) := rfl
      have h2 : deletionGraphChain q hq0 hq1 (n + 1) x₀.2 =
          (deletionGraphChain q hq0 hq1 n x₀.2).bind (deletionGraphStep q hq0 hq1) := rfl
      rw [h1, h2, ← ih, PMF.map_bind, PMF.bind_map]
      congr 1
      funext x
      exact coupledDelayedStep_map_snd q hq0 hq1 x

/-! ### Containment invariant -/

/-- One-step containment: erasing the pair from `E` keeps `E ⊆ edges`. -/
theorem delayedUpdate_contains {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin 3)
    {E : Finset (Sym2 (Fin N))} (hE : E ⊆ s.edges) :
    (if i = 2 then E.erase e else E) ⊆ (delayedUpdate s e i).edges := by
  intro x hx
  by_cases hd : e ∈ s.edges ∧ s.isDiscordant e = true
  · fin_cases i
    · simp only [delayedUpdate, hd, and_self, ↓reduceIte, State.adoptOne]
      simp only [Fin.zero_eta, Fin.isValue] at hx
      exact hE hx
    · simp only [delayedUpdate, hd, and_self, ↓reduceIte, State.adoptZero]
      simp only [Fin.mk_one, Fin.isValue] at hx
      exact hE hx
    · simp only [delayedUpdate, hd, and_self, ↓reduceIte, State.deleteEdge]
      simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte] at hx
      exact Finset.erase_subset_erase e hE hx
  · have : delayedUpdate s e i = s := by simp [delayedUpdate, hd]
    rw [this]
    split_ifs at hx
    · exact hE (Finset.mem_of_mem_erase hx)
    · exact hE hx

/-- Containment invariant: along the coupled chain, $E_n \subseteq$ the edges of the delayed
state, for every state in the support, provided it holds initially. -/
theorem deletionGraph_subset_state {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) (h₀ : x₀.2 ⊆ x₀.1.edges)
    {x : State N × Finset (Sym2 (Fin N))}
    (hx : x ∈ (coupledDelayedChain q hq0 hq1 n x₀).support) : x.2 ⊆ x.1.edges := by
  induction n generalizing x with
  | zero =>
      simp only [coupledDelayedChain, iterateKernel, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      exact h₀
  | succ n ih =>
      have h1 : coupledDelayedChain q hq0 hq1 (n + 1) x₀ =
          (coupledDelayedChain q hq0 hq1 n x₀).bind (coupledDelayedStep q hq0 hq1) := rfl
      rw [h1, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      have hyE := ih hy
      unfold coupledDelayedStep at hxy
      split_ifs at hxy with h
      · simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hxy
        obtain ⟨e, _, i, _, rfl⟩ := hxy
        exact delayedUpdate_contains y.1 e i hyE
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hxy
        subst hxy
        exact hyE

/-! ### One-step expectations for the deletion graph -/

/-- One-step expectation of the deletion graph kernel (for $N \ge 2$). -/
theorem deletionGraphStep_expect {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN : (State.completeEdges N).Nonempty) (E : Finset (Sym2 (Fin N)))
    (f : Finset (Sym2 (Fin N)) → ℝ) :
    expect (deletionGraphStep q hq0 hq1 E) f =
      ∑ e ∈ State.completeEdges N, ((State.completeEdges N).card : ℝ)⁻¹ *
        (q * f E + (1 - q) * f (E.erase e)) := by
  unfold deletionGraphStep
  simp only [hN, ↓reduceDIte]
  rw [expect_uniformOfFinset_bind]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  rw [expect_bind, Fin.sum_univ_three]
  simp only [expect_pure, outcomePMF_zero, outcomePMF_one, outcomePMF_two]
  simp
  ring

/-- Degree of the vertex `v` in an edge set. -/
@[expose] def degIn (N : ℕ) (v : Fin N) (E : Finset (Sym2 (Fin N))) : ℕ :=
  (E.filter (· ∈ State.incidentEdges N v)).card

theorem degIn_erase (N : ℕ) (v : Fin N) (E : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) :
    (degIn N v (E.erase e) : ℝ) =
      (degIn N v E : ℝ) - if e ∈ E.filter (· ∈ State.incidentEdges N v) then 1 else 0 := by
  unfold degIn
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem h, Nat.cast_sub (Finset.card_pos.mpr ⟨e, h⟩)]
    simp
  · rw [Finset.erase_eq_of_notMem h]
    simp

theorem sum_ite_mem_filter_incident (N : ℕ) (v : Fin N) (E : Finset (Sym2 (Fin N))) (c : ℝ) :
    ∑ e ∈ State.completeEdges N,
        (if e ∈ E.filter (· ∈ State.incidentEdges N v) then c else 0) = (degIn N v E : ℝ) * c := by
  rw [Finset.sum_ite_mem]
  have : State.completeEdges N ∩ E.filter (· ∈ State.incidentEdges N v) =
      E.filter (· ∈ State.incidentEdges N v) := by
    apply Finset.inter_eq_right.mpr
    intro e he
    exact State.incidentEdges_subset N v (Finset.mem_filter.mp he).2
  rw [this, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Exponential moment of the degree after one deletion step. -/
theorem deletionGraphStep_expect_exp {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN : (State.completeEdges N).Nonempty) (v : Fin N) (E : Finset (Sym2 (Fin N))) (l : ℝ) :
    expect (deletionGraphStep q hq0 hq1 E) (fun E' => Real.exp (-(l * (degIn N v E' : ℝ)))) =
      Real.exp (-(l * (degIn N v E : ℝ))) *
        (1 + (1 - q) * (degIn N v E : ℝ) * (Real.exp l - 1) /
          ((State.completeEdges N).card : ℝ)) := by
  rw [deletionGraphStep_expect q hq0 hq1 hN]
  set S := State.completeEdges N
  have hM : (0 : ℝ) < S.card := by exact_mod_cast hN.card_pos
  set d : ℝ := (degIn N v E : ℝ)
  have hterm : ∀ e ∈ S, (S.card : ℝ)⁻¹ * (q * Real.exp (-(l * d)) +
      (1 - q) * Real.exp (-(l * (degIn N v (E.erase e) : ℝ)))) =
      (S.card : ℝ)⁻¹ * Real.exp (-(l * d)) * (1 + (1 - q) * (Real.exp l - 1) *
        (if e ∈ E.filter (· ∈ State.incidentEdges N v) then 1 else 0)) := by
    intro e _
    rw [degIn_erase]
    split_ifs with h
    · have : -(l * (d - 1)) = -(l * d) + l := by ring
      rw [this, Real.exp_add]
      ring
    · simp only [sub_zero]
      ring
  rw [Finset.sum_congr rfl hterm]
  have hsum : ∑ e ∈ S, (S.card : ℝ)⁻¹ * Real.exp (-(l * d)) * (1 + (1 - q) * (Real.exp l - 1) *
        (if e ∈ E.filter (· ∈ State.incidentEdges N v) then 1 else 0)) =
      (S.card : ℝ)⁻¹ * Real.exp (-(l * d)) * (S.card + (1 - q) * (Real.exp l - 1) * d) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Finset.mul_sum, sum_ite_mem_filter_incident N v E 1]
    ring
  rw [hsum]
  field_simp

/-- One-step bound: $E[e^{-\lambda d_v}]$ becomes $e^{-\lambda' d_v}$ with
$\lambda' = \lambda - (1-q)(e^\lambda-1)/\binom N2$. -/
theorem deletionGraphStep_expect_exp_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN : (State.completeEdges N).Nonempty) (v : Fin N) (E : Finset (Sym2 (Fin N))) (l : ℝ) :
    expect (deletionGraphStep q hq0 hq1 E) (fun E' => Real.exp (-(l * (degIn N v E' : ℝ)))) ≤
      Real.exp (-((l - (1 - q) * (Real.exp l - 1) / ((State.completeEdges N).card : ℝ)) *
        (degIn N v E : ℝ))) := by
  rw [deletionGraphStep_expect_exp q hq0 hq1 hN]
  set x : ℝ := (1 - q) * (degIn N v E : ℝ) * (Real.exp l - 1) /
    ((State.completeEdges N).card : ℝ) with hx
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc Real.exp (-(l * (degIn N v E : ℝ))) * (1 + x)
      ≤ Real.exp (-(l * (degIn N v E : ℝ))) * Real.exp x :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add, hx]
        congr 1
        ring

/-- Geometric decay of the exponential degree moment: for $0\le\lambda\le\Lambda\le1$ and
$c = (1-q)(1+\Lambda)/\binom N2 \le 1$,
$E[e^{-\lambda d_v(E_n)}] \le \exp(-\lambda (1-c)^n d_v(E_0))$. -/
theorem deletionGraphChain_expect_exp_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN : (State.completeEdges N).Nonempty) (v : Fin N) (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hc : (1 - q) * (1 + Λ) / ((State.completeEdges N).card : ℝ) ≤ 1) (n : ℕ)
    (E : Finset (Sym2 (Fin N))) :
    ∀ l : ℝ, 0 ≤ l → l ≤ Λ →
      expect (deletionGraphChain q hq0 hq1 n E)
        (fun E' => Real.exp (-(l * (degIn N v E' : ℝ)))) ≤
        Real.exp (-(l * ((1 - (1 - q) * (1 + Λ) / ((State.completeEdges N).card : ℝ)) ^ n *
          (degIn N v E : ℝ)))) := by
  set M : ℝ := ((State.completeEdges N).card : ℝ) with hMdef
  have hM : 0 < M := by rw [hMdef]; exact_mod_cast hN.card_pos
  set c : ℝ := (1 - q) * (1 + Λ) / M with hcdef
  have hq' : 0 ≤ 1 - q := by linarith
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hd0 : ∀ E' : Finset (Sym2 (Fin N)), (0 : ℝ) ≤ degIn N v E' := fun _ => Nat.cast_nonneg _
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
            (fun E' => Real.exp (-(l * (degIn N v E' : ℝ)))) ≤
            Real.exp (-(l' * (degIn N v x : ℝ))) :=
        fun x => deletionGraphStep_expect_exp_le q hq0 hq1 hN v x l
      calc ∑ x, ((deletionGraphChain q hq0 hq1 n E) x).toReal *
            expect (deletionGraphStep q hq0 hq1 x)
              (fun E' => Real.exp (-(l * (degIn N v E' : ℝ))))
          ≤ ∑ x, ((deletionGraphChain q hq0 hq1 n E) x).toReal *
            Real.exp (-(l' * (degIn N v x : ℝ))) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hstep x) ENNReal.toReal_nonneg
        _ = expect (deletionGraphChain q hq0 hq1 n E)
              (fun E' => Real.exp (-(l' * (degIn N v E' : ℝ)))) := rfl
        _ ≤ Real.exp (-(l' * ((1 - c) ^ n * (degIn N v E : ℝ)))) := ih l' hl'0 hl'le
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          apply neg_le_neg
          have h1 := mul_le_mul_of_nonneg_right hl'ge
            (mul_nonneg (hpow n) (hd0 E))
          calc l * ((1 - c) ^ (n + 1) * (degIn N v E : ℝ))
              = l * (1 - c) * ((1 - c) ^ n * (degIn N v E : ℝ)) := by ring
            _ ≤ _ := h1

theorem completeEdges_nonempty {N : ℕ} (hN : 2 ≤ N) : (State.completeEdges N).Nonempty := by
  rw [← Finset.card_pos, State.completeEdges_card]
  exact Nat.choose_pos hN

theorem degIn_completeEdges (N : ℕ) (v : Fin N) :
    degIn N v (State.completeEdges N) = N - 1 := by
  unfold degIn
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (State.incidentEdges_subset N v)]
  exact State.incidentEdges_card N v

/-- Chernoff-type lower tail for all degrees of $E_n$ simultaneously (union bound over the
vertices): every degree is at least `m` with probability at least
$1 - N\exp(\lambda m - \lambda (1-c)^n (N-1))$, where $c = (1-q)(1+\Lambda)/\binom N2$ and
$0\le\lambda\le\Lambda\le 1$. -/
theorem deletionGraph_degree_lower_tail {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN : 2 ≤ N) (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hc : (1 - q) * (1 + Λ) / (Nat.choose N 2 : ℝ) ≤ 1) (n : ℕ) (m l : ℝ) (hl0 : 0 ≤ l)
    (hlΛ : l ≤ Λ) :
    1 - (N : ℝ) * Real.exp (l * m - l * ((1 - (1 - q) * (1 + Λ) / (Nat.choose N 2 : ℝ)) ^ n *
        ((N : ℝ) - 1))) ≤
      massOf (deletionGraphChain q hq0 hq1 n (State.completeEdges N))
        (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ∀ v : Fin N, m ≤ (degIn N v E : ℝ))) := by
  classical
  have hne := completeEdges_nonempty hN
  have hcard : ((State.completeEdges N).card : ℝ) = (Nat.choose N 2 : ℝ) := by
    rw [State.completeEdges_card]
  have hc' : (1 - q) * (1 + Λ) / ((State.completeEdges N).card : ℝ) ≤ 1 := by
    rw [hcard]; exact hc
  set P := deletionGraphChain q hq0 hq1 n (State.completeEdges N)
  have hcompl := massOf_add_compl P
    (fun E : Finset (Sym2 (Fin N)) => ∀ v : Fin N, m ≤ (degIn N v E : ℝ))
  have hbadv : ∀ v : Fin N, massOf P
      (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) => (degIn N v E : ℝ) < m)) ≤
        Real.exp (l * m - l * ((1 - (1 - q) * (1 + Λ) / (Nat.choose N 2 : ℝ)) ^ n *
          ((N : ℝ) - 1))) := by
    intro v
    refine (massOf_lt_le_exp_mul_expect P (fun E => (degIn N v E : ℝ)) m l hl0).trans ?_
    have h1 := deletionGraphChain_expect_exp_le q hq0 hq1 hne v Λ hΛ0 hΛ1 hc' n
      (State.completeEdges N) l hl0 hlΛ
    rw [degIn_completeEdges, hcard] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hN1] at h1
    calc Real.exp (l * m) * expect P (fun E => Real.exp (-(l * (degIn N v E : ℝ))))
        ≤ Real.exp (l * m) * Real.exp (-(l * ((1 - (1 - q) * (1 + Λ) /
            (Nat.choose N 2 : ℝ)) ^ n * ((N : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1
  have hunion := massOf_exists_le P (Finset.univ : Finset (Fin N))
    (fun v (E : Finset (Sym2 (Fin N))) => (degIn N v E : ℝ) < m)
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin N))) => hbadv v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at hsum
  have hnot : (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
      ¬ ∀ v : Fin N, m ≤ (degIn N v E : ℝ))) =
      Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) => ∃ v ∈ (Finset.univ : Finset (Fin N)),
        (degIn N v E : ℝ) < m) := by
    ext E
    simp
  rw [hnot] at hcompl
  linarith

/-! ### Marginal edge survival probabilities -/

/-- One step: a present edge `a` survives with probability $1-(1-q)/\binom N2$. -/
theorem deletionGraphStep_expect_mem {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN : (State.completeEdges N).Nonempty) (E : Finset (Sym2 (Fin N)))
    {a : Sym2 (Fin N)} (ha : a ∈ State.completeEdges N) :
    expect (deletionGraphStep q hq0 hq1 E) (fun E' => if a ∈ E' then 1 else 0) =
      (if a ∈ E then 1 else 0) * (1 - (1 - q) / ((State.completeEdges N).card : ℝ)) := by
  rw [deletionGraphStep_expect q hq0 hq1 hN]
  set S := State.completeEdges N
  have hM : (S.card : ℝ) ≠ 0 := by exact_mod_cast hN.card_pos.ne'
  by_cases haE : a ∈ E
  · have hterm : ∀ e ∈ S, (S.card : ℝ)⁻¹ * (q * (if a ∈ E then (1 : ℝ) else 0) +
        (1 - q) * (if a ∈ E.erase e then (1 : ℝ) else 0)) =
        (S.card : ℝ)⁻¹ * (1 - (1 - q) * (if e = a then 1 else 0)) := by
      intro e _
      congr 1
      by_cases hea : e = a
      · subst hea
        simp [haE]
      · have : a ∈ E.erase e := Finset.mem_erase.mpr ⟨Ne.symm hea, haE⟩
        simp [haE, this, hea]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq' S a]
    simp only [ha, haE, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul]
    field_simp
  · have hterm : ∀ e ∈ S, (S.card : ℝ)⁻¹ * (q * (if a ∈ E then (1 : ℝ) else 0) +
        (1 - q) * (if a ∈ E.erase e then (1 : ℝ) else 0)) = 0 := by
      intro e _
      have : a ∉ E.erase e := fun h => haE (Finset.mem_of_mem_erase h)
      simp [haE, this]
    rw [Finset.sum_congr rfl hterm]
    simp [haE]

/-- Each edge of $K_N$ is present in the deletion graph at time `n` with probability exactly
$p_n = (1-(1-q)/\binom N2)^n$ (the marginal of the product law; joint independence fails). -/
theorem deletionGraph_edge_prob {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N)
    (n : ℕ) {a : Sym2 (Fin N)} (ha : a ∈ State.completeEdges N) :
    massOf (deletionGraphChain q hq0 hq1 n (State.completeEdges N))
        (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) => a ∈ E)) =
      (1 - (1 - q) / (Nat.choose N 2 : ℝ)) ^ n := by
  classical
  have hne := completeEdges_nonempty hN
  have hcard : ((State.completeEdges N).card : ℝ) = (Nat.choose N 2 : ℝ) := by
    rw [State.completeEdges_card]
  rw [massOf_filter_eq_expect]
  induction n with
  | zero => simp [deletionGraphChain, iterateKernel, expect_pure, ha]
  | succ n ih =>
      have hbind : deletionGraphChain q hq0 hq1 (n + 1) (State.completeEdges N) =
          (deletionGraphChain q hq0 hq1 n (State.completeEdges N)).bind
            (deletionGraphStep q hq0 hq1) := rfl
      rw [hbind, expect_bind]
      have : ∀ x, expect (deletionGraphStep q hq0 hq1 x) (fun E' => if a ∈ E' then (1 : ℝ) else 0) =
          (1 - (1 - q) / (Nat.choose N 2 : ℝ)) * (if a ∈ x then 1 else 0) := by
        intro x
        rw [deletionGraphStep_expect_mem q hq0 hq1 hne x ha, hcard, mul_comm]
      simp_rw [this]
      have h2 : ∑ x, ((deletionGraphChain q hq0 hq1 n (State.completeEdges N)) x).toReal *
          ((1 - (1 - q) / (Nat.choose N 2 : ℝ)) * (if a ∈ x then (1 : ℝ) else 0)) =
          (1 - (1 - q) / (Nat.choose N 2 : ℝ)) *
            expect (deletionGraphChain q hq0 hq1 n (State.completeEdges N))
              (fun E' => if a ∈ E' then (1 : ℝ) else 0) := by
        unfold expect
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h2, ih, pow_succ]
      ring

/-! ### Real-analysis estimates for the paper's horizon -/

/-- Elementary lower bound $(1-c)^n \ge \exp(-L(1+\ell)^2)$ for the decay factor
$c = r(1+\ell)/(N(N-1)/2)$ at any time $n \le \frac{L}{2r}N^2$, once $N\ge 8$ and
$\ell(N-1)\ge 2$. -/
theorem pow_lower_bound (L l r Nr : ℝ) (n : ℕ) (hL : 0 ≤ L) (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hN8 : 8 ≤ Nr) (hlN : 2 ≤ l * (Nr - 1))
    (hn : (n : ℝ) ≤ L / (2 * r) * Nr ^ 2) :
    Real.exp (-(L * (1 + l) ^ 2)) ≤ (1 - r * (1 + l) / (Nr * (Nr - 1) / 2)) ^ n := by
  set D : ℝ := Nr * (Nr - 1) with hD
  have hD56 : 56 ≤ D := by rw [hD]; nlinarith
  have hDpos : 0 < D := by linarith
  set M : ℝ := D / 2 with hM
  have hMpos : 0 < M := by rw [hM]; positivity
  set c : ℝ := r * (1 + l) / M with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcM : c ≤ 4 / D := by
    rw [hc, hM, div_div_eq_mul_div]
    have : r * (1 + l) * 2 ≤ 4 := by nlinarith
    exact div_le_div_of_nonneg_right this hDpos.le
  have hc1 : c < 1 := by
    have : 4 / D ≤ 4 / 56 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD56
    linarith
  have h1c : 0 < 1 - c := by linarith
  -- 1 - c ≥ exp (-(c/(1-c)))
  have hexp1 : Real.exp (-(c / (1 - c))) ≤ 1 - c := by
    have h1 : 1 + c / (1 - c) ≤ Real.exp (c / (1 - c)) := by
      linarith [Real.add_one_le_exp (c / (1 - c))]
    have h2 : 1 + c / (1 - c) = 1 / (1 - c) := by field_simp; ring
    rw [h2] at h1
    rw [Real.exp_neg]
    have := inv_anti₀ (by positivity) h1
    simpa using this
  have hpow : Real.exp (-(c / (1 - c))) ^ n ≤ (1 - c) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp1 n
  have hkey : Nr ^ 2 / D ≤ (1 + l) * (1 - 4 / D) := by
    rw [div_le_iff₀ hDpos]
    have e : (1 + l) * (1 - 4 / D) * D = (1 + l) * (D - 4) := by field_simp
    rw [e, hD]
    have := mul_le_mul_of_nonneg_left hlN (by linarith : (0 : ℝ) ≤ Nr)
    nlinarith
  have hkey2 : Nr ^ 2 / D ≤ (1 + l) * (1 - c) := by
    refine hkey.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have hnc : (n : ℝ) * c ≤ L * (1 + l) * (Nr ^ 2 / D) := by
    calc (n : ℝ) * c ≤ L / (2 * r) * Nr ^ 2 * c := mul_le_mul_of_nonneg_right hn hc0
      _ = L * (1 + l) * (Nr ^ 2 / D) := by
          rw [hc, hM]
          field_simp
  have hnc2 : (n : ℝ) * c ≤ L * (1 + l) ^ 2 * (1 - c) := by
    calc (n : ℝ) * c ≤ L * (1 + l) * (Nr ^ 2 / D) := hnc
      _ ≤ L * (1 + l) * ((1 + l) * (1 - c)) :=
          mul_le_mul_of_nonneg_left hkey2 (by positivity)
      _ = L * (1 + l) ^ 2 * (1 - c) := by ring
  have hfin : (n : ℝ) * (c / (1 - c)) ≤ L * (1 + l) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ h1c]
    exact hnc2
  calc Real.exp (-(L * (1 + l) ^ 2)) ≤ Real.exp (n * (-(c / (1 - c)))) := by
        apply Real.exp_le_exp.2
        linarith
    _ = Real.exp (-(c / (1 - c))) ^ n := Real.exp_nat_mul _ n
    _ ≤ (1 - c) ^ n := hpow
    _ = _ := by rw [hc, hM]

/-- The paper's horizon $n_2(N) = \lfloor \log(1/(\kappa+\varepsilon)) N^2 / (2(1-q_N)) \rfloor$. -/
@[expose] noncomputable def horizon (κ ε : ℝ) (q : ℕ → ℝ) (N : ℕ) : ℕ :=
  ⌊Real.log (1 / (κ + ε)) / (2 * (1 - q N)) * (N : ℝ) ^ 2⌋₊

/-- A small constant `l ∈ (0,1]` with $\kappa+\varepsilon/2 \le \exp(-L(1+l)^2)$. -/
theorem exists_small_lambda (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧
      κ + ε / 2 ≤ Real.exp (-(Real.log (1 / (κ + ε)) * (1 + l) ^ 2)) := by
  set f : ℝ → ℝ := fun l => Real.exp (-(Real.log (1 / (κ + ε)) * (1 + l) ^ 2)) with hf
  have hf0 : f 0 = κ + ε := by
    simp only [hf, add_zero, one_pow, mul_one]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log (by linarith)]
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hlt : κ + ε / 2 < f 0 := by rw [hf0]; linarith
  have h1 : ∀ᶠ l in nhds (0 : ℝ), κ + ε / 2 < f l :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hlt)
  have h2 := (h1.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
  obtain ⟨l, hl, hl01⟩ := h2.exists
  exact ⟨l, hl01.1, hl01.2.le, hl.le⟩

/-- **Uniform degree bound for the deletion graph up to the horizon** (Lemma 6.6, deletion-graph
part). For $\kappa\in(0,1)$, $\varepsilon>0$ with $\kappa+\varepsilon<1$ and any sequence
$0\le q_N<1$, there is $\ell>0$ such that for all large `N` and **all** times
$n\le n_2(N)$, the minimum degree of $E_n$ is at least $\kappa N$ with probability at least
$1-N e^{\ell(1-\varepsilon N/2)}$. -/
theorem deletionGraph_min_degree_uniform (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε)
    (hκε : κ + ε < 1) (q : ℕ → ℝ) (hq0 : ∀ N, 0 ≤ q N) (hq1 : ∀ N, q N < 1) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ n ≤ horizon κ ε q N,
      1 - (N : ℝ) * Real.exp (l * (1 - ε * N / 2)) ≤
        massOf (deletionGraphChain (q N) (hq0 N) (hq1 N).le n (State.completeEdges N))
          (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
            ∀ v : Fin N, κ * N ≤ (degIn N v E : ℝ))) := by
  obtain ⟨l, hl0, hl1, hθ⟩ := exists_small_lambda κ ε hκ hε
  refine ⟨l, hl0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 8, Filter.eventually_ge_atTop (⌈2 / l⌉₊ + 1)]
    with N hN8 hNl n hn
  have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hlN : 2 ≤ l * ((N : ℝ) - 1) := by
    have h1 : 2 / l ≤ ⌈2 / l⌉₊ := Nat.le_ceil _
    have h2 : (⌈2 / l⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hNl
    have h3 : 2 / l ≤ (N : ℝ) - 1 := by linarith
    rwa [div_le_iff₀ hl0, mul_comm] at h3
  set r : ℝ := 1 - q N with hr
  have hr0 : 0 < r := by rw [hr]; linarith [hq1 N]
  have hr1 : r ≤ 1 := by rw [hr]; linarith [hq0 N]
  set L : ℝ := Real.log (1 / (κ + ε)) with hL
  have hL0 : 0 ≤ L := by
    rw [hL]
    apply Real.log_nonneg
    rw [one_div]
    apply one_le_inv_iff₀.mpr
    constructor <;> linarith
  have hnreal : (n : ℝ) ≤ L / (2 * r) * (N : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ≤ (horizon κ ε q N : ℝ) := by exact_mod_cast hn
    refine h1.trans ?_
    unfold horizon
    exact Nat.floor_le (by positivity)
  have hpow := pow_lower_bound L l r (N : ℝ) n hL0 hl0 hl1 hr0 hr1 hN8' hlN hnreal
  have hchoose : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ N
  rw [← hchoose] at hpow
  have hp : κ + ε / 2 ≤ (1 - r * (1 + l) / (Nat.choose N 2 : ℝ)) ^ n := le_trans hθ hpow
  have hc : r * (1 + l) / (Nat.choose N 2 : ℝ) ≤ 1 := by
    rw [div_le_one (by rw [hchoose]; nlinarith)]
    rw [hchoose]
    nlinarith
  have htail := deletionGraph_degree_lower_tail (q N) (hq0 N) (hq1 N).le (by omega) l hl0.le hl1
    hc n (κ * N) l hl0.le le_rfl
  refine le_trans ?_ htail
  have hN0 : (0 : ℝ) ≤ N := by positivity
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hN0
  apply Real.exp_le_exp.2
  have hmul := mul_le_mul_of_nonneg_left hp (by nlinarith : 0 ≤ l * ((N : ℝ) - 1))
  nlinarith

/-- Lemma 6.6 (deletion-graph part): for any times `n N ≤ n₂(N)`, the minimum degree of the
deletion graph is at least $\kappa N$ with probability tending to $1$. -/
theorem deletionGraph_min_degree_tendsto (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε)
    (hκε : κ + ε < 1) (q : ℕ → ℝ) (hq0 : ∀ N, 0 ≤ q N) (hq1 : ∀ N, q N < 1)
    (n : ℕ → ℕ) (hn : ∀ N, n N ≤ horizon κ ε q N) :
    Filter.Tendsto
      (fun N : ℕ => massOf
        (deletionGraphChain (q N) (hq0 N) (hq1 N).le (n N) (State.completeEdges N))
        (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ∀ v : Fin N, κ * N ≤ (degIn N v E : ℝ))))
      Filter.atTop (nhds 1) := by
  obtain ⟨l, hl0, hev⟩ := deletionGraph_min_degree_uniform κ ε hκ hε hκε q hq0 hq1
  set d : ℝ := l * ε / 2 with hd
  have hd0 : 0 < d := by positivity
  have hx : Filter.Tendsto (fun N : ℕ => d * (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hd0 tendsto_natCast_atTop_atTop
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx).const_mul
    (Real.exp l / d)
  rw [mul_zero] at h1
  have herr : Filter.Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (l * (1 - ε * N / 2)))
      Filter.atTop (nhds 0) := by
    refine h1.congr (fun N => ?_)
    simp only [Function.comp, pow_one]
    rw [show l * (1 - ε * (N : ℝ) / 2) = l + -(d * N) by rw [hd]; ring, Real.exp_add]
    field_simp
  have hlow : Filter.Tendsto
      (fun N : ℕ => 1 - (N : ℝ) * Real.exp (l * (1 - ε * N / 2))) Filter.atTop (nhds 1) := by
    simpa using herr.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with N hN using hN (n N) (hn N)
  · exact Filter.Eventually.of_forall (fun N => by
      have h := massOf_le_massOf
        (deletionGraphChain (q N) (hq0 N) (hq1 N).le (n N) (State.completeEdges N))
        (Finset.subset_univ (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ∀ v : Fin N, κ * N ≤ (degIn N v E : ℝ))))
      rwa [massOf_univ] at h)

/-- Lemma 6.6 at the paper's horizon $n_2(N)$:
$\lim_{N\to\infty} P(\delta(E_{n_2}) \ge \kappa N) = 1$. -/
theorem deletionGraph_min_degree_tendsto_horizon (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε)
    (hκε : κ + ε < 1) (q : ℕ → ℝ) (hq0 : ∀ N, 0 ≤ q N) (hq1 : ∀ N, q N < 1) :
    Filter.Tendsto
      (fun N : ℕ => massOf
        (deletionGraphChain (q N) (hq0 N) (hq1 N).le (horizon κ ε q N) (State.completeEdges N))
        (Finset.univ.filter (fun E : Finset (Sym2 (Fin N)) =>
          ∀ v : Fin N, κ * N ≤ (degIn N v E : ℝ))))
      Filter.atTop (nhds 1) :=
  deletionGraph_min_degree_tendsto κ ε hκ hε hκε q hq0 hq1 (horizon κ ε q) (fun _ => le_rfl)

/-! ### Transfer to the delayed OV-model -/

/-- The degree in the graph of a state is the number of present edges incident to `v`. -/
theorem toSimpleGraph_degree_eq {N : ℕ} (s : State N) (v : Fin N) :
    s.toSimpleGraph.degree v = degIn N v s.edges := by
  classical
  unfold degIn
  have h : s.edges.filter (· ∈ State.incidentEdges N v) =
      (s.toSimpleGraph.neighborFinset v).image (fun w => s(v, w)) := by
    ext e
    simp only [State.incidentEdges, State.completeEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨he, -, hv⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ⟨w, he, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, s.loopless _ hw, Sym2.mem_mk_left _ _⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => Sym2.congr_right.mp hab),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- **Lemma 6.6 for the delayed OV-model**: along the delayed chain started from the complete
graph (arbitrary opinions), for any times `n N ≤ n₂(N)`, every vertex has degree at least
$\kappa N$ with probability tending to $1$. Proof: the coupling with the deletion graph and
the containment $E_n\subseteq$ edges of the delayed state. -/
theorem delayed_min_degree_tendsto (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε)
    (hκε : κ + ε < 1) (q : ℕ → ℝ) (hq0 : ∀ N, 0 ≤ q N) (hq1 : ∀ N, q N < 1)
    (ones : ∀ N : ℕ, Finset (Fin N)) (n : ℕ → ℕ) (hn : ∀ N, n N ≤ horizon κ ε q N) :
    Filter.Tendsto
      (fun N : ℕ => massOf
        (delayedChain (q N) (hq0 N) (hq1 N).le (n N) (State.completeInit N (ones N)))
        (Finset.univ.filter (fun s : State N =>
          ∀ v : Fin N, κ * N ≤ (s.toSimpleGraph.degree v : ℝ))))
      Filter.atTop (nhds 1) := by
  classical
  have hdel := deletionGraph_min_degree_tendsto κ ε hκ hε hκε q hq0 hq1 n hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdel tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall (fun N => ?_)
    set x₀ : State N × Finset (Sym2 (Fin N)) :=
      (State.completeInit N (ones N), State.completeEdges N) with hx₀
    set C := coupledDelayedChain (q N) (hq0 N) (hq1 N).le (n N) x₀
    have e1 : delayedChain (q N) (hq0 N) (hq1 N).le (n N) (State.completeInit N (ones N)) =
        C.map Prod.fst := (delayedChain_marginal _ _ _ _ x₀).symm
    have e2 : deletionGraphChain (q N) (hq0 N) (hq1 N).le (n N) (State.completeEdges N) =
        C.map Prod.snd := (deletionGraph_chain_marginal _ _ _ _ x₀).symm
    rw [e1, e2, massOf_map_filter, massOf_map_filter]
    apply massOf_filter_mono_support
    intro x hx hP v
    have hsub := deletionGraph_subset_state (q N) (hq0 N) (hq1 N).le (n N) x₀ le_rfl hx
    have := hP v
    refine this.trans ?_
    rw [toSimpleGraph_degree_eq]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  · exact Filter.Eventually.of_forall (fun N => by
      have h := massOf_le_massOf
        (delayedChain (q N) (hq0 N) (hq1 N).le (n N) (State.completeInit N (ones N)))
        (Finset.subset_univ (Finset.univ.filter (fun s : State N =>
          ∀ v : Fin N, κ * N ≤ (s.toSimpleGraph.degree v : ℝ))))
      rwa [massOf_univ] at h)

open scoped Classical in
/-- If $\kappa>1/2$, the delayed graph at times up to $n_2(N)$ is connected with probability
tending to $1$ (minimum degree $>N/2$ forces connectivity). -/
theorem delayed_connected_tendsto (κ ε : ℝ) (hκ : 1 / 2 < κ) (hε : 0 < ε)
    (hκε : κ + ε < 1) (q : ℕ → ℝ) (hq0 : ∀ N, 0 ≤ q N) (hq1 : ∀ N, q N < 1)
    (ones : ∀ N : ℕ, Finset (Fin N)) (n : ℕ → ℕ) (hn : ∀ N, n N ≤ horizon κ ε q N) :
    Filter.Tendsto
      (fun N : ℕ => massOf
        (delayedChain (q N) (hq0 N) (hq1 N).le (n N) (State.completeInit N (ones N)))
        (Finset.univ.filter (fun s : State N => s.toSimpleGraph.Connected)))
      Filter.atTop (nhds 1) := by
  have hdel := delayed_min_degree_tendsto κ ε (by linarith) hε hκε q hq0 hq1 ones n hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdel tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    apply massOf_filter_mono_support
    intro s _ hP
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    apply connected_of_card_lt_two_mul_degree
    intro v
    have h := hP v
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ) < 2 * (s.toSimpleGraph.degree v : ℝ) := by nlinarith
    rw [Fintype.card_fin]
    exact_mod_cast this
  · exact Filter.Eventually.of_forall (fun N => by
      have h := massOf_le_massOf
        (delayedChain (q N) (hq0 N) (hq1 N).le (n N) (State.completeInit N (ones N)))
        (Finset.subset_univ (Finset.univ.filter (fun s : State N => s.toSimpleGraph.Connected)))
      rwa [massOf_univ] at h)

end OffendedVoterModel.Proof
