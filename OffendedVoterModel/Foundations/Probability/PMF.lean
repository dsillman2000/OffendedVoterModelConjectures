module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators ENNReal NNReal

public section

namespace OffendedVoterModel.Foundations.Probability

/-!
# Finite probability mass functions (generic library layer)

Reusable facts about iterating a `PMF` kernel on a finite type. Absorption is
handled with finite real sums only: no measures, no `infinitePi`. If every
non-absorbed state has probability at least $r>0$ of becoming absorbed in one
step, the non-absorbed mass decays geometrically.
-/

/-- The `n`-fold iterate of a `PMF` kernel, acting on a starting state. -/
@[expose] noncomputable def iterateKernel {α : Type*} (K : α → PMF α) : ℕ → α → PMF α
  | 0, a => PMF.pure a
  | n + 1, a => (iterateKernel K n a).bind K

/-- Consecutive blocks of kernel iterates compose under `bind`. -/
theorem iterateKernel_bind_iterateKernel {α : Type*} (K : α → PMF α)
    (s : α) (m n : ℕ) :
    (iterateKernel K m s).bind (iterateKernel K n) = iterateKernel K (m + n) s := by
  induction n with
  | zero => simp [iterateKernel]
  | succ n ih =>
      rw [show iterateKernel K (m + (n + 1)) s = (iterateKernel K (m + n) s).bind K by
        rw [show m + (n + 1) = (m + n) + 1 by omega]
        rfl]
      rw [← ih]
      exact (PMF.bind_bind (iterateKernel K m s) (iterateKernel K n) K).symm

/-- Sum of the real-valued probabilities of a finite set. -/
@[expose] noncomputable def massOf {α : Type*} [Fintype α] (p : PMF α) (s : Finset α) : ℝ :=
  ∑ a ∈ s, (p a).toReal

theorem massOf_nonneg {α : Type*} [Fintype α] (p : PMF α) (s : Finset α) : 0 ≤ massOf p s := by
  unfold massOf
  exact Finset.sum_nonneg fun a ha => ENNReal.toReal_nonneg

theorem massOf_le_massOf {α : Type*} [Fintype α] (p : PMF α) {s t : Finset α} (hst : s ⊆ t) :
    massOf p s ≤ massOf p t := by
  unfold massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun a _ _ => ENNReal.toReal_nonneg)

theorem massOf_univ {α : Type*} [Fintype α] (p : PMF α) : massOf p Finset.univ = 1 := by
  unfold massOf
  calc
    ∑ a ∈ Finset.univ, (p a).toReal = ∑ a : α, (p a).toReal := by simp
    _ = (∑ a : α, p a).toReal := by
      symm
      exact ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a)
    _ = (∑' a : α, p a).toReal := by rw [← tsum_fintype (L := SummationFilter.unconditional α) (f := fun a : α => p a)]
    _ = 1 := by rw [PMF.tsum_coe]; norm_num

/-- Union bound for finite mass. -/
theorem massOf_union_le {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α) (s t : Finset α) :
    massOf p (s ∪ t) ≤ massOf p s + massOf p t := by
  unfold massOf
  have h : s ∪ t = s ∪ (t \ s) := by ext a; simp
  rw [h, Finset.sum_union Finset.disjoint_sdiff]
  have hle : ∑ x ∈ t \ s, (p x).toReal ≤ ∑ x ∈ t, (p x).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun a _ _ => ENNReal.toReal_nonneg)
  linarith

/-- Absorbed and non-absorbed masses partition the total mass. -/
theorem massOf_add_compl {α : Type*} [Fintype α] (p : PMF α) (absorbed : α → Prop)
    [DecidablePred absorbed] :
    massOf p (Finset.univ.filter absorbed) +
      massOf p (Finset.univ.filter (fun a => ¬ absorbed a)) = 1 := by
  unfold massOf
  rw [Finset.sum_filter_add_sum_filter_not]
  simpa [massOf] using (massOf_univ p)

/-- Mass of an arbitrary finite set after a bind. -/
theorem massOf_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (K : α → PMF β) (s : Finset β) :
    massOf (p.bind K) s = ∑ x : α, (p x).toReal * massOf (K x) s := by
  unfold massOf
  simp only [PMF.bind_apply]
  calc
    ∑ a ∈ s, (∑' x : α, p x * K x a).toReal
        = ∑ a ∈ s, ∑ x : α, (p x * K x a).toReal := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [tsum_fintype (L := SummationFilter.unconditional α)]
            rw [ENNReal.toReal_sum (fun x hx =>
              ENNReal.mul_ne_top (PMF.apply_ne_top p x) (PMF.apply_ne_top (K x) a))]
    _ = ∑ x : α, ∑ a ∈ s, (p x).toReal * (K x a).toReal := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro a ha
            rw [ENNReal.toReal_mul]
    _ = ∑ x : α, (p x).toReal * ∑ a ∈ s, (K x a).toReal := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]

/-- Mass on a set fixed by the kernel is monotone in time. -/
theorem massOf_mono_of_fixed {α : Type*} [Fintype α] [DecidableEq α] (K : α → PMF α)
    (s : Finset α) (hfix : ∀ a ∈ s, K a = PMF.pure a) (a₀ : α) (n : ℕ) :
    massOf (iterateKernel K n a₀) s ≤ massOf (iterateKernel K (n + 1) a₀) s := by
  let p := iterateKernel K n a₀
  have hbind : massOf (p.bind K) s = ∑ x : α, (p x).toReal * massOf (K x) s :=
    massOf_bind p K s
  have hpoint : ∀ x : α, (p x).toReal * massOf (K x) s ≥
      (if x ∈ s then (p x).toReal else 0) := by
    intro x
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx]
      have hm : massOf (K x) s = 1 := by
        rw [hfix x hx]
        unfold massOf
        rw [Finset.sum_eq_single_of_mem x hx]
        · simp [PMF.pure_apply]
        · intro b hb hbx
          simp [PMF.pure_apply, hbx]
      rw [hm, mul_one]
    · rw [ite_eq_right hx]
      exact mul_nonneg ENNReal.toReal_nonneg (massOf_nonneg _ _)
  calc
    massOf (iterateKernel K n a₀) s = ∑ x : α, (if x ∈ s then (p x).toReal else 0) := by
      dsimp [p]
      unfold massOf
      rw [← show Finset.univ.filter (fun x : α => x ∈ s) = s by ext x; simp]
      rw [Finset.sum_filter]
      simp
    _ ≤ ∑ x : α, (p x).toReal * massOf (K x) s :=
      Finset.sum_le_sum fun x hx => hpoint x
    _ = massOf (iterateKernel K (n + 1) a₀) s := by
      rw [iterateKernel]
      dsimp [p] at hbind
      exact hbind.symm

/-- One-step mass of the absorbed set under a kernel fixed on absorbed states. -/
theorem massOf_bind_absorbed {α : Type*} [Fintype α] (K : α → PMF α)
    (absorbed : α → Prop) [DecidablePred absorbed]
    (_hfix : ∀ a, absorbed a → K a = pure a) (p : PMF α) :
    massOf (p.bind K) (Finset.univ.filter absorbed) =
      ∑ x : α, (p x).toReal * massOf (K x) (Finset.univ.filter absorbed) := by
  exact massOf_bind p K _
 /-- The non-absorbed mass decays by the factor `1-r` each step. -/
theorem nonAbsorbed_step_le {α : Type*} [Fintype α] (K : α → PMF α)
    (absorbed : α → Prop) [DecidablePred absorbed]
    (hfix : ∀ a, absorbed a → K a = pure a)
    (r : ℝ) (_hr1 : r ≤ 1)
    (hreach : ∀ a, ¬ absorbed a → r ≤ massOf (K a) (Finset.univ.filter absorbed))
    (p : PMF α) :
    massOf (p.bind K) (Finset.univ.filter (fun a => ¬ absorbed a)) ≤
      (1 - r) * massOf p (Finset.univ.filter (fun a => ¬ absorbed a)) := by
  have habs_new : massOf (p.bind K) (Finset.univ.filter absorbed) =
      ∑ x : α, (p x).toReal * massOf (K x) (Finset.univ.filter absorbed) :=
    massOf_bind_absorbed K absorbed hfix p
  have hsplit := massOf_add_compl (p.bind K) absorbed
  have hsplit_p := massOf_add_compl p absorbed
  have hmass_le_one : ∀ x, massOf (K x) (Finset.univ.filter absorbed) ≤ 1 := by
    intro x
    unfold massOf
    calc
      ∑ a ∈ Finset.univ.filter absorbed, (K x a).toReal
          ≤ ∑ a ∈ Finset.univ, (K x a).toReal := by
            exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun a _ _ => ENNReal.toReal_nonneg)
      _ = 1 := massOf_univ (K x)
  have hsum_le : massOf (p.bind K) (Finset.univ.filter absorbed) ≥
      massOf p (Finset.univ.filter absorbed) +
        r * massOf p (Finset.univ.filter (fun a => ¬ absorbed a)) := by
    rw [habs_new]
    have hpoint : ∀ x : α,
        (p x).toReal * massOf (K x) (Finset.univ.filter absorbed) ≥
          (if absorbed x then (p x).toReal else 0) +
            (if absorbed x then 0 else r * (p x).toReal) := by
      intro x
      by_cases hx : absorbed x
      · have hmass : massOf (pure x) (Finset.univ.filter absorbed) = 1 := by
          unfold massOf
          have hxmem : x ∈ Finset.univ.filter absorbed := by simp [hx]
          have hzero : ∀ b ∈ Finset.univ.filter absorbed, b ≠ x → ((PMF.pure x : PMF α) b).toReal = 0 := by
            intro b hb hbx
            simp [PMF.pure_apply, hbx]
          calc
            ∑ a ∈ Finset.univ.filter absorbed, ((PMF.pure x : PMF α) a).toReal
                = ((PMF.pure x : PMF α) x).toReal := Finset.sum_eq_single_of_mem x hxmem hzero
            _ = 1 := by simp [PMF.pure_apply]
        simp [hx, hfix x hx, hmass]
      · simp [hx]
        have hpx : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
        nlinarith [mul_le_mul_of_nonneg_left (hreach x hx) hpx]
    calc
      ∑ x : α, (p x).toReal * massOf (K x) (Finset.univ.filter absorbed)
          ≥ ∑ x : α, ((if absorbed x then (p x).toReal else 0) +
              (if absorbed x then 0 else r * (p x).toReal)) :=
            Finset.sum_le_sum fun x hx => hpoint x
      _ = massOf p (Finset.univ.filter absorbed) +
            r * massOf p (Finset.univ.filter (fun a => ¬ absorbed a)) := by
            unfold massOf
            simp only [Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_filter]
            · have hif : ∀ y : α, (if absorbed y then 0 else r * (p y).toReal) =
                  (if ¬ absorbed y then r * (p y).toReal else 0) := by
                intro y
                by_cases hy : absorbed y <;> simp [hy]
              simp_rw [hif]
              rw [← Finset.sum_filter]
              rw [← Finset.mul_sum]
  linarith

/-- If every non-absorbed state has uniformly positive one-step chance of
absorption, the non-absorbed mass tends to zero geometrically. -/
theorem prob_not_absorbed_tendsto_zero {α : Type*} [Fintype α] (K : α → PMF α)
    (absorbed : α → Prop) [DecidablePred absorbed]
    (hfix : ∀ a, absorbed a → K a = pure a)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hreach : ∀ a, ¬ absorbed a → r ≤ massOf (K a) (Finset.univ.filter absorbed))
    (a₀ : α) :
    Filter.Tendsto (fun n : ℕ => massOf (iterateKernel K n a₀) (Finset.univ.filter (fun a => ¬ absorbed a)))
      Filter.atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n => massOf (iterateKernel K n a₀) (Finset.univ.filter (fun a => ¬ absorbed a))
  have hstep : ∀ n, u (n + 1) ≤ (1 - r) * u n := by
    intro n
    dsimp [u]
    rw [iterateKernel]
    exact nonAbsorbed_step_le K absorbed hfix r hr1 hreach (iterateKernel K n a₀)
  have hu0 : 0 ≤ 1 - r := by linarith
  have hu1 : 1 - r < 1 := by linarith
  have hgeom : Filter.Tendsto (fun n : ℕ => (1 - r) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) hu1
  have hu_le : ∀ n, u n ≤ (1 - r) ^ n := by
    intro n
    induction n with
    | zero =>
        dsimp [u]
        rw [iterateKernel]
        calc
          massOf (PMF.pure a₀) (Finset.univ.filter (fun a => ¬ absorbed a))
              ≤ massOf (PMF.pure a₀) Finset.univ := massOf_le_massOf _ (by simp)
          _ = 1 := massOf_univ _
          _ = (1 - r) ^ 0 := by simp
    | succ n ih =>
        calc
          u (n + 1) ≤ (1 - r) * u n := hstep n
          _ ≤ (1 - r) * (1 - r) ^ n := mul_le_mul_of_nonneg_left ih hu0
          _ = (1 - r) ^ (n + 1) := by ring
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n => massOf_nonneg _ _
  exact squeeze_zero hu_nonneg hu_le hgeom

/-- The limiting distribution on absorbed states: mass at `a` is the supremum of
the absorbed mass at `a` over the chain. -/
@[expose] noncomputable def terminalPMF {α : Type*} [Fintype α] (K : α → PMF α)
    (absorbed : α → Prop) [DecidablePred absorbed] (a₀ : α) (a : α) : ℝ :=
  sSup ((fun n : ℕ => ((iterateKernel K n a₀) a).toReal) '' Set.univ)

/-! ### Uniform choice on a finite set -/

/-- The uniform PMF on a nonempty finite set. -/
@[expose] noncomputable def uniformOfFinset {α : Type*} [DecidableEq α] (s : Finset α)
    (h : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a => if a ∈ s then (s.card : ENNReal)⁻¹ else 0) s (by
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have h0 : (s.card : ENNReal) ≠ 0 := by
      exact_mod_cast h.card_pos.ne'
    exact ENNReal.mul_inv_cancel h0 ENNReal.coe_ne_top
  ) (by intro a ha; simp [ha])

private theorem sum_inv_card_eq_one {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    (∑ _e ∈ s, (s.card : ℝ)⁻¹) = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have h0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  exact mul_inv_cancel₀ h0

theorem uniformOfFinset_apply {α : Type*} [DecidableEq α] (s : Finset α) (h : s.Nonempty) (a : α) :
    (uniformOfFinset s h a).toReal = if a ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  unfold uniformOfFinset
  by_cases ha : a ∈ s <;> simp [ha]

theorem mem_support_uniformOfFinset {α : Type*} [DecidableEq α] (s : Finset α) (h : s.Nonempty) (a : α) :
    a ∈ (uniformOfFinset s h).support ↔ a ∈ s := by
  simp [uniformOfFinset]

/-- Mass of a finite set after binding the uniform choice with a kernel. -/
theorem massOf_uniformOfFinset_bind {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (s : Finset α) (hs : s.Nonempty) (K : α → PMF β) (t : Finset β) :
    massOf ((uniformOfFinset s hs).bind K) t =
      ∑ e ∈ s, (s.card : ℝ)⁻¹ * massOf (K e) t := by
  rw [massOf_bind]
  calc
    ∑ x : α, ((uniformOfFinset s hs) x).toReal * massOf (K x) t =
        ∑ x ∈ s, ((uniformOfFinset s hs) x).toReal * massOf (K x) t := by
      symm
      apply Finset.sum_subset (by simp)
      intro x _ hxs
      have hzero : (uniformOfFinset s hs x).toReal = 0 := by
        simp [uniformOfFinset, hxs]
      simp [hzero]
    _ = ∑ e ∈ s, (s.card : ℝ)⁻¹ * massOf (K e) t := by
      apply Finset.sum_congr rfl
      intro e he
      rw [uniformOfFinset_apply]
      simp [he]

/-- A pointwise lower bound on each branch is inherited by the uniform mixture. -/
theorem massOf_uniformOfFinset_bind_ge {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (s : Finset α) (hs : s.Nonempty) (K : α → PMF β) (t : Finset β) (r : ℝ)
    (hpoint : ∀ e ∈ s, r ≤ massOf (K e) t) :
    r ≤ massOf ((uniformOfFinset s hs).bind K) t := by
  rw [massOf_uniformOfFinset_bind]
  have hw : (∑ e ∈ s, (s.card : ℝ)⁻¹) = 1 := sum_inv_card_eq_one s hs
  calc
    r = ∑ e ∈ s, (s.card : ℝ)⁻¹ * r := by rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ ∑ e ∈ s, (s.card : ℝ)⁻¹ * massOf (K e) t := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_left (hpoint e he) (by positivity)

/-- A pointwise upper bound on each branch is inherited by the uniform mixture. -/
theorem massOf_uniformOfFinset_bind_le {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (s : Finset α) (hs : s.Nonempty) (K : α → PMF β) (t : Finset β) (r : ℝ)
    (hpoint : ∀ e ∈ s, massOf (K e) t ≤ r) :
    massOf ((uniformOfFinset s hs).bind K) t ≤ r := by
  rw [massOf_uniformOfFinset_bind]
  have hw : (∑ e ∈ s, (s.card : ℝ)⁻¹) = 1 := sum_inv_card_eq_one s hs
  calc
    ∑ e ∈ s, (s.card : ℝ)⁻¹ * massOf (K e) t ≤ ∑ e ∈ s, (s.card : ℝ)⁻¹ * r := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_left (hpoint e he) (by positivity)
    _ = r := by rw [← Finset.sum_mul, hw, one_mul]

/-- The finite mass equals the `toReal` of mathlib's outer-measure mass, with no
measurability instances required. -/
theorem massOf_eq_toOuterMeasure_toReal {α : Type*} [Fintype α] (p : PMF α) (s : Finset α) :
    massOf p s = (p.toOuterMeasure (s : Set α)).toReal := by
  rw [PMF.toOuterMeasure_apply_finset]
  unfold massOf
  rw [ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a)]

end OffendedVoterModel.Foundations.Probability
