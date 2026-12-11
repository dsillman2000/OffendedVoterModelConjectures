module

public import OffendedVoterModel.Foundations.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

open scoped BigOperators ENNReal

public section

namespace OffendedVoterModel.Foundations.Probability

/-!
# Finite expectations (generic library layer)

Real-valued expectations under a `PMF` on a finite type, with the bind/pure rules and the
exponential Markov (Chernoff) inequality used for supermartingale-style tail bounds.
-/

/-- The expectation of `f` under a `PMF` on a finite type. -/
@[expose] noncomputable def expect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (p a).toReal * f a

theorem expect_pure {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    expect (PMF.pure a) f = f a := by
  unfold expect
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · simp

theorem expect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    expect p (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul]
  have := massOf_univ p
  unfold massOf at this
  rw [this, one_mul]

theorem expect_mono {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    expect p f ≤ expect p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

theorem expect_nonneg {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ expect p f :=
  Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (h a)

theorem expect_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    expect p (fun a => c * f a) = c * expect p f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem expect_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (K : α → PMF β)
    (f : β → ℝ) :
    expect (p.bind K) f = ∑ x : α, (p x).toReal * expect (K x) f := by
  unfold expect
  simp only [PMF.bind_apply]
  calc
    ∑ b : β, (∑' x : α, p x * K x b).toReal * f b
        = ∑ b : β, ∑ x : α, (p x).toReal * ((K x b).toReal * f b) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [tsum_fintype (L := SummationFilter.unconditional α)]
          rw [ENNReal.toReal_sum (fun x _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top p x) (PMF.apply_ne_top (K x) b))]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [ENNReal.toReal_mul]
          ring
    _ = ∑ x : α, ∑ b : β, (p x).toReal * ((K x b).toReal * f b) := Finset.sum_comm
    _ = ∑ x : α, (p x).toReal * ∑ b : β, (K x b).toReal * f b := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]

/-- Expectation after binding the uniform choice on a finite set with a kernel. -/
theorem expect_uniformOfFinset_bind {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (s : Finset α) (hs : s.Nonempty) (K : α → PMF β) (f : β → ℝ) :
    expect ((uniformOfFinset s hs).bind K) f = ∑ e ∈ s, (s.card : ℝ)⁻¹ * expect (K e) f := by
  rw [expect_bind]
  calc
    ∑ x : α, ((uniformOfFinset s hs) x).toReal * expect (K x) f =
        ∑ x ∈ s, ((uniformOfFinset s hs) x).toReal * expect (K x) f := by
      symm
      apply Finset.sum_subset (by simp)
      intro x _ hxs
      have hzero : (uniformOfFinset s hs x).toReal = 0 := by
        simp [uniformOfFinset, hxs]
      simp [hzero]
    _ = ∑ e ∈ s, (s.card : ℝ)⁻¹ * expect (K e) f := by
      apply Finset.sum_congr rfl
      intro e he
      rw [uniformOfFinset_apply]
      simp [he]

/-- Expectation is additive. -/
theorem expect_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun a => f a + g a) = expect p f + expect p g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Expectation is additive in the negative direction. -/
theorem expect_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun a => f a - g a) = expect p f - expect p g := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Matrix-valued expectation, entrywise. -/
@[expose] noncomputable def expectMatrix {α : Type*} [Fintype α] {N : ℕ}
    (μ : PMF α) (f : α → Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => expect μ (fun a => f a i j)

/-- Expectation of a constant function. -/
theorem expectMatrix_const {α : Type*} [Fintype α] {N : ℕ}
    (μ : PMF α) (M : Matrix (Fin N) (Fin N) ℝ) :
    expectMatrix μ (fun _ => M) = M := by
  ext i j
  simp [expectMatrix, expect_const]

/-- `expectMatrix` is the finite weighted matrix sum. -/
theorem expectMatrix_eq_sum {α : Type*} [Fintype α] {N : ℕ}
    (μ : PMF α) (f : α → Matrix (Fin N) (Fin N) ℝ) :
    expectMatrix μ f = ∑ a, (μ a).toReal • f a := by
  ext i j
  simp [expectMatrix, expect, Matrix.sum_apply]

/-- `expectMatrix` is additive. -/
theorem expectMatrix_add {α : Type*} [Fintype α] {N : ℕ}
    (μ : PMF α) (f g : α → Matrix (Fin N) (Fin N) ℝ) :
    expectMatrix μ (fun a => f a + g a) = expectMatrix μ f + expectMatrix μ g := by
  rw [expectMatrix_eq_sum, expectMatrix_eq_sum, expectMatrix_eq_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_add]

/-- `expectMatrix` commutes with scalar multiplication. -/
theorem expectMatrix_smul {α : Type*} [Fintype α] {N : ℕ}
    (μ : PMF α) (c : ℝ) (f : α → Matrix (Fin N) (Fin N) ℝ) :
    expectMatrix μ (fun a => c • f a) = c • expectMatrix μ f := by
  rw [expectMatrix_eq_sum, expectMatrix_eq_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_comm]

/-- `expectMatrix` is additive in the negative direction. -/
theorem expectMatrix_sub {α : Type*} [Fintype α] {N : ℕ}
    (μ : PMF α) (f g : α → Matrix (Fin N) (Fin N) ℝ) :
    expectMatrix μ (fun a => f a - g a) = expectMatrix μ f - expectMatrix μ g := by
  ext i j
  simp [expectMatrix, expect_sub]

/-- Expectation is additive over a finite sum of functions. -/
theorem expect_sum {α ι : Type*} [Fintype α] [Fintype ι] (p : PMF α) (f : ι → α → ℝ) :
    expect p (fun a => ∑ i, f i a) = ∑ i, expect p (f i) := by
  unfold expect
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- Left multiplication passes through `expectMatrix`. -/
theorem expectMatrix_mul_left {α : Type*} [Fintype α] {N : ℕ}
    (μ : PMF α) (M : Matrix (Fin N) (Fin N) ℝ) (f : α → Matrix (Fin N) (Fin N) ℝ) :
    expectMatrix μ (fun a => M * f a) = M * expectMatrix μ f := by
  rw [expectMatrix_eq_sum, expectMatrix_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_smul]

/-- Right multiplication passes through `expectMatrix`. -/
theorem expectMatrix_mul_right {α : Type*} [Fintype α] {N : ℕ}
    (μ : PMF α) (M : Matrix (Fin N) (Fin N) ℝ) (f : α → Matrix (Fin N) (Fin N) ℝ) :
    expectMatrix μ (fun a => f a * M) = expectMatrix μ f * M := by
  rw [expectMatrix_eq_sum, expectMatrix_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.smul_mul]

/-- Mass of an event is the expectation of its indicator. -/
theorem massOf_filter_eq_expect {α : Type*} [Fintype α] (p : PMF α) (P : α → Prop)
    [DecidablePred P] :
    massOf p (Finset.univ.filter P) = expect p (fun a => if P a then 1 else 0) := by
  unfold massOf expect
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by split_ifs with h <;> simp [h]

/-- Event masses are monotone for events ordered on the support. -/
theorem massOf_filter_mono_support {α : Type*} [Fintype α] (p : PMF α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x ∈ p.support, P x → Q x) :
    massOf p (Finset.univ.filter P) ≤ massOf p (Finset.univ.filter Q) := by
  unfold massOf
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ p.support
  · by_cases hP : P x
    · simp [hP, h x hx hP]
    · simp only [hP, ↓reduceIte]
      split_ifs <;> simp
  · have : p x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [this]

/-- Exponential Markov inequality for a lower tail. -/
theorem massOf_lt_le_exp_mul_expect {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) (m l : ℝ)
    (hl : 0 ≤ l) [DecidablePred fun a => g a < m] :
    massOf p (Finset.univ.filter (fun a => g a < m)) ≤
      Real.exp (l * m) * expect p (fun a => Real.exp (-(l * g a))) := by
  rw [massOf_filter_eq_expect, ← expect_const_mul]
  apply expect_mono
  intro a
  split_ifs with h
  · have : 1 ≤ Real.exp (l * m) * Real.exp (-(l * g a)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    linarith
  · exact (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Markov's inequality for a nonnegatively valued function. -/
theorem massOf_ge_le_expect_div {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ)
    (hf : ∀ a, 0 ≤ f a) (hc : 0 < c) [DecidablePred fun a => c ≤ f a] :
    massOf p (Finset.univ.filter (fun a => c ≤ f a)) ≤ expect p f / c := by
  rw [le_div_iff₀ hc, mul_comm, massOf_filter_eq_expect, ← expect_const_mul]
  apply expect_mono
  intro a
  split_ifs with h
  · linarith
  · simpa using hf a

/-- The finite expectation agrees with mathlib's Bochner expectation under
`p.toMeasure` when the ambient instances are available. -/
theorem expect_eq_integral [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ℝ) :
    expect p f = ∫ a, f a ∂p.toMeasure := by
  rw [PMF.integral_eq_sum]
  unfold expect
  simp [smul_eq_mul]

end OffendedVoterModel.Foundations.Probability
