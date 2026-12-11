module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import OffendedVoterModel.Foundations.RandomWalk.LazySSRW

open scoped BigOperators

public section

namespace OffendedVoterModel.Foundations.RandomWalk

/-!
# Finite spectral expansion of the killed lazy walk (generic library layer)

The discrete Dirichlet sine modes form an orthogonal basis for functions on the
interior $\{1,\dots,N-1\}$. This module expands the interior indicator in that
basis and propagates the expansion through iterates of `step`. Everything here
is a finite sum of real trigonometric values: there is no measure theory, no
Brownian motion, and no paper-specific constant.
-/

/-- `step` sends the zero function to zero. -/
theorem step_zero_apply (N : ℕ) (α : ℝ) (x : ℕ) :
    step N α (fun _ => (0 : ℝ)) x = 0 := by
  unfold step
  by_cases h : 0 < x ∧ x < N <;> simp [h]

/-- `step` is additive on functions. -/
theorem step_add_apply (N : ℕ) (α : ℝ) (f g : ℕ → ℝ) (x : ℕ) :
    step N α (fun y => f y + g y) x = step N α f x + step N α g x := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    ring
  · simp [h]

/-- `step` commutes with finite sums of functions. -/
theorem step_sum_apply {ι : Type*} (N : ℕ) (α : ℝ) (s : Finset ι)
    (f : ι → ℕ → ℝ) (x : ℕ) :
    step N α (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, step N α (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [step_zero_apply]
  | @insert a s ha ih =>
      rw [show (fun y => ∑ i ∈ insert a s, f i y) =
          (fun y => f a y + ∑ i ∈ s, f i y) by
        funext y
        simp [Finset.sum_insert ha]]
      rw [step_add_apply, ih]
      simp [Finset.sum_insert ha]

/-- The `n`-fold iterate of `step` sends the zero function to zero. -/
theorem step_iterate_zero_apply (N n : ℕ) (α : ℝ) (x : ℕ) :
    (step N α)^[n] (fun _ => (0 : ℝ)) x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [show (step N α)^[n] (fun _ : ℕ => (0 : ℝ)) = (fun _ => (0 : ℝ)) by
        funext y
        exact ih y]
      exact step_zero_apply N α x

/-- The `n`-fold iterate of `step` is additive on functions. -/
theorem step_iterate_add_apply (N n : ℕ) (α : ℝ) (f g : ℕ → ℝ) (x : ℕ) :
    (step N α)^[n] (fun y => f y + g y) x =
      (step N α)^[n] f x + (step N α)^[n] g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rw [show (step N α)^[n] (fun y => f y + g y) =
          (fun y => (step N α)^[n] f y + (step N α)^[n] g y) by
        funext y
        exact ih y]
      exact step_add_apply N α _ _ x

/-- The `n`-fold iterate of `step` commutes with finite sums of functions. -/
theorem step_iterate_sum_apply {ι : Type*} (N n : ℕ) (α : ℝ) (s : Finset ι)
    (f : ι → ℕ → ℝ) (x : ℕ) :
    (step N α)^[n] (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, (step N α)^[n] (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact step_iterate_zero_apply N n α x
  | @insert a s ha ih =>
      rw [show (fun y => ∑ i ∈ insert a s, f i y) =
          (fun y => f a y + ∑ i ∈ s, f i y) by
        funext y
        simp [Finset.sum_insert ha]]
      rw [step_iterate_add_apply, ih]
      simp [Finset.sum_insert ha]

/-- The `n`-fold iterate of `step` commutes with scalar multiplication. -/
theorem step_iterate_smul_apply (N n : ℕ) (α c : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    (step N α)^[n] (fun y => c * f y) x = c * (step N α)^[n] f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [show (step N α)^[n] (fun y => c * f y) =
          (fun y => c * (step N α)^[n] f y) by
        funext y
        exact ih y]
      exact step_smul_apply N α c _ x

/-- The sine mode is symmetric in the site and the mode index, on the interior. -/
theorem sinMode_comm (N k x : ℕ) (hk0 : 0 < k) (hkN : k < N)
    (hx0 : 0 < x) (hxN : x < N) :
    sinMode N k x = sinMode N x k := by
  simp only [sinMode, hk0, hkN, hx0, hxN, and_self, ite_true]
  congr 2
  ring

/-- For a site in `range N`, the sine mode agrees with the raw sine. -/
private theorem sinMode_of_lt (N k x : ℕ) (hx : x < N) :
    sinMode N k x = Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) := by
  by_cases hx0 : 0 < x
  · simp [sinMode, hx0, hx]
  · have hx_eq : x = 0 := by omega
    subst x
    simp [sinMode]

/-- Product-to-sum identity for sines. -/
private theorem sin_mul_sin_eq_cos_sub (a b : ℝ) :
    Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- The sum of $\cos(m\pi x/N)$ over $x=0,\dots,N-1$ is $0$ for positive even
$m<2N$ and $1$ for odd $m<2N$. -/
private theorem sum_cos_range (N m : ℕ) (hN : 0 < N) (hm : 0 < m) (hmN : m < 2 * N) :
    (∑ x ∈ Finset.range N, Real.cos ((m : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) =
      if m % 2 = 0 then 0 else 1 := by
  let a : ℝ := (m : ℝ) * Real.pi / (N : ℝ)
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hsinpos : 0 < Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ (show 0 < 2 * (N : ℝ) by positivity)]
      have hmR : (m : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hmN
      have hmul := mul_lt_mul_of_pos_right hmR Real.pi_pos
      nlinarith
  have hsum : Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) *
      (∑ x ∈ Finset.range N, Real.cos ((m : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) =
      Real.sin ((m : ℝ) * Real.pi / 2) *
        Real.cos ((m : ℝ) * Real.pi / 2 - (m : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    have h1 : a / 2 = (m : ℝ) * Real.pi / (2 * (N : ℝ)) := by
      dsimp [a]
      ring
    have h2 : ∀ x : ℕ, a * (x : ℝ) + 0 = (m : ℝ) * Real.pi * (x : ℝ) / (N : ℝ) := by
      intro x
      dsimp [a]
      field_simp [hNR]
      ring
    have h3 : (N : ℝ) * a / 2 = (m : ℝ) * Real.pi / 2 := by
      dsimp [a]
      field_simp [hNR]
    have h4 : ((N : ℝ) - 1) * a / 2 + 0 =
        (m : ℝ) * Real.pi / 2 - (m : ℝ) * Real.pi / (2 * (N : ℝ)) := by
      dsimp [a]
      field_simp [hNR]
      ring
    simpa [h1, h2, h3, h4] using (Real.sin_mul_sum_cos N a 0)
  by_cases heven : m % 2 = 0
  · have he : Even m := Nat.even_iff.mpr heven
    obtain ⟨j, hj⟩ := he
    rw [ite_eq_left heven]
    have hsin : Real.sin ((m : ℝ) * Real.pi / 2) = 0 := by
      rw [hj]
      push_cast
      rw [show ((j : ℝ) + j) * Real.pi / 2 = (j : ℝ) * Real.pi by ring]
      exact Real.sin_nat_mul_pi j
    have hfinal : Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) *
        (∑ x ∈ Finset.range N, Real.cos ((m : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) =
        Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) * 0 := by
      calc
        _ = Real.sin ((m : ℝ) * Real.pi / 2) *
            Real.cos ((m : ℝ) * Real.pi / 2 - (m : ℝ) * Real.pi / (2 * (N : ℝ))) := hsum
        _ = 0 := by rw [hsin, zero_mul]
        _ = Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) * 0 := by simp
    exact mul_left_cancel₀ (ne_of_gt hsinpos) hfinal
  · have hm1 : m % 2 = 1 := by omega
    obtain ⟨j, hj⟩ := Nat.odd_iff.mpr hm1
    rw [ite_eq_right heven]
    have hsin_j : Real.sin ((m : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ j := by
      rw [hj]
      push_cast
      rw [show ((2 : ℝ) * j + 1) * Real.pi / 2 = Real.pi / 2 + (j : ℝ) * Real.pi by ring]
      rw [Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
      ring
    have hcos_j : Real.cos ((m : ℝ) * Real.pi / 2 - (m : ℝ) * Real.pi / (2 * (N : ℝ))) =
        (-1 : ℝ) ^ j * Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) := by
      rw [hj]
      have hangle : ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 2 -
          ((2 * j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) =
          (Real.pi / 2 - ((2 * j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) +
            (j : ℝ) * Real.pi := by
        push_cast
        ring
      rw [hangle, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub]
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add]
      simp
    have hfinal : Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) *
        (∑ x ∈ Finset.range N, Real.cos ((m : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) =
        Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) * 1 := by
      calc
        _ = Real.sin ((m : ℝ) * Real.pi / 2) *
            Real.cos ((m : ℝ) * Real.pi / 2 - (m : ℝ) * Real.pi / (2 * (N : ℝ))) := hsum
        _ = ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j *
              Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ)))) := by rw [hsin_j, hcos_j]
        _ = Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) := by
          rw [← mul_assoc, hsq, one_mul]
        _ = Real.sin ((m : ℝ) * Real.pi / (2 * (N : ℝ))) * 1 := by ring
    exact mul_left_cancel₀ (ne_of_gt hsinpos) hfinal

/-- The sine mode at a site in `range N` equals the raw sine, and the product of
two modes is a difference of cosines. -/
private theorem sin_modes_mul_eq (N k l x : ℕ) (hx : x < N) :
    sinMode N k x * sinMode N l x =
      (Real.cos (((k : ℝ) - (l : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ)) -
       Real.cos (((k : ℝ) + (l : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ))) / 2 := by
  rw [sinMode_of_lt N k x hx, sinMode_of_lt N l x hx]
  rw [sin_mul_sin_eq_cos_sub]
  congr 2 <;> ring_nf

/-- Cosine is even in the difference of the two mode indices. -/
private theorem cos_diff_neg (N k l x : ℕ) :
    Real.cos (((k : ℝ) - (l : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ)) =
      Real.cos (((l : ℝ) - (k : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ)) := by
  rw [show ((k : ℝ) - (l : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ) =
      -(((l : ℝ) - (k : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ)) by ring]
  exact Real.cos_neg _

/-- Negative real subtraction matches the natural subtraction of mode indices. -/
private theorem cos_sub_cast (N k l x : ℕ) (h : k ≤ l) :
    Real.cos (((k : ℝ) - (l : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ)) =
      Real.cos (((l - k : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) := by
  rw [show ((k : ℝ) - (l : ℝ)) = -((l - k : ℕ) : ℝ) by
    rw [Nat.cast_sub h]
    ring]
  rw [show -((l - k : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ) =
      -(((l - k : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) by ring]
  exact Real.cos_neg _

/-- Real addition of casts matches the natural sum. -/
private theorem cos_sum_cast (N k l x : ℕ) :
    Real.cos (((k : ℝ) + (l : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ)) =
      Real.cos (((k + l : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) := by
  congr 1
  push_cast
  ring

/-- The two Dirichlet cosine sums agree when the modes have the same parity. -/
private theorem sum_cos_diff_eq_zero (N m₁ m₂ : ℕ) (hN : 0 < N)
    (hm₁ : 0 < m₁) (hm₁lt : m₁ < 2 * N)
    (hm₂ : 0 < m₂) (hm₂lt : m₂ < 2 * N)
    (hpar : m₁ % 2 = m₂ % 2) :
    (∑ x ∈ Finset.range N,
      (Real.cos ((m₁ : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) -
       Real.cos ((m₂ : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) / 2) = 0 := by
  calc
    (∑ x ∈ Finset.range N,
      (Real.cos ((m₁ : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) -
       Real.cos ((m₂ : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) / 2)
        = (∑ x ∈ Finset.range N,
            (Real.cos ((m₁ : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) -
             Real.cos ((m₂ : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)))) / 2 := by
          simp only [div_eq_mul_inv]
          rw [Finset.sum_mul]
    _ = ((∑ x ∈ Finset.range N, Real.cos ((m₁ : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) -
          (∑ x ∈ Finset.range N, Real.cos ((m₂ : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)))) / 2 := by
          rw [Finset.sum_sub_distrib]
    _ = 0 := by
          rw [sum_cos_range N m₁ hN hm₁ hm₁lt, sum_cos_range N m₂ hN hm₂ hm₂lt]
          rw [hpar]
          split <;> norm_num

/-- Squared sine modes sum to $N/2$. -/
private theorem sum_sin_sq_eq (N k : ℕ) (hN : 0 < N) (hk0 : 0 < k) (hklt : k < N) :
    (∑ x ∈ Finset.range N, sinMode N k x * sinMode N k x) = (N : ℝ) / 2 := by
  have hcos : (∑ x ∈ Finset.range N,
      Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) = 0 := by
    rw [sum_cos_range N (2 * k) hN (by omega) (by omega)]
    simp
  have hcos' : (∑ x ∈ Finset.range N,
      Real.cos (2 * (k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcos
  calc
    ∑ x ∈ Finset.range N, sinMode N k x * sinMode N k x
        = ∑ x ∈ Finset.range N,
            (1 - Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) / 2 := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxlt : x < N := Finset.mem_range.mp hx
          rw [sin_modes_mul_eq N k k x hxlt]
          rw [show ((k : ℝ) - (k : ℝ)) * Real.pi * (x : ℝ) / (N : ℝ) = 0 by ring,
            Real.cos_zero]
          congr 1
          push_cast
          ring_nf
    _ = (∑ x ∈ Finset.range N,
            (1 - Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)))) / 2 := by
          simp only [div_eq_mul_inv]
          rw [Finset.sum_mul]
    _ = ((N : ℝ) - 0) / 2 := by
          rw [Finset.sum_sub_distrib]
          simp [hcos']
    _ = (N : ℝ) / 2 := by ring

/-- Discrete Dirichlet orthogonality: the modes are orthogonal and have squared
norm $N/2$ on the interior. -/
theorem sum_sinMode_mul_sinMode (N k l : ℕ) (hN : 0 < N)
    (hk0 : 0 < k) (hklt : k < N) (hl0 : 0 < l) (hllt : l < N) :
    (∑ x ∈ Finset.range N, sinMode N k x * sinMode N l x) =
      if k = l then (N : ℝ) / 2 else 0 := by
  by_cases hkl : k = l
  · subst l
    rw [ite_eq_left rfl]
    exact sum_sin_sq_eq N k hN hk0 hklt
  · rw [ite_eq_right hkl]
    rcases lt_or_gt_of_ne hkl with hklt' | hlkt'
    · calc
        ∑ x ∈ Finset.range N, sinMode N k x * sinMode N l x
            = ∑ x ∈ Finset.range N,
                (Real.cos (((l - k : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) -
                 Real.cos (((k + l : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) / 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              have hxlt := Finset.mem_range.mp hx
              rw [sin_modes_mul_eq N k l x hxlt,
                cos_sub_cast N k l x (le_of_lt hklt'), cos_sum_cast N k l x]
        _ = 0 := sum_cos_diff_eq_zero N (l - k) (k + l) hN
              (by omega) (by omega) (by omega) (by omega) (by omega)
    · calc
        ∑ x ∈ Finset.range N, sinMode N k x * sinMode N l x
            = ∑ x ∈ Finset.range N,
                (Real.cos (((k - l : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) -
                 Real.cos (((k + l : ℕ) : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) / 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              have hxlt := Finset.mem_range.mp hx
              rw [sin_modes_mul_eq N k l x hxlt, cos_diff_neg N k l x,
                cos_sub_cast N l k x (le_of_lt hlkt'), cos_sum_cast N k l x]
        _ = 0 := sum_cos_diff_eq_zero N (k - l) (k + l) hN
              (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Orthogonality along the mode index: sum over the mode $k$ of the product of
two sine modes at sites $y$ and $x$. -/
private theorem sum_sinMode_comm_mul (N y x : ℕ) (hN : 0 < N) (hylt : y < N) (hxlt : x < N) :
    (∑ k ∈ Finset.range N, sinMode N k y * sinMode N k x) =
      if y = x ∧ 0 < y then (N : ℝ) / 2 else 0 := by
  by_cases hy0 : y = 0
  · subst y
    simp [sinMode]
  · have hy0' : 0 < y := Nat.pos_of_ne_zero hy0
    by_cases hx0 : x = 0
    · subst x
      simp [sinMode]
    · have hx0' : 0 < x := Nat.pos_of_ne_zero hx0
      calc
        ∑ k ∈ Finset.range N, sinMode N k y * sinMode N k x
            = ∑ k ∈ Finset.range N, sinMode N y k * sinMode N x k := by
              apply Finset.sum_congr rfl
              intro k hk
              have hklt : k < N := Finset.mem_range.mp hk
              by_cases hk0 : k = 0
              · subst k
                simp [sinMode]
              · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
                rw [sinMode_comm N k y hk0' hklt hy0' hylt,
                    sinMode_comm N k x hk0' hklt hx0' hxlt]
        _ = if y = x then (N : ℝ) / 2 else 0 := by
              rw [sum_sinMode_mul_sinMode N y x hN hy0' hylt hx0' hxlt]
        _ = if y = x ∧ 0 < y then (N : ℝ) / 2 else 0 := by
              by_cases h : y = x
              · subst x
                simp [hy0']
              · simp [h]

/-- The coefficient of mode $k$ in the sine expansion of the interior indicator. -/
@[expose] noncomputable def spectralCoeff (N k : ℕ) : ℝ :=
  (2 / (N : ℝ)) * ∑ x ∈ Finset.range N, sinMode N k x

/-- The interior indicator expands exactly in the finite sine basis. -/
theorem interiorIndicator_eq_sum_sinMode (N x : ℕ) :
    interiorIndicator N x = ∑ k ∈ Finset.range N, spectralCoeff N k * sinMode N k x := by
  by_cases hN : 0 < N
  · by_cases hx0 : 0 < x
    · by_cases hxlt : x < N
      · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
        have hsingle : (∑ y ∈ Finset.range N,
            (if y = x ∧ 0 < y then (N : ℝ) / 2 else 0)) = (N : ℝ) / 2 := by
          rw [Finset.sum_eq_single x]
          · simp [hx0]
          · intro y hy hyx
            simp [hyx]
          · intro hxnot
            exact (hxnot (Finset.mem_range.mpr hxlt)).elim
        calc
          interiorIndicator N x = 1 := by simp [interiorIndicator, hx0, hxlt]
          _ = (2 / (N : ℝ)) * ((N : ℝ) / 2) := by field_simp [hN0]
          _ = (2 / (N : ℝ)) * (∑ y ∈ Finset.range N,
                (if y = x ∧ 0 < y then (N : ℝ) / 2 else 0)) := by rw [hsingle]
          _ = (2 / (N : ℝ)) * (∑ y ∈ Finset.range N,
                ∑ k ∈ Finset.range N, sinMode N k y * sinMode N k x) := by
              congr 1
              apply Finset.sum_congr rfl
              intro y hy
              rw [sum_sinMode_comm_mul N y x hN (Finset.mem_range.mp hy) hxlt]
          _ = (2 / (N : ℝ)) * (∑ k ∈ Finset.range N,
                ∑ y ∈ Finset.range N, sinMode N k y * sinMode N k x) := by
              congr 1
              rw [Finset.sum_comm]
          _ = (2 / (N : ℝ)) * (∑ k ∈ Finset.range N,
                (∑ y ∈ Finset.range N, sinMode N k y) * sinMode N k x) := by
              congr 1
              apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.sum_mul]
          _ = ∑ k ∈ Finset.range N,
                ((2 / (N : ℝ)) * (∑ y ∈ Finset.range N, sinMode N k y)) * sinMode N k x := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k hk
              ring
          _ = ∑ k ∈ Finset.range N, spectralCoeff N k * sinMode N k x := by
              rfl
      · rw [show interiorIndicator N x = 0 by simp [interiorIndicator, show ¬ x < N by omega]]
        symm
        apply Finset.sum_eq_zero
        intro k hk
        simp [sinMode, show ¬ (0 < x ∧ x < N) by omega]
    · have hx_eq : x = 0 := by omega
      subst x
      simp [interiorIndicator, sinMode, spectralCoeff]
  · have hN_eq : N = 0 := by omega
    subst N
    simp [interiorIndicator, sinMode, spectralCoeff]

/-- The sine-mode sum equals the raw Dirichlet sine sum. -/
private theorem sum_sinMode_eq_sum_sin (N k : ℕ) :
    (∑ x ∈ Finset.range N, sinMode N k x) =
      ∑ x ∈ Finset.range N, Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) := by
  apply Finset.sum_congr rfl
  intro x hx
  exact sinMode_of_lt N k x (Finset.mem_range.mp hx)

/-- Dirichlet's product identity for the sine sum. -/
private theorem sin_half_mul_sum_sin (N k : ℕ) (hN : 0 < N) :
    Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) *
      (∑ x ∈ Finset.range N, Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) =
    Real.sin ((k : ℝ) * Real.pi / 2) *
      Real.sin ((k : ℝ) * Real.pi / 2 - (k : ℝ) * Real.pi / (2 * (N : ℝ))) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  let a : ℝ := (k : ℝ) * Real.pi / (N : ℝ)
  have h1 : a / 2 = (k : ℝ) * Real.pi / (2 * (N : ℝ)) := by
    dsimp [a]
    ring
  have h2 : ∀ x : ℕ, a * (x : ℝ) + 0 = (k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ) := by
    intro x
    dsimp [a]
    field_simp [hNR]
    ring
  have h3 : (N : ℝ) * a / 2 = (k : ℝ) * Real.pi / 2 := by
    dsimp [a]
    field_simp [hNR]
  have h4 : ((N : ℝ) - 1) * a / 2 + 0 =
      (k : ℝ) * Real.pi / 2 - (k : ℝ) * Real.pi / (2 * (N : ℝ)) := by
    dsimp [a]
    field_simp [hNR]
    ring
  simpa [h1, h2, h3, h4] using (Real.sin_mul_sum_sin N a 0)

/-- Positivity of the sine half-angle factor. -/
private theorem sin_half_pos (N k : ℕ) (hN : 0 < N) (hk0 : 0 < k) (hk2N : k < 2 * N) :
    0 < Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (show 0 < 2 * (N : ℝ) by positivity)]
    have hkR : (k : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hk2N
    have hmul := mul_lt_mul_of_pos_right hkR Real.pi_pos
    nlinarith

/-- Even modes have coefficient zero. -/
theorem spectralCoeff_even (N k : ℕ) (hN : 0 < N) (hk0 : 0 < k) (hklt : k < N)
    (hkeven : k % 2 = 0) : spectralCoeff N k = 0 := by
  unfold spectralCoeff
  rw [sum_sinMode_eq_sum_sin]
  have hprod := sin_half_mul_sum_sin N k hN
  have hpos := sin_half_pos N k hN hk0 (by omega)
  obtain ⟨j, hj⟩ := Nat.even_iff.mpr hkeven
  have hsin : Real.sin ((k : ℝ) * Real.pi / 2) = 0 := by
    rw [hj]
    push_cast
    rw [show ((j : ℝ) + j) * Real.pi / 2 = (j : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi j
  rw [hsin, zero_mul] at hprod
  have hprod' : Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) *
      (∑ x ∈ Finset.range N, Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) =
      Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) * 0 := by
    simpa using hprod
  have hsum : (∑ x ∈ Finset.range N,
      Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) = 0 :=
    mul_left_cancel₀ (ne_of_gt hpos) hprod'
  rw [hsum, mul_zero]

/-- Odd modes have a closed coefficient in terms of a tangent. -/
theorem spectralCoeff_odd (N k : ℕ) (hN : 0 < N) (hk0 : 0 < k) (hklt : k < N)
    (hkodd : k % 2 = 1) :
    spectralCoeff N k =
      (2 / (N : ℝ)) * Real.tan (((N - k : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) := by
  unfold spectralCoeff
  rw [sum_sinMode_eq_sum_sin]
  have hprod := sin_half_mul_sum_sin N k hN
  have hpos := sin_half_pos N k hN hk0 (by omega)
  obtain ⟨j, hj⟩ := Nat.odd_iff.mpr hkodd
  have hsin : Real.sin ((k : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ j := by
    rw [hj]
    push_cast
    rw [show ((2 : ℝ) * j + 1) * Real.pi / 2 = Real.pi / 2 + (j : ℝ) * Real.pi by ring]
    rw [Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    ring
  have hsinsub : Real.sin ((k : ℝ) * Real.pi / 2 -
      (k : ℝ) * Real.pi / (2 * (N : ℝ))) =
      (-1 : ℝ) ^ j * Real.cos ((k : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    rw [hj]
    have hangle : ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 2 -
        ((2 * j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) =
        (Real.pi / 2 - ((2 * j + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) +
          (j : ℝ) * Real.pi := by
      push_cast
      ring
    rw [hangle, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add]
    simp
  have hsum_cos : (∑ x ∈ Finset.range N,
      Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) =
      Real.cos ((k : ℝ) * Real.pi / (2 * (N : ℝ))) /
        Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    have hprod' : Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) *
        (∑ x ∈ Finset.range N, Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ))) =
        Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) *
          (Real.cos ((k : ℝ) * Real.pi / (2 * (N : ℝ))) /
            Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ)))) := by
      calc
        _ = Real.sin ((k : ℝ) * Real.pi / 2) *
            Real.sin ((k : ℝ) * Real.pi / 2 - (k : ℝ) * Real.pi / (2 * (N : ℝ))) := hprod
        _ = ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j *
              Real.cos ((k : ℝ) * Real.pi / (2 * (N : ℝ)))) := by rw [hsin, hsinsub]
        _ = Real.cos ((k : ℝ) * Real.pi / (2 * (N : ℝ))) := by
          rw [← mul_assoc, hsq, one_mul]
        _ = Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) *
              (Real.cos ((k : ℝ) * Real.pi / (2 * (N : ℝ))) /
                Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ)))) := by
          field_simp [ne_of_gt hpos]
    exact mul_left_cancel₀ (ne_of_gt hpos) hprod'
  rw [hsum_cos]
  have htan : Real.cos ((k : ℝ) * Real.pi / (2 * (N : ℝ))) /
      Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) =
      Real.tan (((N - k : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    have hY : ((N - k : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) =
        Real.pi / 2 - (k : ℝ) * Real.pi / (2 * (N : ℝ)) := by
      rw [Nat.cast_sub (by omega : k ≤ N)]
      field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hN)]
    rw [hY, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  rw [htan]

/-- The exact finite spectral expansion of the survival probability. -/
theorem survProb_eq_spectral_sum (N : ℕ) (α : ℝ) (n x : ℕ) :
    survProb N α n x =
      ∑ k ∈ Finset.range N, spectralCoeff N k * (eigval N k α) ^ n * sinMode N k x := by
  unfold survProb
  rw [show interiorIndicator N =
      (fun y => ∑ k ∈ Finset.range N, spectralCoeff N k * sinMode N k y) by
    funext y
    exact interiorIndicator_eq_sum_sinMode N y]
  rw [step_iterate_sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [step_iterate_smul_apply]
  rw [step_iterate_sinMode]
  ring

/-- At the midpoint of an even-sized interval, only odd modes survive. -/
private theorem sinMode_midpoint_even (M k : ℕ) (hM : 0 < M) (hkeven : k % 2 = 0) :
    sinMode (2 * M) k M = 0 := by
  have hMlt : M < 2 * M := by omega
  rw [sinMode_of_lt (2 * M) k M hMlt]
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  obtain ⟨j, hj⟩ := Nat.even_iff.mpr hkeven
  rw [hj]
  push_cast
  rw [show ((j : ℝ) + j) * Real.pi * (M : ℝ) / (2 * (M : ℝ)) =
      (j : ℝ) * Real.pi by
    field_simp [hMR]
    ring]
  exact Real.sin_nat_mul_pi j

/-- At the midpoint, mode $2j+1$ has sign $(-1)^j$. -/
private theorem sinMode_midpoint_odd (M j : ℕ) (hj : j < M) :
    sinMode (2 * M) (2 * j + 1) M = (-1 : ℝ) ^ j := by
  have hM : 0 < M := by omega
  have hMlt : M < 2 * M := by omega
  rw [sinMode_of_lt (2 * M) (2 * j + 1) M hMlt]
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  rw [show ((2 * j + 1 : ℕ) : ℝ) * Real.pi * (M : ℝ) / ((2 * M : ℕ) : ℝ) =
      ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 2 by
    field_simp [hMR]
    push_cast
    ring]
  rw [show ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 + (j : ℝ) * Real.pi by
    push_cast
    ring]
  rw [Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
  ring

/-- The survival probability at the midpoint of an even interval is an alternating
sum over the odd sine modes. -/
theorem survProb_midpoint_even (M : ℕ) (α : ℝ) (n : ℕ) (hM : 0 < M) :
    survProb (2 * M) α n M =
      ∑ j ∈ Finset.range M,
        spectralCoeff (2 * M) (2 * j + 1) * (eigval (2 * M) (2 * j + 1) α) ^ n *
          (-1 : ℝ) ^ j := by
  rw [survProb_eq_spectral_sum]
  let f : ℕ → ℝ := fun k =>
    spectralCoeff (2 * M) k * (eigval (2 * M) k α) ^ n * sinMode (2 * M) k M
  let g : ℕ → ℝ := fun j =>
    spectralCoeff (2 * M) (2 * j + 1) * (eigval (2 * M) (2 * j + 1) α) ^ n *
      (-1 : ℝ) ^ j
  have hfilter : (∑ k ∈ Finset.range (2 * M), f k) =
      ∑ k ∈ (Finset.range (2 * M)).filter (fun k => k % 2 = 1), f k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkodd : k % 2 = 1
    · simp [hkodd]
    · have hkeven : k % 2 = 0 := by omega
      simp [hkodd]
      dsimp [f]
      rw [sinMode_midpoint_even M k hM hkeven]
      ring
  have hbij : (∑ k ∈ (Finset.range (2 * M)).filter (fun k => k % 2 = 1), f k) =
      ∑ j ∈ Finset.range M, g j := by
    refine Finset.sum_bij'
      (s := (Finset.range (2 * M)).filter (fun k => k % 2 = 1))
      (t := Finset.range M) (f := f) (g := g)
      (fun k _ => k / 2) (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      dsimp [f, g]
      have hk_eq : 2 * (k / 2) + 1 = k := by omega
      have hdiv : (2 * (k / 2) + 1) / 2 = k / 2 := by omega
      rw [← hk_eq]
      rw [hdiv]
      rw [sinMode_midpoint_odd M (k / 2) (by omega)]
  rw [hfilter, hbij]

end OffendedVoterModel.Foundations.RandomWalk
