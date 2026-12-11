module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

namespace OffendedVoterModel.Proof

/-!
# Survival series for the offended voter model (EHS26)

Paper-specific analytic layer. Equation (3.1) of Eichhorn–Hermann–Seiler gives the
survival function of the simple random walk killed at $0$ and $N$:

$$S(x) = \frac4\pi \sum_{j\ge 0} \frac{(-1)^j}{2j+1}
  e^{-\frac{\pi^2}{2}(2j+1)^2 x}.$$

The published paper prints $(j+1)^2$ in place of $(2j+1)^2$; that printed series is
`b x` below. Only the odd Dirichlet modes survive at the midpoint, so the intended
function is `S`, not `b`. We keep both and prove the strict gap `S (1/2) > b (1/2)`
without any numerical approximation.

These definitions are the right-hand side of Conjecture 4.2 and of Theorem 3.1;
neither the stochastic dynamics nor the conjecture itself is formalized here.
-/

/-- Magnitude of the $j$-th term of the corrected survival series $S(x)$. -/
@[expose] noncomputable def sAbs (x : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x) /
    ((2 * j + 1 : ℕ) : ℝ)

/-- Magnitude of the $j$-th term of the printed (typo) series $b(x)$. -/
@[expose] noncomputable def bAbs (x : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(Real.pi ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 * x) /
    ((2 * j + 1 : ℕ) : ℝ)

/-- $j$-th signed term of the corrected series (without the $4/\pi$ prefactor). -/
@[expose] noncomputable def sTerm (x : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) *
    Real.exp (-(Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x)

/-- $j$-th signed term of the printed series (without the $4/\pi$ prefactor). -/
@[expose] noncomputable def bTerm (x : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) *
    Real.exp (-(Real.pi ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 * x)

/-- Intended survival function $S(x)$ of Conjecture 4.2 and Theorem 3.1. -/
@[expose] noncomputable def S (x : ℝ) : ℝ :=
  (4 / Real.pi) * ∑' j : ℕ, sTerm x j

/-- Printed series $b(x)$ with the mistaken $(j+1)^2$ exponent. -/
@[expose] noncomputable def b (x : ℝ) : ℝ :=
  (4 / Real.pi) * ∑' j : ℕ, bTerm x j

/-- Generic alternating-series bounds: for an antitone summable sequence, even partial
sums lie below the infinite sum and odd partial sums lie above it. -/
theorem alternating_le_tsum_of_even {a : ℕ → ℝ} (ha_anti : Antitone a)
    (hsum : Summable a) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n), (-1 : ℝ) ^ j * a j) ≤
      ∑' j : ℕ, (-1 : ℝ) ^ j * a j := by
  exact Antitone.alternating_series_le_tendsto (E := ℝ)
    (Summable.tendsto_alternating_series_tsum (E := ℝ) hsum) ha_anti n

/-- Generic alternating-series bounds: odd partial sums are upper bounds. -/
theorem tsum_le_alternating_of_odd {a : ℕ → ℝ} (ha_anti : Antitone a)
    (hsum : Summable a) (n : ℕ) :
    (∑' j : ℕ, (-1 : ℝ) ^ j * a j) ≤
      ∑ j ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ j * a j := by
  exact Antitone.tendsto_le_alternating_series (E := ℝ)
    (Summable.tendsto_alternating_series_tsum (E := ℝ) hsum) ha_anti n

private lemma exp_bound_s {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.exp (-(Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x) ≤
      Real.exp (-(Real.pi ^ 2 / 2) * x) ^ (j + 1) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have hj : (j : ℝ) + 1 ≤ (2 * (j : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (2 * (j : ℝ))]
  have hcx : 0 ≤ (Real.pi ^ 2 / 2) * x := by positivity
  have hneg : -((Real.pi ^ 2 / 2) * x) ≤ 0 := by linarith
  have hmul := mul_le_mul_of_nonpos_left hj hneg
  nlinarith

private lemma exp_bound_b {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.exp (-(Real.pi ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 * x) ≤
      Real.exp (-(Real.pi ^ 2 / 2) * x) ^ (j + 1) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have hj : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [sq_nonneg (((j : ℝ) + 1 : ℝ))]
  have hcx : 0 ≤ (Real.pi ^ 2 / 2) * x := by positivity
  have hneg : -((Real.pi ^ 2 / 2) * x) ≤ 0 := by linarith
  have hmul := mul_le_mul_of_nonpos_left hj hneg
  nlinarith

private lemma inv_odd_le_one (j : ℕ) :
    (((2 * j + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
  apply inv_le_one_of_one_le₀
  norm_num

private lemma pow_succ_le_self {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    r ^ (j + 1) ≤ r ^ j := by
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg hr0 j) hr1

private lemma exp_ratio_lt_one {x : ℝ} (hx : 0 < x) :
    Real.exp (-(Real.pi ^ 2 / 2) * x) < 1 := by
  rw [Real.exp_lt_one_iff]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  nlinarith

private lemma sAbs_le_geometric {x : ℝ} (hx : 0 < x) (j : ℕ) :
    sAbs x j ≤ Real.exp (-(Real.pi ^ 2 / 2) * x) ^ j := by
  unfold sAbs
  rw [div_eq_mul_inv]
  exact le_trans (mul_le_mul (exp_bound_s hx j) (inv_odd_le_one j)
    (inv_nonneg.mpr (by positivity)) (pow_nonneg (Real.exp_pos _).le (j + 1)))
    (by simpa using pow_succ_le_self (Real.exp_pos _).le (exp_ratio_lt_one hx).le j)

private lemma bAbs_le_geometric {x : ℝ} (hx : 0 < x) (j : ℕ) :
    bAbs x j ≤ Real.exp (-(Real.pi ^ 2 / 2) * x) ^ j := by
  unfold bAbs
  rw [div_eq_mul_inv]
  exact le_trans (mul_le_mul (exp_bound_b hx j) (inv_odd_le_one j)
    (inv_nonneg.mpr (by positivity)) (pow_nonneg (Real.exp_pos _).le (j + 1)))
    (by simpa using pow_succ_le_self (Real.exp_pos _).le (exp_ratio_lt_one hx).le j)

theorem summable_sAbs {x : ℝ} (hx : 0 < x) : Summable (sAbs x) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one
    (Real.exp_pos _).le (exp_ratio_lt_one hx))
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold sAbs; positivity)]
  exact sAbs_le_geometric hx j

theorem summable_bAbs {x : ℝ} (hx : 0 < x) : Summable (bAbs x) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one
    (Real.exp_pos _).le (exp_ratio_lt_one hx))
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold bAbs; positivity)]
  exact bAbs_le_geometric hx j

theorem sTerm_eq (x : ℝ) (j : ℕ) : sTerm x j = (-1 : ℝ) ^ j * sAbs x j := by
  unfold sTerm sAbs
  ring

theorem bTerm_eq (x : ℝ) (j : ℕ) : bTerm x j = (-1 : ℝ) ^ j * bAbs x j := by
  unfold bTerm bAbs
  ring

theorem sAbs_antitone {x : ℝ} (hx : 0 < x) : Antitone (sAbs x) := by
  intro j k hjk
  unfold sAbs
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hjk' : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
  have hden : (((2 * k + 1 : ℕ) : ℝ)⁻¹) ≤ (((2 * j + 1 : ℕ) : ℝ)⁻¹) := by
    apply (inv_le_inv₀ (by positivity : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ))).2
    norm_num
    linarith
  have hexp : Real.exp (-(Real.pi ^ 2 / 2) * ((2 * k + 1 : ℕ) : ℝ) ^ 2 * x) ≤
      Real.exp (-(Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x) := by
    apply Real.exp_le_exp.mpr
    have hj : ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      norm_num
      nlinarith
    have hcx : 0 ≤ (Real.pi ^ 2 / 2) * x := by positivity
    have hneg : -((Real.pi ^ 2 / 2) * x) ≤ 0 := by linarith
    have hmul := mul_le_mul_of_nonpos_left hj hneg
    nlinarith
  exact mul_le_mul hexp hden (inv_nonneg.mpr (by positivity)) (Real.exp_pos _).le

theorem bAbs_antitone {x : ℝ} (hx : 0 < x) : Antitone (bAbs x) := by
  intro j k hjk
  unfold bAbs
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hden : (((2 * k + 1 : ℕ) : ℝ)⁻¹) ≤ (((2 * j + 1 : ℕ) : ℝ)⁻¹) := by
    apply (inv_le_inv₀ (by positivity : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ))).2
    norm_num
    have hjk' : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
    linarith
  have hexp : Real.exp (-(Real.pi ^ 2 / 2) * ((k + 1 : ℕ) : ℝ) ^ 2 * x) ≤
      Real.exp (-(Real.pi ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 * x) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have hjk' : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
    have hj : ((j : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hcx : 0 ≤ (Real.pi ^ 2 / 2) * x := by positivity
    have hneg : -((Real.pi ^ 2 / 2) * x) ≤ 0 := by linarith
    have hmul := mul_le_mul_of_nonpos_left hj hneg
    nlinarith
  exact mul_le_mul hexp hden (inv_nonneg.mpr (by positivity)) (Real.exp_pos _).le

theorem summable_sTerm {x : ℝ} (hx : 0 < x) : Summable (sTerm x) := by
  exact (summable_sAbs hx).alternating.congr (fun j => (sTerm_eq x j).symm)

theorem summable_bTerm {x : ℝ} (hx : 0 < x) : Summable (bTerm x) := by
  exact (summable_bAbs hx).alternating.congr (fun j => (bTerm_eq x j).symm)

theorem S_pos {x : ℝ} (hx : 0 < x) : 0 < S x := by
  unfold S
  have htsum : (∑' j : ℕ, sTerm x j) = ∑' j : ℕ, (-1 : ℝ) ^ j * sAbs x j := by
    congr 1
    funext j
    exact sTerm_eq x j
  rw [htsum]
  have hbound := alternating_le_tsum_of_even (sAbs_antitone hx) (summable_sAbs hx) 1
  have hpos : 0 < (∑ j ∈ Finset.range (2 * 1), (-1 : ℝ) ^ j * sAbs x j) := by
    have hsum_eq : (∑ j ∈ Finset.range (2 * 1), (-1 : ℝ) ^ j * sAbs x j) =
        sAbs x 0 - sAbs x 1 := by
      norm_num [Finset.sum_range_succ]
      ring
    rw [hsum_eq]
    have h0 : sAbs x 0 = Real.exp (-(Real.pi ^ 2 / 2) * x) := by simp [sAbs]
    have h1 : sAbs x 1 = Real.exp (-(Real.pi ^ 2 / 2) * 9 * x) / 3 := by
      norm_num [sAbs]
    rw [h0, h1]
    have hexp : Real.exp (-(Real.pi ^ 2 / 2) * 9 * x) < Real.exp (-(Real.pi ^ 2 / 2) * x) := by
      apply Real.exp_lt_exp.mpr
      have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      nlinarith
    nlinarith [Real.exp_pos (-(Real.pi ^ 2 / 2) * 9 * x), Real.exp_pos (-(Real.pi ^ 2 / 2) * x)]
  have hsumpos : 0 < ∑' j : ℕ, (-1 : ℝ) ^ j * sAbs x j := lt_of_lt_of_le hpos hbound
  positivity

theorem S_half_gt_b_half : b (1 / 2) < S (1 / 2) := by
  unfold S b
  have hs_tsum : (∑' j : ℕ, sTerm (1 / 2) j) =
      ∑' j : ℕ, (-1 : ℝ) ^ j * sAbs (1 / 2) j := by
    congr 1
    funext j
    exact sTerm_eq (1 / 2) j
  have hb_tsum : (∑' j : ℕ, bTerm (1 / 2) j) =
      ∑' j : ℕ, (-1 : ℝ) ^ j * bAbs (1 / 2) j := by
    congr 1
    funext j
    exact bTerm_eq (1 / 2) j
  rw [hs_tsum, hb_tsum]
  have hs_bound := alternating_le_tsum_of_even (sAbs_antitone (by norm_num : (0 : ℝ) < 1 / 2))
    (summable_sAbs (by norm_num : (0 : ℝ) < 1 / 2)) 1
  have hb_bound := tsum_le_alternating_of_odd (bAbs_antitone (by norm_num : (0 : ℝ) < 1 / 2))
    (summable_bAbs (by norm_num : (0 : ℝ) < 1 / 2)) 1
  have hgap : (∑ j ∈ Finset.range (2 * 1 + 1), (-1 : ℝ) ^ j * bAbs (1 / 2) j) <
      (∑ j ∈ Finset.range (2 * 1), (-1 : ℝ) ^ j * sAbs (1 / 2) j) := by
    have hb_sum : (∑ j ∈ Finset.range (2 * 1 + 1), (-1 : ℝ) ^ j * bAbs (1 / 2) j) =
        bAbs (1 / 2) 0 - bAbs (1 / 2) 1 + bAbs (1 / 2) 2 := by
      norm_num [Finset.sum_range_succ]
      ring
    have hs_sum : (∑ j ∈ Finset.range (2 * 1), (-1 : ℝ) ^ j * sAbs (1 / 2) j) =
        sAbs (1 / 2) 0 - sAbs (1 / 2) 1 := by
      norm_num [Finset.sum_range_succ]
      ring
    rw [hb_sum, hs_sum]
    have hb0 : bAbs (1 / 2) 0 = Real.exp (-(Real.pi ^ 2 / 2) * (1 / 2 : ℝ)) := by
      simp [bAbs]
    have hb1 : bAbs (1 / 2) 1 =
        Real.exp (-(Real.pi ^ 2 / 2) * 4 * (1 / 2 : ℝ)) / 3 := by
      norm_num [bAbs]
    have hb2 : bAbs (1 / 2) 2 =
        Real.exp (-(Real.pi ^ 2 / 2) * 9 * (1 / 2 : ℝ)) / 5 := by
      norm_num [bAbs]
    have hs0 : sAbs (1 / 2) 0 = Real.exp (-(Real.pi ^ 2 / 2) * (1 / 2 : ℝ)) := by
      simp [sAbs]
    have hs1 : sAbs (1 / 2) 1 =
        Real.exp (-(Real.pi ^ 2 / 2) * 9 * (1 / 2 : ℝ)) / 3 := by
      norm_num [sAbs]
    rw [hb0, hb1, hb2, hs0, hs1]
    have hE : (8 / 15 : ℝ) * Real.exp (-(Real.pi ^ 2 / 2) * 9 * (1 / 2 : ℝ)) <
        (1 / 3 : ℝ) * Real.exp (-(Real.pi ^ 2 / 2) * 4 * (1 / 2 : ℝ)) := by
      have hc5 : 1 < (Real.pi ^ 2 / 2) * 5 * (1 / 2 : ℝ) := by
        have hp := Real.pi_gt_three
        nlinarith [Real.pi_pos]
      have hAoverB : Real.exp (-(Real.pi ^ 2 / 2) * 5 * (1 / 2 : ℝ)) < Real.exp (-1 : ℝ) := by
        apply Real.exp_lt_exp.mpr
        linarith
      have hexpneg1 : Real.exp (-1 : ℝ) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg, one_div]
        exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).2 Real.exp_one_gt_two
      have hratio : Real.exp (-(Real.pi ^ 2 / 2) * 5 * (1 / 2 : ℝ)) < (5 / 8 : ℝ) := by
        nlinarith
      have hquot : Real.exp (-(Real.pi ^ 2 / 2) * 9 * (1 / 2 : ℝ)) /
          Real.exp (-(Real.pi ^ 2 / 2) * 4 * (1 / 2 : ℝ)) =
          Real.exp (-(Real.pi ^ 2 / 2) * 5 * (1 / 2 : ℝ)) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      have hdiv : Real.exp (-(Real.pi ^ 2 / 2) * 9 * (1 / 2 : ℝ)) <
          (5 / 8 : ℝ) * Real.exp (-(Real.pi ^ 2 / 2) * 4 * (1 / 2 : ℝ)) := by
        rw [← hquot] at hratio
        exact (div_lt_iff₀ (Real.exp_pos _)).1 hratio
      nlinarith
    nlinarith
  have hlt_tsum : (∑' j : ℕ, (-1 : ℝ) ^ j * bAbs (1 / 2) j) <
      ∑' j : ℕ, (-1 : ℝ) ^ j * sAbs (1 / 2) j :=
    lt_of_le_of_lt hb_bound (lt_of_lt_of_le hgap hs_bound)
  have h4pi : 0 < 4 / Real.pi := by positivity
  exact mul_lt_mul_of_pos_left hlt_tsum h4pi

theorem continuousOn_S : ContinuousOn S (Set.Ioi 0) := by
  intro x hx
  have hxpos : 0 < x := hx
  let δ : ℝ := x / 2
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hδlt : δ < x := by dsimp [δ]; linarith
  have hIci : Set.Ici δ ∈ nhds x := Ici_mem_nhds hδlt
  have hcont_tsum : ContinuousOn (fun y : ℝ => ∑' j : ℕ, sTerm y j) (Set.Ici δ) := by
    apply continuousOn_tsum (u := fun j : ℕ => Real.exp (-(Real.pi ^ 2 / 2) * δ) ^ j)
    · intro j
      unfold sTerm
      fun_prop
    · exact summable_geometric_of_lt_one (Real.exp_pos _).le (exp_ratio_lt_one hδpos)
    · intro j y hy
      have hyδ : δ ≤ y := hy
      have hypos : 0 < y := lt_of_lt_of_le hδpos hyδ
      have hr_le : Real.exp (-(Real.pi ^ 2 / 2) * y) ≤ Real.exp (-(Real.pi ^ 2 / 2) * δ) := by
        apply Real.exp_le_exp.mpr
        have hc : 0 ≤ Real.pi ^ 2 / 2 := by positivity
        nlinarith
      have hp : Real.exp (-(Real.pi ^ 2 / 2) * y) ^ j ≤
          Real.exp (-(Real.pi ^ 2 / 2) * δ) ^ j :=
        pow_le_pow_left₀ (Real.exp_pos _).le hr_le j
      calc
        ‖sTerm y j‖ = ‖(-1 : ℝ) ^ j * sAbs y j‖ := by rw [sTerm_eq]
        _ = sAbs y j := by
          rw [norm_mul]
          simp [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sAbs y j by unfold sAbs; positivity)]
        _ ≤ Real.exp (-(Real.pi ^ 2 / 2) * y) ^ j := sAbs_le_geometric hypos j
        _ ≤ Real.exp (-(Real.pi ^ 2 / 2) * δ) ^ j := hp
  change ContinuousWithinAt (fun y : ℝ => (4 / Real.pi) * ∑' j : ℕ, sTerm y j) (Set.Ioi 0) x
  exact (continuousAt_const.mul (hcont_tsum.continuousAt hIci)).continuousWithinAt

end OffendedVoterModel.Proof
