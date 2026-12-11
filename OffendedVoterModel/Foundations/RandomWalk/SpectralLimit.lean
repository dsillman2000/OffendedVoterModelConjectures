module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import OffendedVoterModel.Foundations.RandomWalk.Spectral

open scoped BigOperators Topology

public section

namespace OffendedVoterModel.Foundations.RandomWalk

/-!
# Scaling limit of the killed lazy walk (generic library layer)

For fixed $0<\alpha<1$ and $x>0$, the survival probability of the walk on
$\{1,\dots,2M-1\}$, started at the midpoint $M$ and observed after
$\lfloor 4M^2x\rfloor$ steps, converges to an alternating sine series. Only
elementary real analysis is used: Dirichlet's sine limit, Jordan's inequality,
and dominated convergence on $\mathbb{N}$. No Brownian motion, measure theory
or paper-specific constant appears here.
-/

/-- The half-angle $\theta_{M,j}=(2j+1)\pi/(4M)$. -/
@[expose] noncomputable def theta (M j : ℕ) : ℝ :=
  ((2 * j + 1 : ℕ) : ℝ) * Real.pi / (4 * (M : ℝ))

/-- $\theta_{M,j}$ is positive when $M>0$. -/
private theorem theta_pos (M j : ℕ) (hM : 0 < M) : 0 < theta M j := by
  unfold theta
  positivity

/-- $\theta_{M,j}<\pi/2$ when $j<M$. -/
private theorem theta_lt_pi_div_two (M j : ℕ) (hj : j < M) : theta M j < Real.pi / 2 := by
  unfold theta
  have hM : 0 < M := by omega
  rw [div_lt_iff₀ (show 0 < 4 * (M : ℝ) by positivity)]
  have hcast : ((2 * j + 1 : ℕ) : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 < 2 * M)
  nlinarith [mul_lt_mul_of_pos_left hcast Real.pi_pos]

/-- $\theta_{M,j}\to0$ as $M\to\infty$, for fixed $j$. -/
private theorem tendsto_theta (j : ℕ) : Filter.Tendsto (fun M : ℕ => theta M j) Filter.atTop (nhds 0) := by
  have h_inv : Filter.Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Filter.Tendsto (fun M : ℕ => (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 4) * ((M : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using h_inv.const_mul (((2 * j + 1 : ℕ) : ℝ) * Real.pi / 4)
  apply Filter.Tendsto.congr' _ hconst
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  unfold theta
  field_simp [hMR]

/-- The scaled sine ratio $\sin(\theta)/\theta$ tends to $1$. -/
private theorem tendsto_sin_theta_div (j : ℕ) :
    Filter.Tendsto (fun M : ℕ => Real.sin (theta M j) / theta M j) Filter.atTop (nhds 1) := by
  apply Real.tendsto_sin_div_nhdsNE_zero.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact tendsto_theta j
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    exact ne_of_gt (theta_pos M j (by omega))

/-- The odd spectral coefficient equals $\frac1M\cdot\frac{\cos\theta}{\sin\theta}$. -/
private theorem spectralCoeff_odd_eq (M j : ℕ) (hM : 0 < M) (hj : j < M) :
    spectralCoeff (2 * M) (2 * j + 1) =
      (1 / (M : ℝ)) * Real.cos (theta M j) / Real.sin (theta M j) := by
  rw [spectralCoeff_odd (2 * M) (2 * j + 1) (by omega) (by omega) (by omega) (by omega)]
  have hNR : ((2 * M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * M ≠ 0)
  have hangle : (((2 * M - (2 * j + 1) : ℕ) : ℝ) * Real.pi / (2 * ((2 * M : ℕ) : ℝ))) =
      Real.pi / 2 - theta M j := by
    rw [Nat.cast_sub (by omega : 2 * j + 1 ≤ 2 * M)]
    unfold theta
    field_simp [hNR]
    push_cast
    ring
  rw [hangle, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  field_simp [hMR]
  push_cast
  ring

/-- The odd eigenvalue equals $1-2(1-\alpha)\sin^2\theta$. -/
private theorem eigval_odd_eq (M j : ℕ) (α : ℝ) (hM : 0 < M) :
    eigval (2 * M) (2 * j + 1) α = 1 - 2 * (1 - α) * (Real.sin (theta M j)) ^ 2 := by
  unfold eigval
  have hNR : ((2 * M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * M ≠ 0)
  have hangle : ((2 * j + 1 : ℕ) : ℝ) * Real.pi / ((2 * M : ℕ) : ℝ) = 2 * theta M j := by
    unfold theta
    field_simp [hNR]
    push_cast
    ring
  rw [hangle, Real.cos_two_mul']
  have hs := Real.cos_sq_add_sin_sq (theta M j)
  have hs' : Real.cos (theta M j) ^ 2 = 1 - Real.sin (theta M j) ^ 2 := by nlinarith [hs]
  rw [hs']
  ring

/-- The limit term of the series. -/
@[expose] noncomputable def limitTerm (α x : ℝ) (j : ℕ) : ℝ :=
  (4 / Real.pi) * (((-1 : ℝ) ^ j) / ((2 * j + 1 : ℕ) : ℝ)) *
    Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x))

/-- Pointwise limit of the odd spectral coefficients. -/
theorem tendsto_spectralCoeff_odd (j : ℕ) :
    Filter.Tendsto (fun M : ℕ => spectralCoeff (2 * M) (2 * j + 1)) Filter.atTop
      (nhds (4 / (((2 * j + 1 : ℕ) : ℝ) * Real.pi))) := by
  have hratio := tendsto_sin_theta_div j
  have hratio_inv : Filter.Tendsto (fun M : ℕ => theta M j / Real.sin (theta M j)) Filter.atTop (nhds 1) := by
    have h := hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [inv_div, inv_one] using h
  have hcos : Filter.Tendsto (fun M : ℕ => Real.cos (theta M j)) Filter.atTop (nhds 1) := by
    have h := Real.continuous_cos.continuousAt.tendsto.comp (tendsto_theta j)
    simpa [Function.comp_def] using h
  have hprod : Filter.Tendsto (fun M : ℕ =>
      (4 / (((2 * j + 1 : ℕ) : ℝ) * Real.pi)) * Real.cos (theta M j) *
        (theta M j / Real.sin (theta M j))) Filter.atTop
      (nhds (4 / (((2 * j + 1 : ℕ) : ℝ) * Real.pi))) := by
    have hconst : Filter.Tendsto (fun _ : ℕ => (4 / (((2 * j + 1 : ℕ) : ℝ) * Real.pi))) Filter.atTop
        (nhds (4 / (((2 * j + 1 : ℕ) : ℝ) * Real.pi))) := tendsto_const_nhds
    have h := (hconst.mul hcos).mul hratio_inv
    simpa using h
  apply Filter.Tendsto.congr' _ hprod
  filter_upwards [Filter.eventually_ge_atTop (j + 1)] with M hM
  have hjM : j < M := by omega
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [spectralCoeff_odd_eq M j (by omega) hjM]
  unfold theta
  field_simp [hMR]

/-- $\log(1-u)/u\to-1$ as $u\to0^+$; this is the derivative of $\log$ at $1$. -/
private theorem tendsto_log_one_sub_div :
    Filter.Tendsto (fun u : ℝ => Real.log (1 - u) / u) (𝓝[>] 0) (nhds (-1)) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0))
  have hy : Filter.Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Filter.Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
        Filter.Tendsto.mono_left Filter.tendsto_id inf_le_left
      simpa using (tendsto_const_nhds.sub h0)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [Set.mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
  have hcomp := hslope.comp hy
  have hneg := hcomp.neg
  convert hneg using 1
  · funext u
    simp [slope_def_field, div_eq_mul_inv]
  · norm_num

/-- $4M^2\theta_{M,j}^2\to(2j+1)^2\pi^2/4$. -/
private theorem tendsto_fourM2_theta_sq (j : ℕ) :
    Filter.Tendsto (fun M : ℕ => 4 * (M : ℝ) ^ 2 * (theta M j) ^ 2) Filter.atTop
      (nhds (((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 4)) := by
  have heq : ∀ᶠ M : ℕ in Filter.atTop,
      ((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 4 = 4 * (M : ℝ) ^ 2 * (theta M j) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    unfold theta
    field_simp [hMR]
  exact Filter.Tendsto.congr' heq tendsto_const_nhds

/-- $4M^2\sin^2(\theta_{M,j})\to(2j+1)^2\pi^2/4$. -/
private theorem tendsto_fourM2_sin_sq (j : ℕ) :
    Filter.Tendsto (fun M : ℕ => 4 * (M : ℝ) ^ 2 * (Real.sin (theta M j)) ^ 2) Filter.atTop
      (nhds (((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 4)) := by
  have hA := tendsto_fourM2_theta_sq j
  have hB : Filter.Tendsto (fun M : ℕ => (Real.sin (theta M j) / theta M j) ^ 2) Filter.atTop (nhds 1) := by
    simpa using (tendsto_sin_theta_div j).pow 2
  have hmul := hA.mul hB
  have hmul' : Filter.Tendsto (fun M : ℕ =>
      (4 * (M : ℝ) ^ 2 * (theta M j) ^ 2) * (Real.sin (theta M j) / theta M j) ^ 2)
      Filter.atTop (nhds (((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 4)) := by
    simpa using hmul
  apply Filter.Tendsto.congr' _ hmul'
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hθ : theta M j ≠ 0 := ne_of_gt (theta_pos M j (by omega))
  field_simp [hθ]

/-- The step count divided by $4M^2$ tends to $x$. -/
private theorem tendsto_n_div (x : ℝ) (hx : 0 ≤ x) :
    Filter.Tendsto (fun M : ℕ => ((⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊ : ℕ) : ℝ) / (4 * (M : ℝ) ^ 2))
      Filter.atTop (nhds x) := by
  have hpow : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun M : ℕ => 4 * (M : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    simpa [mul_comm] using hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hx).comp hden
  apply Filter.Tendsto.congr' _ h
  filter_upwards with M
  simp only [Function.comp_apply]
  congr 1
  push_cast
  ring_nf

/-- Pointwise limit of the eigenvalue power at the rescaled time. -/
theorem tendsto_eigval_pow_floor (α x : ℝ) (_hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (j : ℕ) :
    Filter.Tendsto (fun M : ℕ => (eigval (2 * M) (2 * j + 1) α) ^ (⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊))
      Filter.atTop (nhds (Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x)))) := by
  let u : ℕ → ℝ := fun M => 2 * (1 - α) * (Real.sin (theta M j)) ^ 2
  let n : ℕ → ℕ := fun M => ⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hs : Filter.Tendsto (fun M : ℕ => Real.sin (theta M j)) Filter.atTop (nhds 0) := by
      have h := Real.continuous_sin.continuousAt.tendsto.comp (tendsto_theta j)
      simpa [Function.comp_def] using h
    have hs2 : Filter.Tendsto (fun M : ℕ => (Real.sin (theta M j)) ^ 2) Filter.atTop (nhds 0) := by
      simpa using hs.pow 2
    have h := hs2.const_mul (2 * (1 - α))
    simpa [u] using h
  have hupos : ∀ᶠ M : ℕ in Filter.atTop, 0 < u M := by
    filter_upwards [Filter.eventually_ge_atTop (j + 1)] with M hM
    have hθ : 0 < theta M j := theta_pos M j (by omega)
    have hθlt : theta M j < Real.pi := by
      have hlt := theta_lt_pi_div_two M j (by omega)
      nlinarith [Real.pi_pos]
    have hs : 0 < Real.sin (theta M j) := Real.sin_pos_of_pos_of_lt_pi hθ hθlt
    dsimp [u]
    positivity
  have huwithin : Filter.Tendsto u Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0 hupos
  have hlogratio : Filter.Tendsto (fun M : ℕ => Real.log (1 - u M) / u M) Filter.atTop (nhds (-1)) :=
    tendsto_log_one_sub_div.comp huwithin
  have h4u : Filter.Tendsto (fun M : ℕ => 4 * (M : ℝ) ^ 2 * u M) Filter.atTop
      (nhds ((1 - α) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2)) := by
    have h := (tendsto_fourM2_sin_sq j).const_mul (2 * (1 - α))
    have h' : Filter.Tendsto (fun M : ℕ => 2 * (1 - α) *
        (4 * (M : ℝ) ^ 2 * (Real.sin (theta M j)) ^ 2)) Filter.atTop
        (nhds ((1 - α) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2)) := by
      convert h using 1 ; ring_nf
    apply Filter.Tendsto.congr' _ h'
    filter_upwards with M
    dsimp [u]
    ring
  have hlog4 : Filter.Tendsto (fun M : ℕ => 4 * (M : ℝ) ^ 2 * Real.log (1 - u M)) Filter.atTop
      (nhds (-((1 - α) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2))) := by
    have hmul := h4u.mul hlogratio
    have hmul' : Filter.Tendsto (fun M : ℕ =>
        (4 * (M : ℝ) ^ 2 * u M) * (Real.log (1 - u M) / u M)) Filter.atTop
        (nhds (((1 - α) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2) * (-1))) := by
      simpa using hmul
    have hmul'' : Filter.Tendsto (fun M : ℕ =>
        (4 * (M : ℝ) ^ 2 * u M) * (Real.log (1 - u M) / u M)) Filter.atTop
        (nhds (-((1 - α) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 2))) := by
      simpa using hmul'
    apply Filter.Tendsto.congr' _ hmul''
    filter_upwards [Filter.eventually_ge_atTop (j + 1)] with M hM
    have hu_ne : u M ≠ 0 := ne_of_gt (by
      dsimp [u]
      have hθ : 0 < theta M j := theta_pos M j (by omega)
      have hθlt : theta M j < Real.pi := by
        have hlt := theta_lt_pi_div_two M j (by omega)
        nlinarith [Real.pi_pos]
      have hs : 0 < Real.sin (theta M j) := Real.sin_pos_of_pos_of_lt_pi hθ hθlt
      positivity)
    field_simp [hu_ne]
  have hndiv := tendsto_n_div x (le_of_lt hx)
  have hprod : Filter.Tendsto (fun M : ℕ =>
      (((⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊ : ℕ) : ℝ) / (4 * (M : ℝ) ^ 2)) *
        (4 * (M : ℝ) ^ 2 * Real.log (1 - u M))) Filter.atTop
      (nhds (-(((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x))) := by
    have h := hndiv.mul hlog4
    convert h using 1 ; ring_nf
  have hexp : Filter.Tendsto (fun M : ℕ => Real.exp
      ((((⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊ : ℕ) : ℝ) / (4 * (M : ℝ) ^ 2)) *
        (4 * (M : ℝ) ^ 2 * Real.log (1 - u M)))) Filter.atTop
      (nhds (Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hprod
  have hult : ∀ᶠ M : ℕ in Filter.atTop, u M < 1 := by
    exact hu0 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  apply Filter.Tendsto.congr' _ hexp
  filter_upwards [Filter.eventually_ge_atTop (j + 1), hult] with M hM hMlt
  have hpos : 0 < 1 - u M := by linarith
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hden : (4 * (M : ℝ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hMR)
  symm
  calc
    (eigval (2 * M) (2 * j + 1) α) ^ n M
        = (1 - u M) ^ n M := by
          rw [eigval_odd_eq M j α (by omega)]
    _ = Real.exp ((n M : ℝ) * Real.log (1 - u M)) := by
          nth_rewrite 1 [← Real.exp_log hpos]
          rw [← Real.exp_nat_mul]
    _ = Real.exp ((((n M : ℕ) : ℝ) / (4 * (M : ℝ) ^ 2)) *
          (4 * (M : ℝ) ^ 2 * Real.log (1 - u M))) := by
          congr 1
          field_simp [hden]

/-- Uniform bound on the odd spectral coefficients: $|c_{2j+1}|\le2/(2j+1)$. -/
theorem abs_spectralCoeff_odd_le (M j : ℕ) (hM : 0 < M) (hj : j < M) :
    |spectralCoeff (2 * M) (2 * j + 1)| ≤ 2 / ((2 * j + 1 : ℕ) : ℝ) := by
  rw [spectralCoeff_odd_eq M j hM hj]
  have hθ0 : 0 ≤ theta M j := le_of_lt (theta_pos M j hM)
  have hθpi : theta M j ≤ Real.pi / 2 := le_of_lt (theta_lt_pi_div_two M j hj)
  have hsinpos : 0 < Real.sin (theta M j) := Real.sin_pos_of_pos_of_lt_pi (theta_pos M j hM)
    (by nlinarith [Real.pi_pos])
  have hcos0 : 0 ≤ Real.cos (theta M j) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], hθpi⟩
  have hcos1 : Real.cos (theta M j) ≤ 1 := Real.cos_le_one _
  have hJ : ((2 * j + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) ≤ Real.sin (theta M j) := by
    have h := Real.mul_le_sin hθ0 hθpi
    convert h using 1
    unfold theta
    field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hM), Real.pi_ne_zero]
    ring
  have hJ' : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) * Real.sin (theta M j) := by
    have hmul := mul_le_mul_of_nonneg_right hJ (show 0 ≤ 2 * (M : ℝ) by positivity)
    convert hmul using 1
    · field_simp [show (2 * (M : ℝ)) ≠ 0 by positivity]
    · ring
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 / (M : ℝ)) * Real.cos (theta M j) / Real.sin (theta M j))]
  rw [div_le_iff₀ hsinpos]
  field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hM),
    show ((2 * j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  nlinarith [hcos1, hJ']

/-- Uniform exponential bound on the odd eigenvalue. Here
$c=\min(2(1-\alpha),2\alpha)>0$ and $t=(2j+1)/(2M)\in(0,1)$. -/
theorem abs_eigval_odd_le_exp (M j : ℕ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hj : j < M) :
    |eigval (2 * M) (2 * j + 1) α| ≤
      Real.exp (- (min (2 * (1 - α)) (2 * α)) * (((2 * j + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) ^ 2) := by
  rw [eigval_odd_eq M j α (by omega)]
  let t : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (2 * (M : ℝ))
  let c : ℝ := min (2 * (1 - α)) (2 * α)
  have hM : 0 < M := by omega
  have htpos : 0 < t := by dsimp [t]; positivity
  have htlt : t < 1 := by
    dsimp [t]
    rw [div_lt_one (show 0 < 2 * (M : ℝ) by positivity)]
    exact_mod_cast (by omega : 2 * j + 1 < 2 * M)
  have hθ0 : 0 ≤ theta M j := le_of_lt (theta_pos M j hM)
  have hθpi : theta M j ≤ Real.pi / 2 := le_of_lt (theta_lt_pi_div_two M j hj)
  have hJ : t ≤ Real.sin (theta M j) := by
    have h := Real.mul_le_sin hθ0 hθpi
    have hθeq : theta M j = t * Real.pi / 2 := by
      dsimp [t, theta]
      field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hM)]
      ring
    rw [hθeq] at h ⊢
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have hsinpos : 0 < Real.sin (theta M j) := lt_of_lt_of_le htpos hJ
  have hsin_sq_ge : t ^ 2 ≤ (Real.sin (theta M j)) ^ 2 := by
    rw [sq_le_sq]
    rw [abs_of_nonneg (le_of_lt htpos), abs_of_nonneg (le_of_lt hsinpos)]
    exact hJ
  have hsin_sq_le : (Real.sin (theta M j)) ^ 2 ≤ 1 := by
    have habs := abs_le.mp (Real.abs_sin_le_one (theta M j))
    nlinarith [sq_nonneg (1 - Real.sin (theta M j)), sq_nonneg (1 + Real.sin (theta M j))]
  have hcpos : 0 < c := by
    dsimp [c]
    exact lt_min (by nlinarith) (by nlinarith)
  have hcle1 : c ≤ 2 * (1 - α) := by dsimp [c]; exact min_le_left _ _
  have hcle2 : c ≤ 2 * α := by dsimp [c]; exact min_le_right _ _
  rw [abs_le]
  constructor
  · -- lower bound: `-exp(-c t²) ≤ 1 - 2(1-α)sin²θ`
    have hneg : -(1 - 2 * (1 - α) * (Real.sin (theta M j)) ^ 2) ≤
        1 - 2 * α := by
      nlinarith [hsin_sq_le, hα0, hα1]
    by_cases hcase : 1 - 2 * α ≤ 0
    · nlinarith [hneg, Real.exp_pos (-c * t ^ 2)]
    · have hexp : 1 - 2 * α ≤ Real.exp (-2 * α) := by
        convert Real.add_one_le_exp (-2 * α) using 1 ; ring
      have hexple : Real.exp (-2 * α) ≤ Real.exp (-c * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hcle2, htlt, hα0]
      linarith
  · -- upper bound
    have hup1 : 1 - 2 * (1 - α) * (Real.sin (theta M j)) ^ 2 ≤
        1 - 2 * (1 - α) * t ^ 2 := by
      nlinarith [hsin_sq_ge, hα1]
    have hexp1 : 1 - 2 * (1 - α) * t ^ 2 ≤ Real.exp (-2 * (1 - α) * t ^ 2) := by
      convert Real.add_one_le_exp (-2 * (1 - α) * t ^ 2) using 1 ; ring
    have hexp2 : Real.exp (-2 * (1 - α) * t ^ 2) ≤ Real.exp (-c * t ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hcle1, sq_nonneg t]
    linarith

/-- Summability of the geometric majorant. -/
private theorem summable_majorant (c x : ℝ) (hcpos : 0 < c) (hx : 0 < x) :
    Summable (fun j : ℕ => 2 * Real.exp (-(c * x / 2)) * (Real.exp (-(c * x))) ^ j) := by
  have hr0 : 0 ≤ Real.exp (-(c * x)) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-(c * x)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hcpos hx])
  exact (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * Real.exp (-(c * x / 2)))

/-- The sharp exponential bound is dominated by the geometric majorant. -/
private theorem majorant_le (c x : ℝ) (hcpos : 0 < c) (hx : 0 < x) (j : ℕ) :
    2 * Real.exp (-c * x * ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 2) ≤
      2 * Real.exp (-(c * x / 2)) * (Real.exp (-(c * x))) ^ j := by
  have hjbound : (j : ℝ) + 1 / 2 ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 2 := by
    push_cast
    nlinarith [sq_nonneg (j : ℝ)]
  have hexp_le : Real.exp (-c * x * ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 2) ≤
      Real.exp (-c * x * ((j : ℝ) + 1 / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos hcpos hx]
  calc
    2 * Real.exp (-c * x * ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 2)
        ≤ 2 * Real.exp (-c * x * ((j : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 2 * Real.exp (-(c * x / 2)) * (Real.exp (-(c * x))) ^ j := by
          rw [show -c * x * ((j : ℝ) + 1 / 2) = -(c * x / 2) + (j : ℝ) * (-(c * x)) by ring]
          rw [Real.exp_add, ← Real.exp_nat_mul]
          ring

/-- The midpoint survival probabilities converge to the sine series. -/
theorem tendsto_survProb_midpoint_even (α x : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Filter.Tendsto (fun M : ℕ => survProb (2 * M) α (⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊) M)
      Filter.atTop (nhds (∑' j : ℕ, limitTerm α x j)) := by
  let c : ℝ := min (2 * (1 - α)) (2 * α)
  have hcpos : 0 < c := by
    dsimp [c]
    exact lt_min (by nlinarith) (by nlinarith)
  let n : ℕ → ℕ := fun M => ⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊
  let F : ℕ → ℕ → ℝ := fun M j =>
    if j < M then spectralCoeff (2 * M) (2 * j + 1) * (eigval (2 * M) (2 * j + 1) α) ^ (n M) *
      (-1 : ℝ) ^ j else 0
  let bound : ℕ → ℝ := fun j => 2 * Real.exp (-(c * x / 2)) * (Real.exp (-(c * x))) ^ j
  have hsumbound : Summable bound := by
    simpa [bound] using summable_majorant c x hcpos hx
  have hpoint : ∀ j : ℕ, Filter.Tendsto (fun M : ℕ => F M j) Filter.atTop (nhds (limitTerm α x j)) := by
    intro j
    have hc := tendsto_spectralCoeff_odd j
    have he := tendsto_eigval_pow_floor α x hα0 hα1 hx j
    have hconst : Filter.Tendsto (fun _ : ℕ => (-1 : ℝ) ^ j) Filter.atTop (nhds ((-1 : ℝ) ^ j)) :=
      tendsto_const_nhds
    have hprod := (hc.mul he).mul hconst
    have hlim : limitTerm α x j =
        (4 / (((2 * j + 1 : ℕ) : ℝ) * Real.pi)) *
          Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x)) *
          (-1 : ℝ) ^ j := by
      unfold limitTerm
      field_simp [Real.pi_ne_zero, show ((2 * j + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    have hprod' : Filter.Tendsto (fun M : ℕ =>
        spectralCoeff (2 * M) (2 * j + 1) * (eigval (2 * M) (2 * j + 1) α) ^ (n M) *
          (-1 : ℝ) ^ j) Filter.atTop (nhds (limitTerm α x j)) := by
      rw [hlim]
      exact hprod
    apply Filter.Tendsto.congr' _ hprod'
    filter_upwards [Filter.eventually_ge_atTop (j + 1)] with M hM
    have hjM : j < M := by omega
    simp [F, hjM]
  have hden_tendsto : Filter.Tendsto (fun M : ℕ => 4 * (M : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa [mul_comm] using hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hlarge : ∀ᶠ M : ℕ in Filter.atTop, 2 ≤ 4 * (M : ℝ) ^ 2 * x := by
    exact (hden_tendsto.atTop_mul_const hx).eventually (Filter.eventually_ge_atTop 2)
  have hboundevent : ∀ᶠ M : ℕ in Filter.atTop, ∀ j : ℕ, ‖F M j‖ ≤ bound j := by
    filter_upwards [hlarge] with M hMlarge
    intro j
    by_cases hj : j < M
    · have hM : 0 < M := by
        by_contra hnot
        have : M = 0 := by omega
        subst M
        norm_num at hMlarge
      have hc_le := abs_spectralCoeff_odd_le M j hM hj
      have he_le := abs_eigval_odd_le_exp M j α hα0 hα1 hj
      have hnorme : ‖eigval (2 * M) (2 * j + 1) α‖ ≤
          Real.exp (-c * (((2 * j + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) ^ 2) := by
        simpa [Real.norm_eq_abs, c] using he_le
      have hpow_le : ‖(eigval (2 * M) (2 * j + 1) α) ^ (n M)‖ ≤
          (Real.exp (-c * (((2 * j + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) ^ 2)) ^ (n M) := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorme _
      have hn_gt : 2 * (M : ℝ) ^ 2 * x < (n M : ℝ) := by
        have hfloor := Nat.lt_floor_add_one (((2 * M : ℕ) : ℝ) ^ 2 * x)
        have hcast : ((2 * M : ℕ) : ℝ) ^ 2 = 4 * (M : ℝ) ^ 2 := by push_cast; ring
        rw [hcast] at hfloor
        have hfloor' : 4 * (M : ℝ) ^ 2 * x < (n M : ℝ) + 1 := by
          dsimp [n]
          rw [hcast]
          exact hfloor
        have hhalf : 1 ≤ 2 * (M : ℝ) ^ 2 * x := by nlinarith [hMlarge]
        nlinarith [hfloor', hMlarge, hhalf]
      have htexp : c * (((2 * j + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) ^ 2 * (n M : ℝ) ≥
          c * x * ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 2 := by
        have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
        field_simp [hMne] at hn_gt ⊢
        nlinarith [hcpos, sq_nonneg ((2 * j + 1 : ℕ) : ℝ)]
      have hpow_le' : (Real.exp (-c * (((2 * j + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) ^ 2)) ^ (n M) ≤
          Real.exp (-c * x * ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hc_le' : ‖spectralCoeff (2 * M) (2 * j + 1)‖ ≤ (2 : ℝ) := by
        have hpos2 : 0 < ((2 * j + 1 : ℕ) : ℝ) := by positivity
        have : 2 / ((2 * j + 1 : ℕ) : ℝ) ≤ 2 := by
          exact (div_le_iff₀ hpos2).mpr (by nlinarith [show (1 : ℝ) ≤ (2 * j + 1 : ℕ) by exact_mod_cast (by omega : 1 ≤ 2 * j + 1)])
        have habs : ‖spectralCoeff (2 * M) (2 * j + 1)‖ = |spectralCoeff (2 * M) (2 * j + 1)| := Real.norm_eq_abs _
        rw [habs]
        linarith
      rw [show F M j = spectralCoeff (2 * M) (2 * j + 1) *
          (eigval (2 * M) (2 * j + 1) α) ^ (n M) * (-1 : ℝ) ^ j by simp [F, hj]]
      rw [norm_mul, norm_mul]
      have hnormsign : ‖(-1 : ℝ) ^ j‖ = 1 := by simp
      rw [hnormsign, mul_one]
      calc
        ‖spectralCoeff (2 * M) (2 * j + 1)‖ * ‖(eigval (2 * M) (2 * j + 1) α) ^ (n M)‖
            ≤ 2 * Real.exp (-c * x * ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 2) :=
              mul_le_mul hc_le' (le_trans hpow_le hpow_le') (norm_nonneg _) (by norm_num)
        _ ≤ bound j := by simpa [bound] using majorant_le c x hcpos hx j
    · have : ¬ j < M := hj
      simp [F, this]
      positivity
  have htsum := tendsto_tsum_of_dominated_convergence hsumbound hpoint hboundevent
  apply Filter.Tendsto.congr' _ htsum
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMpos : 0 < M := by omega
  rw [tsum_eq_sum (s := Finset.range M)]
  · symm
    calc
      survProb (2 * M) α (n M) M
          = ∑ j ∈ Finset.range M,
              spectralCoeff (2 * M) (2 * j + 1) * (eigval (2 * M) (2 * j + 1) α) ^ (n M) *
                (-1 : ℝ) ^ j := by
              simpa [n] using (survProb_midpoint_even M α (⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊) hMpos)
      _ = ∑ j ∈ Finset.range M, F M j := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [F, Finset.mem_range.mp hj]
  · intro j hjnot
    have : ¬ j < M := by simpa using hjnot
    simp [F, this]

/-! ### Continuity of the limit series and the all-`N` midpoint limit -/

/-- The limit series $x\mapsto\sum_j\mathrm{limitTerm}(\alpha,x,j)$ is continuous at every
$x>0$; this is the dominated-convergence companion of
`tendsto_survProb_midpoint_even`. -/
theorem continuousAt_tsum_limitTerm (α x : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    ContinuousAt (fun y : ℝ => ∑' j : ℕ, limitTerm α y j) x := by
  let c : ℝ := min (2 * (1 - α)) (2 * α)
  have hcpos : 0 < c := by
    dsimp [c]
    exact lt_min (by nlinarith) (by nlinarith)
  have hc_le : c ≤ (1 - α) * Real.pi ^ 2 := by
    have h1 : c ≤ 2 * (1 - α) := by dsimp [c]; exact min_le_left _ _
    have h2 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hmul : 2 * (1 - α) ≤ Real.pi ^ 2 * (1 - α) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith
  set δ : ℝ := x / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hδx : δ < x := by rw [hδ]; linarith
  have hcont : ContinuousOn (fun y : ℝ => ∑' j : ℕ, limitTerm α y j) (Set.Ici δ) := by
    refine continuousOn_tsum
      (u := fun j : ℕ => 2 * Real.exp (-(c * δ / 2)) * (Real.exp (-(c * δ))) ^ j) ?_ ?_ ?_
    · intro j
      unfold limitTerm
      fun_prop
    · exact summable_majorant c δ hcpos hδpos
    · intro j y hy
      have hyδ : δ ≤ y := hy
      have hcoef : (4 / Real.pi) * (1 / ((2 * j + 1 : ℕ) : ℝ)) ≤ 2 := by
        have h1 : (1 / ((2 * j + 1 : ℕ) : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
        have h2 : (4 : ℝ) / Real.pi ≤ 2 := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith [Real.pi_gt_three]
        calc (4 / Real.pi) * (1 / ((2 * j + 1 : ℕ) : ℝ)) ≤ 2 * 1 :=
              mul_le_mul h2 h1 (by positivity) (by norm_num)
          _ = 2 := by norm_num
      have hexp : ((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * y ≥
          (c / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * δ := by
        have hcy : c * δ ≤ ((1 - α) * Real.pi ^ 2) * y := by
          have h1 : c * δ ≤ ((1 - α) * Real.pi ^ 2) * δ :=
            mul_le_mul_of_nonneg_right hc_le hδpos.le
          have h2 : ((1 - α) * Real.pi ^ 2) * δ ≤ ((1 - α) * Real.pi ^ 2) * y :=
            mul_le_mul_of_nonneg_left hyδ (by nlinarith)
          linarith
        have hsq : (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith
      have hnorm : ‖limitTerm α y j‖ = (4 / Real.pi) * (1 / ((2 * j + 1 : ℕ) : ℝ)) *
          Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * y)) := by
        unfold limitTerm
        rw [norm_mul, norm_mul]
        have h4 : ‖(4 : ℝ) / Real.pi‖ = 4 / Real.pi := by
          rw [Real.norm_eq_abs, abs_of_pos]
          positivity
        have hj : ‖((-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ))‖ =
            1 / ((2 * j + 1 : ℕ) : ℝ) := by
          rw [norm_div, norm_pow]
          rw [show ‖(-1 : ℝ)‖ = 1 by simp, one_pow, Real.norm_eq_abs,
            abs_of_pos (by positivity : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ))]
        have he : ‖Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) *
              ((2 * j + 1 : ℕ) : ℝ) ^ 2 * y))‖ =
            Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * y)) := by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [h4, hj, he]
      calc
        ‖limitTerm α y j‖
            = (4 / Real.pi) * (1 / ((2 * j + 1 : ℕ) : ℝ)) *
                Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * y)) :=
              hnorm
        _ ≤ 2 * Real.exp (-(((1 - α) * Real.pi ^ 2 / 2) *
              ((2 * j + 1 : ℕ) : ℝ) ^ 2 * y)) :=
              mul_le_mul_of_nonneg_right hcoef (le_of_lt (Real.exp_pos _))
        _ ≤ 2 * Real.exp (-c * δ * ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 2) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply Real.exp_le_exp.mpr
              linarith
        _ ≤ 2 * Real.exp (-(c * δ / 2)) * (Real.exp (-(c * δ))) ^ j :=
              majorant_le c δ hcpos hδpos j
  exact hcont.continuousAt (Ici_mem_nhds hδx)

/-- A sequence converges if both its even and odd subsequences converge to the same limit. -/
theorem tendsto_atTop_of_tendsto_even_odd {f : ℕ → ℝ} {l : ℝ}
    (he : Filter.Tendsto (fun M : ℕ => f (2 * M)) Filter.atTop (nhds l))
    (ho : Filter.Tendsto (fun M : ℕ => f (2 * M + 1)) Filter.atTop (nhds l)) :
    Filter.Tendsto f Filter.atTop (nhds l) := by
  rw [Metric.tendsto_atTop] at he ho ⊢
  intro ε hε
  obtain ⟨Me, heM⟩ := he ε hε
  obtain ⟨Mo, hoM⟩ := ho ε hε
  refine ⟨2 * max Me Mo, fun N hN => ?_⟩
  have hhalf : max Me Mo ≤ N / 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · have hN' : N = 2 * (N / 2) := by omega
    rw [hN']
    exact heM (N / 2) (le_trans (le_max_left _ _) hhalf)
  · have hN' : N = 2 * (N / 2) + 1 := by omega
    rw [hN']
    exact hoM (N / 2) (le_trans (le_max_right _ _) hhalf)

/-- The odd-`N` midpoint survival limit: for `N = 2M+1` started at `M`, the survival
probability after `⌊N^2x⌋` steps converges to the same sine series as the even case. -/
theorem tendsto_survProb_midpoint_odd (α x : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Filter.Tendsto
      (fun M : ℕ => survProb (2 * M + 1) α ⌊((2 * M + 1 : ℕ) : ℝ) ^ 2 * x⌋₊ M)
      Filter.atTop (nhds (∑' j : ℕ, limitTerm α x j)) := by
  have hL := continuousAt_tsum_limitTerm α x hα0 hα1 hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hL (ε / 2) (by positivity)
  set δ' : ℝ := min δ (x / 2) with hδ'def
  have hδ'pos : 0 < δ' := lt_min hδpos (by linarith)
  have hδ'le : δ' ≤ δ := min_le_left _ _
  have hδ'x : δ' < x := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set y : ℝ := x - δ' / 2 with hydef
  set z : ℝ := x + δ' / 2 with hzdef
  have hypos : 0 < y := by rw [hydef]; linarith
  have hylt : y < x := by rw [hydef]; linarith
  have hxlt : x < z := by rw [hzdef]; linarith
  have hLy : |(∑' j : ℕ, limitTerm α y j) - (∑' j : ℕ, limitTerm α x j)| < ε / 2 := by
    have h := hδ (x := y) (by
      rw [Real.dist_eq, hydef]
      rw [abs_of_neg (by linarith)]
      linarith)
    simpa [Real.dist_eq] using h
  have hLz : |(∑' j : ℕ, limitTerm α z j) - (∑' j : ℕ, limitTerm α x j)| < ε / 2 := by
    have h := hδ (x := z) (by
      rw [Real.dist_eq, hzdef]
      rw [abs_of_pos (by linarith)]
      linarith)
    simpa [Real.dist_eq] using h
  have hevz : ∀ᶠ M : ℕ in Filter.atTop,
      (∑' j : ℕ, limitTerm α z j) - ε / 2 <
        survProb (2 * M) α ⌊((2 * M : ℕ) : ℝ) ^ 2 * z⌋₊ M := by
    have hz := tendsto_survProb_midpoint_even α z hα0 hα1 (by linarith)
    exact hz.eventually (lt_mem_nhds (by linarith))
  have hevy : ∀ᶠ M : ℕ in Filter.atTop,
      survProb (2 * (M + 1)) α ⌊((2 * (M + 1) : ℕ) : ℝ) ^ 2 * y⌋₊ (M + 1) <
        (∑' j : ℕ, limitTerm α y j) + ε / 2 := by
    have hy := tendsto_survProb_midpoint_even α y hα0 hα1 hypos
    have hy' := hy.comp (Filter.tendsto_add_atTop_nat 1)
    exact hy'.eventually (gt_mem_nhds (by linarith))
  have hz_bound : ∀ᶠ M : ℕ in Filter.atTop,
      ((2 * M + 1 : ℕ) : ℝ) ^ 2 * x ≤ ((2 * M : ℕ) : ℝ) ^ 2 * z := by
    have hgap : 0 < z - x := by linarith
    filter_upwards [Filter.eventually_ge_atTop (⌈5 * x / (4 * (z - x))⌉₊ + 1)] with M hM
    have hM1 : 1 ≤ M := by omega
    have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hMge : 5 * x / (4 * (z - x)) ≤ (M : ℝ) := by
      have h' : ((⌈5 * x / (4 * (z - x))⌉₊ : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [Nat.le_ceil (5 * x / (4 * (z - x)))]
    have hmul : 5 * x ≤ (M : ℝ) * (4 * (z - x)) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (z - x))).mp hMge
    have hx0 : 0 ≤ x := le_of_lt hx
    push_cast
    nlinarith
  have hy_bound : ∀ᶠ M : ℕ in Filter.atTop,
      ((2 * (M + 1) : ℕ) : ℝ) ^ 2 * y ≤ ((2 * M + 1 : ℕ) : ℝ) ^ 2 * x := by
    have hgap : 0 < x - y := by linarith
    filter_upwards [Filter.eventually_ge_atTop (⌈7 * y / (4 * (x - y))⌉₊ + 1)] with M hM
    have hM1 : 1 ≤ M := by omega
    have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hMge : 7 * y / (4 * (x - y)) ≤ (M : ℝ) := by
      have h' : ((⌈7 * y / (4 * (x - y))⌉₊ : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [Nat.le_ceil (7 * y / (4 * (x - y)))]
    have hmul : 7 * y ≤ (M : ℝ) * (4 * (x - y)) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (x - y))).mp hMge
    have hy0 : 0 ≤ y := le_of_lt hypos
    push_cast
    nlinarith
  filter_upwards [hevz, hevy, hz_bound, hy_bound] with M hzM hyM hzb hyb
  have hnz : ⌊((2 * M + 1 : ℕ) : ℝ) ^ 2 * x⌋₊ ≤ ⌊((2 * M : ℕ) : ℝ) ^ 2 * z⌋₊ :=
    Nat.floor_mono hzb
  have hny : ⌊((2 * (M + 1) : ℕ) : ℝ) ^ 2 * y⌋₊ ≤ ⌊((2 * M + 1 : ℕ) : ℝ) ^ 2 * x⌋₊ :=
    Nat.floor_mono hyb
  have hlow : survProb (2 * M) α ⌊((2 * M : ℕ) : ℝ) ^ 2 * z⌋₊ M ≤
      survProb (2 * M + 1) α ⌊((2 * M + 1 : ℕ) : ℝ) ^ 2 * x⌋₊ M :=
    (survProb_antitone hα0.le hα1.le M hnz).trans
      (survProb_mono_N hα0.le hα1.le (by omega : M ≤ 2 * M))
  have hrefl : survProb (2 * M + 1) α ⌊((2 * M + 1 : ℕ) : ℝ) ^ 2 * x⌋₊ M =
      survProb (2 * M + 1) α ⌊((2 * M + 1 : ℕ) : ℝ) ^ 2 * x⌋₊ (M + 1) := by
    have h := survProb_reflect (N := 2 * M + 1) (n := ⌊((2 * M + 1 : ℕ) : ℝ) ^ 2 * x⌋₊)
      (x := M) (α := α) (by omega : M < 2 * M + 1)
    rwa [show 2 * M + 1 - M = M + 1 by omega] at h
  have hup : survProb (2 * M + 1) α ⌊((2 * M + 1 : ℕ) : ℝ) ^ 2 * x⌋₊ M ≤
      survProb (2 * (M + 1)) α ⌊((2 * (M + 1) : ℕ) : ℝ) ^ 2 * y⌋₊ (M + 1) := by
    rw [hrefl]
    refine (survProb_mono_N (N := 2 * M + 1) hα0.le hα1.le (by omega : M + 1 ≤ 2 * M + 1)).trans ?_
    exact survProb_antitone hα0.le hα1.le (M + 1) hny
  have hz1 := (abs_lt.mp hLz).1
  have hy2 := (abs_lt.mp hLy).2
  rw [Real.dist_eq]
  rw [abs_lt]
  constructor <;> linarith

/-- **All-`N` midpoint survival limit.** For `0 < α < 1` and `x > 0`, the survival
probability on `{1,…,N-1}` started at the central point `N/2` after `⌊N^2x⌋` steps converges
to the sine series `∑ j, limitTerm α x j`, for both parities of `N`. -/
theorem tendsto_survProb_midpoint (α x : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Filter.Tendsto
      (fun N : ℕ => survProb N α ⌊(N : ℝ) ^ 2 * x⌋₊ (N / 2))
      Filter.atTop (nhds (∑' j : ℕ, limitTerm α x j)) := by
  refine tendsto_atTop_of_tendsto_even_odd ?_ ?_
  · have h := tendsto_survProb_midpoint_even α x hα0 hα1 hx
    simpa [show ∀ M : ℕ, 2 * M / 2 = M from fun M => by omega] using h
  · have h := tendsto_survProb_midpoint_odd α x hα0 hα1 hx
    simpa [show ∀ M : ℕ, (2 * M + 1) / 2 = M from fun M => by omega] using h

end OffendedVoterModel.Foundations.RandomWalk
