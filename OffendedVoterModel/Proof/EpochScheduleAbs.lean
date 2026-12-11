module

public import OffendedVoterModel.Proof.EpochScheduleAsymptotics

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace OffendedVoterModel.Proof

/-- `scheduleT` is `O(N^{3/8})`. -/
theorem scheduleT_le_three_eighths {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      scheduleT ε η N ≤ 64 / Real.sqrt (ε * η) * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [eventually_log_le_quarter, Filter.eventually_ge_atTop 1] with N hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hεη : 0 < ε * η := mul_pos hε0 hη0
  have hsqrtN : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  have hmul : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hsqrtN]
    calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
  have harg : Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η) ≤
      (N : ℝ) ^ (3 / 4 : ℝ) / (ε * η) :=
    div_le_div_of_nonneg_right hmul hεη.le
  have hnum : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hN0.le _
  have hsqrt : Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
      (N : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt (ε * η) := by
    calc Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))
        ≤ Real.sqrt ((N : ℝ) ^ (3 / 4 : ℝ) / (ε * η)) := Real.sqrt_le_sqrt harg
      _ = Real.sqrt ((N : ℝ) ^ (3 / 4 : ℝ)) / Real.sqrt (ε * η) := by
          rw [Real.sqrt_div hnum]
      _ = (N : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt (ε * η) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; norm_num
  unfold scheduleT
  calc 64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))
      ≤ 64 * ((N : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt (ε * η)) := by linarith
    _ = 64 / Real.sqrt (ε * η) * (N : ℝ) ^ (3 / 8 : ℝ) := by ring


/-- The `tμc` term is `O(N^{3/8})`. -/
theorem schedTMuC_term_le_three_eighths {q ε η : ℝ} {L : ℕ → ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 - q) / q * schedTMuC q ε η L N ≤
        8 * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [hL_le, eventually_log_le_quarter, Filter.eventually_ge_atTop 1]
    with N hL hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq0' : q ≠ 0 := ne_of_gt hq0
  have h1q : 1 - q ≠ 0 := ne_of_gt (by linarith : 0 < 1 - q)
  have hN0' : (N : ℝ) ≠ 0 := ne_of_gt hN0
  have hC0 : 0 ≤ muPhiCoordConst ε η := by unfold muPhiCoordConst; positivity
  have hbase : 0 ≤ muPhiCoordConst ε η * (1 - q) ^ 2 / q := by positivity
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hid : (1 - q) / q * schedTMuC q ε η L N =
      8 * (N : ℝ) * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
        (q * (N : ℝ) ^ 3) * Real.log (N : ℝ)) := by
    unfold schedTMuC
    field_simp
  rw [hid]
  have hN3 : (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 := by ring
  have hinner : muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
        (q * (N : ℝ) ^ 3) * Real.log (N : ℝ) ≤
      (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (-5 / 4 : ℝ) := by
    have hratio : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤
        (N : ℝ) ^ (-5 / 4 : ℝ) := by
      have hLL : (L N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
        calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
          _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hN0]; norm_num
      have hprod : (L N : ℝ) * Real.log (N : ℝ) ≤
          (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul hLL hlog hlog0 (Real.rpow_nonneg hN0.le _)
      have hpow : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) =
          (N : ℝ) ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_add hN0]; norm_num
      have hdiv : (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 = (N : ℝ) ^ (-5 / 4 : ℝ) := by
        rw [show (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) by
          exact (Real.rpow_natCast (N : ℝ) 3).symm]
        rw [← Real.rpow_sub hN0]; norm_num
      have hprodd : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤
          (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 := by
        rw [hpow] at hprod
        exact div_le_div_of_nonneg_right hprod (by positivity)
      rw [hdiv] at hprodd
      exact hprodd
    calc muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
          (q * (N : ℝ) ^ 3) * Real.log (N : ℝ)
        = (muPhiCoordConst ε η * (1 - q) ^ 2 / q) *
            ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3) := by field_simp
      _ ≤ (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (-5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hratio hbase
  have hsqrt := Real.sqrt_le_sqrt hinner
  have hsqrt_eq : Real.sqrt ((muPhiCoordConst ε η * (1 - q) ^ 2 / q) *
        (N : ℝ) ^ (-5 / 4 : ℝ)) =
      Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (-5 / 8 : ℝ) := by
    rw [Real.sqrt_mul hbase]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
    norm_num
  rw [hsqrt_eq] at hsqrt
  have hNmul : (N : ℝ) * (N : ℝ) ^ (-5 / 8 : ℝ) = (N : ℝ) ^ (3 / 8 : ℝ) := by
    have h1 : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one (N : ℝ)).symm
    nth_rewrite 1 [h1]
    rw [← Real.rpow_add hN0]
    norm_num
  calc 8 * (N : ℝ) * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
        (q * (N : ℝ) ^ 3) * Real.log (N : ℝ))
      ≤ 8 * (N : ℝ) * (Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q) *
          (N : ℝ) ^ (-5 / 8 : ℝ)) := by
        have hNnn : 0 ≤ (N : ℝ) := hN0.le
        nlinarith [hsqrt, hNnn] 
    _ = 8 * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by
        rw [← hNmul]; ring

/-- The `tW` term of `schedAbsD` is bounded by a constant. -/
theorem schedTW_term_le_three_eighths {q ε η : ℝ} {L : ℕ → ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      8 * (1 - q) * (L N : ℝ) * schedTW q (1 / 4) N /
          (ε * (N : ℝ) ^ 2 * η * (1 - η)) ≤
        (8 * (1 - q) * 640 / Real.sqrt (q * (1 - q))) / (ε * η * (1 - η)) *
          (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [hL_le, eventually_log_le_quarter, Filter.eventually_ge_atTop 1]
    with N hL hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hL0 : 0 ≤ (L N : ℝ) := Nat.cast_nonneg _
  have htw : schedTW q (1 / 4) N =
      640 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (q * (1 - q))) := by
    unfold schedTW
    have harg : (64 * (1 + 1 / 4)) ^ 2 * (N : ℝ) / (q * (1 - q)) * Real.log (N : ℝ) =
        6400 * ((N : ℝ) * Real.log (N : ℝ) / (q * (1 - q))) := by ring
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6400)]
    rw [show Real.sqrt (6400 : ℝ) = 80 by
      rw [show (6400 : ℝ) = 80 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [htw]
  have hLL : (L N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
  have hsqrtlog : Real.sqrt (Real.log (N : ℝ)) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    calc Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt ((N : ℝ) ^ (1 / 4 : ℝ)) :=
          Real.sqrt_le_sqrt hlog
      _ = (N : ℝ) ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; norm_num
  have hsplit : Real.sqrt ((N : ℝ) * Real.log (N : ℝ) / (q * (1 - q))) =
      Real.sqrt (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (q * (1 - q)) := by
    rw [Real.sqrt_div (mul_nonneg hN0.le hlog0), Real.sqrt_mul hN0.le]
  rw [hsplit]
  have hden : 0 < ε * (N : ℝ) ^ 2 * η * (1 - η) := by positivity
  rw [div_le_iff₀ hden]
  have hstep1 : (L N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤
      (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (L N : ℝ) * Real.sqrt (N : ℝ) ≤
        (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_right hLL (Real.sqrt_nonneg _)
    exact mul_le_mul h1 hsqrtlog (Real.sqrt_nonneg _) (by positivity)
  have hpow_le : (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤
      (N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow]
    have hL : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    have h1 : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) =
        (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by rw [hL]
    rw [h1]
    calc (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)
        ≤ (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
            (Real.rpow_nonneg hN0.le 2)
      _ = (N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ 2 := by
          rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by
            exact (Real.rpow_natCast (N : ℝ) 2).symm]
          ring
  have hs : (L N : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤
      (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
    mul_le_mul hLL hsqrtlog (Real.sqrt_nonneg _) (by positivity)
  calc 8 * (1 - q) * (L N : ℝ) * (640 * (Real.sqrt (N : ℝ) *
        Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (q * (1 - q))))
      = (8 * (1 - q) * 640 / Real.sqrt (q * (1 - q))) *
          (Real.sqrt (N : ℝ) * ((L N : ℝ) * Real.sqrt (Real.log (N : ℝ)))) := by ring
    _ ≤ (8 * (1 - q) * 640 / Real.sqrt (q * (1 - q))) *
          (Real.sqrt (N : ℝ) * ((N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ))) := by
        have hcoef : 0 ≤ 8 * (1 - q) * 640 / Real.sqrt (q * (1 - q)) := by positivity
        have hsqrtN : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        gcongr
    _ ≤ (8 * (1 - q) * 640 / Real.sqrt (q * (1 - q))) *
          ((N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ 2) := by
        have hcoef : 0 ≤ 8 * (1 - q) * 640 / Real.sqrt (q * (1 - q)) := by positivity
        have h2 : Real.sqrt (N : ℝ) * ((N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ≤
            (N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ 2 := by
          simpa only [mul_assoc, mul_comm, mul_left_comm, mul_right_comm] using hpow_le
        exact mul_le_mul_of_nonneg_left h2 hcoef
    _ = (8 * (1 - q) * 640 / Real.sqrt (q * (1 - q))) / (ε * η * (1 - η)) *
          (N : ℝ) ^ (3 / 8 : ℝ) * (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
        field_simp


/-- A nonnegative constant is eventually below its multiple by `N^{3/8}`. -/
theorem eventually_const_le_mul_three_eighths {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ N : ℕ in Filter.atTop, c ≤ c * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hCN : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) := by
    rw [← Real.one_rpow (3 / 8 : ℝ)]
    exact Real.rpow_le_rpow (by norm_num) hN1 (by norm_num)
  nlinarith [hc, hCN]

/-- `c·L/N²` is eventually below `c·N^{3/8}` once `L ≤ N√N`. -/
theorem eventually_L_div_sq_le_three_eighths {L : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      c * (L N : ℝ) / (N : ℝ) ^ 2 ≤ c * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [hL, Filter.eventually_ge_atTop 1] with N hL' hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hCN : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) := by
    rw [← Real.one_rpow (3 / 8 : ℝ)]
    exact Real.rpow_le_rpow (by norm_num) hN1 (by norm_num)
  have hLNN : (L N : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL'
      _ ≤ (N : ℝ) * (N : ℝ) := by
          have hsqrtle : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
            rw [Real.sqrt_le_iff]; constructor <;> nlinarith
          exact mul_le_mul_of_nonneg_left hsqrtle hN0.le
      _ = (N : ℝ) ^ 2 := by ring
  have hfrac : (L N : ℝ) / (N : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hLNN
  have h1 : c * ((L N : ℝ) / (N : ℝ) ^ 2) ≤ c * 1 :=
    mul_le_mul_of_nonneg_left hfrac hc
  have h2 : c * 1 ≤ c * (N : ℝ) ^ (3 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_left hCN hc
  calc c * (L N : ℝ) / (N : ℝ) ^ 2 = c * ((L N : ℝ) / (N : ℝ) ^ 2) := by ring
    _ ≤ c * 1 := h1
    _ ≤ c * (N : ℝ) ^ (3 / 8 : ℝ) := h2

/-- The `(2+Et)` term is bounded by its value at `Et = 1/4`. -/
theorem schedAbsD_term2_le {q ε η Et : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η)
    (hη1 : η < 1) (_hEt0 : 0 ≤ Et) (hEt : Et ≤ 1 / 4) :
    32 * (1 - q) * (2 + Et) / (ε * q * η * (1 - η)) ≤
      32 * (1 - q) * (9 / 4) / (ε * q * η * (1 - η)) := by
  have h2Et : 2 + Et ≤ 9 / 4 := by linarith
  have hden : 0 < ε * q * η * (1 - η) := by positivity
  rw [div_le_div_iff₀ hden hden]
  have h2' : 32 * (1 - q) * (2 + Et) ≤ 32 * (1 - q) * (9 / 4) := by
    nlinarith [h2Et, hq1]
  exact mul_le_mul_of_nonneg_right h2' (by positivity)

/-- The `512(1+Et)L/(εN²η(1−η)q)` term is bounded by its value at `Et = 1/4`, `L = N²`. -/
theorem schedAbsD_term3_le {q ε η Et : ℝ} {N : ℕ} {L : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hN : 0 < N)
    (hEt0 : 0 ≤ Et) (hEt : Et ≤ 1 / 4) (hL : L ≤ (N : ℝ) ^ 2) :
    512 * (1 - q) * (1 + Et) * L / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q) ≤
      512 * (1 - q) * (5 / 4) / (ε * η * (1 - η) * q) := by
  have h1Et : 1 + Et ≤ 5 / 4 := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < ε * (N : ℝ) ^ 2 * η * (1 - η) * q := by positivity
  rw [div_le_iff₀ hden]
  have h2 : (1 + Et) * L ≤ (5 / 4) * (N : ℝ) ^ 2 := by nlinarith [h1Et, hL]
  calc 512 * (1 - q) * (1 + Et) * L
      = (512 * (1 - q)) * ((1 + Et) * L) := by ring
    _ ≤ (512 * (1 - q)) * ((5 / 4) * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 512 * (1 - q))
    _ = 512 * (1 - q) * (5 / 4) / (ε * η * (1 - η) * q) *
          (ε * (N : ℝ) ^ 2 * η * (1 - η) * q) := by
        field_simp

/-- The `8(1+Et)L/(εη(1−η)N²)` term is bounded by its value at `Et = 1/4`, `L = N²`. -/
theorem schedAbsD_term4_le {q ε η Et : ℝ} {N : ℕ} {L : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hN : 0 < N)
    (hEt0 : 0 ≤ Et) (hEt : Et ≤ 1 / 4) (hL : L ≤ (N : ℝ) ^ 2) :
    8 * (1 - q) * (1 + Et) * L / (ε * η * (1 - η) * (N : ℝ) ^ 2) ≤
      8 * (1 - q) * (5 / 4) / (ε * η * (1 - η)) := by
  have h1Et : 1 + Et ≤ 5 / 4 := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < ε * η * (1 - η) * (N : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have h2 : (1 + Et) * L ≤ (5 / 4) * (N : ℝ) ^ 2 := by nlinarith [h1Et, hL]
  calc 8 * (1 - q) * (1 + Et) * L
      = (8 * (1 - q)) * ((1 + Et) * L) := by ring
    _ ≤ (8 * (1 - q)) * ((5 / 4) * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * (1 - q))
    _ = 8 * (1 - q) * (5 / 4) / (ε * η * (1 - η)) *
          (ε * η * (1 - η) * (N : ℝ) ^ 2) := by
        field_simp

/-- The `4(1−q)L/N²` term is bounded by `4(1−q)`. -/
theorem schedAbsD_term5_le {q : ℝ} {N : ℕ} {L : ℝ} (hq1 : q < 1) (hN : 0 < N)
    (hL : L ≤ (N : ℝ) ^ 2) :
    4 * (1 - q) * L / (N : ℝ) ^ 2 ≤ 4 * (1 - q) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 4 * (1 - q))

/-- The `16(1−q)L/(N²η(1−η))` term is bounded by `16(1−q)/(η(1−η))`. -/
theorem schedAbsD_term6_le {q η : ℝ} {N : ℕ} {L : ℝ} (hq1 : q < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hN : 0 < N) (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * L / ((N : ℝ) ^ 2 * η * (1 - η)) ≤ 16 * (1 - q) / (η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) ^ 2 * η * (1 - η) := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  calc 16 * (1 - q) * L * (η * (1 - η))
      = (16 * (1 - q)) * (L * (η * (1 - η))) := by ring
    _ ≤ (16 * (1 - q)) * ((N : ℝ) ^ 2 * (η * (1 - η))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ η * (1 - η)))
          (by linarith : (0 : ℝ) ≤ 16 * (1 - q))
    _ = 16 * (1 - q) * ((N : ℝ) ^ 2 * η * (1 - η)) := by ring

/-- The full absolute part of `Δd` is `O(N^{3/8})`. -/
theorem eventually_schedAbsD_le_three_eighths {q ε η : ℝ} {L : ℕ → ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ Et : ℝ, 0 ≤ Et → Et ≤ 1 / 4 →
        schedAbsD q ε η 0 Et (L N) N (schedTMuC q ε η L N) (schedTW q (1 / 4) N) +
            scheduleT ε η N ≤
          C * (N : ℝ) ^ (3 / 8 : ℝ) := by
  let C : ℝ := 64 / Real.sqrt (ε * η)
      + 8 * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q)
      + 4 * (1 - q) / q + 32 * (1 - q) * (9 / 4) / (ε * q * η * (1 - η))
      + 512 * (1 - q) * (5 / 4) / (ε * η * (1 - η) * q)
      + 8 * (1 - q) * 640 / Real.sqrt (q * (1 - q)) / (ε * η * (1 - η))
      + 8 * (1 - q) * (5 / 4) / (ε * η * (1 - η))
      + 4 * (1 - q) + 16 * (1 - q) / (η * (1 - η))
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [scheduleT_le_three_eighths hε0 hη0,
    schedTMuC_term_le_three_eighths hq0 hq1 hε0 hη0 hη1 hL_le,
    schedTW_term_le_three_eighths hq0 hq1 hε0 hη0 hη1 hL_le,
    eventually_const_le_mul_three_eighths (c := 4 * (1 - q) / q) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 32 * (1 - q) * (9 / 4) / (ε * q * η * (1 - η))) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 512 * (1 - q) * (5 / 4) / (ε * η * (1 - η) * q)) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 8 * (1 - q) * (5 / 4) / (ε * η * (1 - η))) (by positivity),
    eventually_const_le_mul_three_eighths (c := 4 * (1 - q)) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) / (η * (1 - η))) (by positivity),
    hL_le, Filter.eventually_ge_atTop 1]
    with N hT hMu hTW hC1 hC2 hC3 hC4 hC5 hC6 hL hN
  intro Et hEt0 hEt
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hLNN : (L N : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
      _ ≤ (N : ℝ) * (N : ℝ) := by
          have hsqrtle : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
            rw [Real.sqrt_le_iff]; constructor <;> nlinarith [hN1]
          exact mul_le_mul_of_nonneg_left hsqrtle hN0.le
      _ = (N : ℝ) ^ 2 := by ring
  have ht2 := schedAbsD_term2_le hq0 hq1 hε0 hη0 hη1 hEt0 hEt
  have ht3 := schedAbsD_term3_le hq0 hq1 hε0 hη0 hη1 (N := N) (by omega : 0 < N) hEt0 hEt hLNN
  have ht4 := schedAbsD_term4_le hq0 hq1 hε0 hη0 hη1 (N := N) (by omega : 0 < N) hEt0 hEt hLNN
  have ht5 := schedAbsD_term5_le (q := q) (N := N) hq1 (by omega : 0 < N) hLNN
  have ht6 := schedAbsD_term6_le (q := q) (η := η) (N := N) hq1 hη0 hη1 (by omega : 0 < N) hLNN
  have hA := ht2.trans hC2
  have hB := ht3.trans hC3
  have hB' := ht4.trans hC4
  have hD := ht5.trans hC5
  have hE := ht6.trans hC6
  have hdist : C * (N : ℝ) ^ (3 / 8 : ℝ) =
      (64 / Real.sqrt (ε * η)) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (8 * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 / q)) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (4 * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (32 * (1 - q) * (9 / 4) / (ε * q * η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (512 * (1 - q) * (5 / 4) / (ε * η * (1 - η) * q)) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (8 * (1 - q) * 640 / Real.sqrt (q * (1 - q)) / (ε * η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (8 * (1 - q) * (5 / 4) / (ε * η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (4 * (1 - q)) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) / (η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ) := by
    dsimp [C]
    ring
  rw [hdist]
  unfold schedAbsD
  linarith [hT, hMu, hTW, hC1, hC2, hC3, hC4, hC5, hC6, hA, hB, hB', hD, hE,
    hq0.le, hq1.le, hε0.le, hη0.le, hη1.le, hEt0]

end OffendedVoterModel.Proof
