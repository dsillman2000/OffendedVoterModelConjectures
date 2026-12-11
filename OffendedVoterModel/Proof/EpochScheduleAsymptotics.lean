module

public import OffendedVoterModel.Proof.EpochScheduleArith

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1000000

public section

namespace OffendedVoterModel.Proof

/-!
# Asymptotics for the absolute drift terms

The absolute terms of `ΔA`/`Δd` are all `o(√N)`, while the Gronwall budget is at least
`γ0 ε √N/(2εg)`. This file isolates the standard estimate
`C N^{1/4}√(log N) = o(√N)` and the termwise bounds in that envelope.
-/

/-- Eventually, any fixed multiple of `N^{1/4}√(log N)` is below any positive multiple
of `√N`. -/
theorem eventually_quarter_log_le_sqrt {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤ c * Real.sqrt (N : ℝ) := by
  have hlog : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by norm_num) hN)
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
          Real.log_le_rpow_div hN0 (by norm_num)
      _ = 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hsqrt : ∀ᶠ N : ℕ in Filter.atTop,
      Real.sqrt (Real.log (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
    filter_upwards [hlog, Filter.eventually_ge_atTop 1] with N hN hN1
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by norm_num) hN1)
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    calc Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (4 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
          Real.sqrt_le_sqrt hN
      _ = 2 * Real.sqrt ((N : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num)]; norm_num
      _ = 2 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ = 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_mul hN0]; norm_num
  have hbig : ∀ᶠ N : ℕ in Filter.atTop, 2 * C ≤ c * (N : ℝ) ^ (1 / 8 : ℝ) := by
    have hmono : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 8 : ℝ)) Filter.atTop
        Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop
    have hge : ∀ᶠ N : ℕ in Filter.atTop, 2 * C / c ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
      hmono.eventually (Filter.eventually_ge_atTop (2 * C / c))
    filter_upwards [hge] with N hN
    rw [div_le_iff₀ hc] at hN
    linarith
  filter_upwards [hsqrt, hbig, Filter.eventually_ge_atTop 1] with N hs hb hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hN1)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
  have hN14 : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN0 _
  have hN18 : 0 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hN0 _
  have hmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) =
      (N : ℝ) ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hC0 : 0 ≤ C * (N : ℝ) ^ (1 / 4 : ℝ) := mul_nonneg hC hN14
  have hstep : C * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤
      C * (N : ℝ) ^ (1 / 4 : ℝ) * (2 * (N : ℝ) ^ (1 / 8 : ℝ)) := by
    have : C * (N : ℝ) ^ (1 / 4 : ℝ) ≥ 0 := hC0
    nlinarith [hs, hN14]
  have hstep2 : C * (N : ℝ) ^ (1 / 4 : ℝ) * (2 * (N : ℝ) ^ (1 / 8 : ℝ)) =
      2 * C * (N : ℝ) ^ (3 / 8 : ℝ) := by
    rw [← hmul]; ring
  have hfinal : 2 * C * (N : ℝ) ^ (3 / 8 : ℝ) ≤ c * Real.sqrt (N : ℝ) := by
    have hN38 : 0 ≤ (N : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_nonneg hN0 _
    have hmul2 : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) =
        (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
    have hm := mul_le_mul_of_nonneg_right hb hN38
    calc 2 * C * (N : ℝ) ^ (3 / 8 : ℝ)
        ≤ (c * (N : ℝ) ^ (1 / 8 : ℝ)) * (N : ℝ) ^ (3 / 8 : ℝ) := hm
      _ = c * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) := by ring
      _ = c * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hmul2]
      _ = c * Real.sqrt (N : ℝ) := by rw [hsqrt]
  calc C * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (N : ℝ))
      ≤ 2 * C * (N : ℝ) ^ (3 / 8 : ℝ) := hstep.trans_eq hstep2
    _ ≤ c * Real.sqrt (N : ℝ) := hfinal

/-- The A/D threshold is eventually at most `C N^{1/4}√(log N)`. -/
theorem eventually_scheduleT_le_quarter {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      scheduleT ε η N ≤
        (64 / Real.sqrt (ε * η)) * (N : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (N : ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by norm_num) hN)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hεη : 0 < ε * η := mul_pos hε0 hη0
  have hsqrtN : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  have hquarter : Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0]; norm_num
  have hsplit : Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) =
      Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (ε * η) := by
    rw [Real.sqrt_div (mul_nonneg (Real.sqrt_nonneg _) hlog0),
      Real.sqrt_mul (Real.sqrt_nonneg _)]
  unfold scheduleT
  rw [hsplit, hsqrtN, hquarter]
  ring_nf
  exact le_refl _

/-- Eventually `log N ≤ N^{1/4}`. -/
theorem eventually_log_le_quarter :
    ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 8 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by norm_num) hN)
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) :=
          Real.log_le_rpow_div hN0 (by norm_num)
      _ = 8 * (N : ℝ) ^ (1 / 8 : ℝ) := by ring
  have hbig : ∀ᶠ N : ℕ in Filter.atTop, 8 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have hmono : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 8 : ℝ)) Filter.atTop
        Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop
    exact hmono.eventually (Filter.eventually_ge_atTop 8)
  filter_upwards [hlog, hbig, Filter.eventually_ge_atTop 1] with N h1 h2 hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hN1)
  have hN18 : 0 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hNpos.le _
  have hmul := mul_le_mul_of_nonneg_right h2 hN18
  have hsq : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) =
      (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  rw [hsq] at hmul
  linarith

/-- Eventually, any fixed multiple of `N^{3/8}` is below any positive multiple of `√N`. -/
theorem eventually_three_eighths_le_sqrt {C c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * (N : ℝ) ^ (3 / 8 : ℝ) ≤ c * Real.sqrt (N : ℝ) := by
  have hmono : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 8 : ℝ)) Filter.atTop
      Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop
  have hge : ∀ᶠ N : ℕ in Filter.atTop, C / c ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
    hmono.eventually (Filter.eventually_ge_atTop (C / c))
  filter_upwards [hge, Filter.eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hN1)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
  have hN38 : 0 ≤ (N : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_nonneg hN0 _
  have hle : C ≤ c * (N : ℝ) ^ (1 / 8 : ℝ) := by
    rw [div_le_iff₀ hc] at hN
    linarith [hN]
  have hmul := mul_le_mul_of_nonneg_right hle hN38
  have hmul2 : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) =
      (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  calc C * (N : ℝ) ^ (3 / 8 : ℝ)
      ≤ (c * (N : ℝ) ^ (1 / 8 : ℝ)) * (N : ℝ) ^ (3 / 8 : ℝ) := hmul
    _ = c * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) := by ring
    _ = c * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hmul2]
    _ = c * Real.sqrt (N : ℝ) := by rw [hsqrt]

/-- **Pointwise budget lower bound.** Once the cap is inactive, the Gronwall budget
`γs(k) p0 N α` is at least `γ0 ε √N/(2εg)`. -/
theorem budget_ge_sqrt_pointwise {γ0 ε εg p0 : ℝ} {γs : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {N k : ℕ}
    (hγ0 : 0 < γ0) (hε0 : 0 < ε) (hεg0 : 0 < εg)
    (hγ0_le : γ0 ≤ γs N k) (hp0 : ε ≤ p0) (hN : 2 ≤ N)
    (hLge : (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (L N : ℝ)) :
    γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg) ≤
      γs N k * p0 * (N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hCeq : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hCle : (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    rw [hCeq]; nlinarith
  have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
  have hCL : Real.sqrt (N : ℝ) * (Nat.choose N 2 : ℝ) ≤ (N : ℝ) * (L N : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) * (Nat.choose N 2 : ℝ) ≤
        Real.sqrt (N : ℝ) * ((N : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hCle hsqrtpos.le
    have h2 : Real.sqrt (N : ℝ) * ((N : ℝ) ^ 2 / 2) =
        (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) / 2) := by ring
    have h3 : (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) / 2) ≤ (N : ℝ) * (L N : ℝ) :=
      mul_le_mul_of_nonneg_left hLge hN0.le
    linarith
  have hα : Real.sqrt (N : ℝ) / εg ≤
      (N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
    rw [show (N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) =
        (N : ℝ) * (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)) by ring]
    rw [div_le_div_iff₀ hεg0 (by positivity)]
    nlinarith [hCL, hεg0.le, hCpos.le]
  have hγ : γ0 * ε ≤ γs N k * p0 := by nlinarith [hγ0_le, hp0, hγ0.le, hε0.le]
  have hnonneg1 : 0 ≤ Real.sqrt (N : ℝ) / εg := by positivity
  have hnonneg2 : 0 ≤ γs N k * p0 := le_trans (mul_nonneg hγ0.le hε0.le) hγ
  calc γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg)
      ≤ γ0 * ε * Real.sqrt (N : ℝ) / εg := by
        rw [div_le_div_iff₀ (by positivity) hεg0]
        have hnn : 0 ≤ γ0 * ε * Real.sqrt (N : ℝ) * εg :=
          mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hε0.le) (Real.sqrt_nonneg _)) hεg0.le
        nlinarith [hnn]
    _ = (γ0 * ε) * (Real.sqrt (N : ℝ) / εg) := by ring
    _ ≤ (γs N k * p0) * ((N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) :=
        mul_le_mul hγ hα hnonneg1 hnonneg2
    _ = γs N k * p0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by ring

end OffendedVoterModel.Proof

/-- **Uniform budget lower bound.** Once the cap is inactive, the Gronwall budget
`γs(k) p0 N α` is at least `γ0 ε √N/(2εg)`, uniformly in `k`. -/
theorem eventually_budget_ge_sqrt {γ0 ε εg : ℝ} {γs : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {p0 : ℕ → ℝ}
    (hγ0 : 0 < γ0) (hε0 : 0 < ε) (hεg0 : 0 < εg)
    (hγ0_le : ∀ N k : ℕ, γ0 ≤ γs N k)
    (hp0 : ∀ N : ℕ, ε ≤ p0 N)
    (hL_ge : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (L N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ,
      γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg) ≤
        γs N k * p0 N * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
  filter_upwards [hL_ge, Filter.eventually_ge_atTop 2] with N hL hN
  intro k
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hCeq : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hCle : (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    rw [hCeq]; nlinarith
  have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
  have hCL : Real.sqrt (N : ℝ) * (Nat.choose N 2 : ℝ) ≤ (N : ℝ) * (L N : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) * (Nat.choose N 2 : ℝ) ≤
        Real.sqrt (N : ℝ) * ((N : ℝ) ^ 2 / 2) := by
      exact mul_le_mul_of_nonneg_left hCle hsqrtpos.le
    have h2 : Real.sqrt (N : ℝ) * ((N : ℝ) ^ 2 / 2) =
        (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) / 2) := by ring
    have h3 : (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) / 2) ≤ (N : ℝ) * (L N : ℝ) := by
      exact mul_le_mul_of_nonneg_left hL hN0.le
    linarith
  have hα : Real.sqrt (N : ℝ) / εg ≤
      (N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
    rw [show (N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) =
        (N : ℝ) * (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)) by ring]
    rw [div_le_div_iff₀ hεg0 (by positivity)]
    nlinarith [hCL, hεg0.le, hCpos.le]
  have hγ : γ0 * ε ≤ γs N k * p0 N := by
    have h1 := hγ0_le N k
    have h2 := hp0 N
    nlinarith [hγ0.le, hε0.le]
  calc γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg)
      ≤ γ0 * ε * Real.sqrt (N : ℝ) / εg := by
        rw [div_le_div_iff₀ (by positivity) hεg0]
        have hnonneg : 0 ≤ γ0 * ε * Real.sqrt (N : ℝ) * εg :=
          mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hε0.le) (Real.sqrt_nonneg _)) hεg0.le
        nlinarith [hnonneg]
    _ = (γ0 * ε) * (Real.sqrt (N : ℝ) / εg) := by ring
    _ ≤ (γs N k * p0 N) *
          ((N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by
        refine mul_le_mul hγ hα ?_ ?_
        · exact div_nonneg (Real.sqrt_nonneg _) hεg0.le
        · exact le_trans (mul_nonneg hγ0.le hε0.le) hγ
    _ = γs N k * p0 N * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by ring
