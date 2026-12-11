module

public import OffendedVoterModel.Proof.EpochScheduleFinal

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace OffendedVoterModel.Proof

/-!
# Polynomial decay of the scheduled Freedman errors

The `A`, `D` and drift error functions are eventually below any fixed polynomial power
of `N`. This is the quantitative input to the final `δ`-smallness estimate.
-/

/-- `exp(-(k log N)) = 1/N^k` for positive `N`. -/
theorem exp_neg_three_log_le {N : ℕ} (hN : 0 < N) :
    Real.exp (-(3 * Real.log (N : ℝ))) ≤ 1 / (N : ℝ) ^ 3 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [show -(3 * Real.log (N : ℝ)) = -((3 : ℕ) * Real.log (N : ℝ)) by push_cast; ring]
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hNpos, one_div]

/-- `scheduleT²` in closed form. -/
theorem scheduleT_sq (ε η : ℝ) (N : ℕ) (h0 : 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) :
    scheduleT ε η N ^ 2 = 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := by
  unfold scheduleT
  rw [show (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) ^ 2 =
      64 ^ 2 * (Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) ^ 2 by ring]
  rw [Real.sq_sqrt h0]
  norm_num

/-- The `A`-event error decays faster than `N⁻²`. -/
theorem eventually_scheduleErrA_le {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hηsmall : η ≤ 3 / 4) :
    ∀ᶠ N : ℕ in Filter.atTop, scheduleErrA ε η scheduleL N ≤ 2 / (N : ℝ) ^ 2 := by
  have hηpos : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  -- eventual side conditions
  have hbig : ∀ᶠ N : ℕ in Filter.atTop,
      8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ) ∧
      256 * Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, (8 : ℕ) ≤ N := Filter.eventually_ge_atTop (8 : ℕ)
    have h2 : ∀ᶠ N : ℕ in Filter.atTop, 1 / (η * (1 - η)) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (1 / (η * (1 - η))))
    have h3 : ∀ᶠ N : ℕ in Filter.atTop,
        256 * Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) := by
      have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        eventually_log_le_quarter
      have hpow : ∀ᶠ N : ℕ in Filter.atTop,
          (256 : ℝ) / (ε * η) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
          tendsto_natCast_atTop_atTop
        exact ht.eventually (Filter.eventually_ge_atTop ((256 : ℝ) / (ε * η)))
      filter_upwards [hlog, hpow, Filter.eventually_ge_atTop 1] with N hlogN hpowN hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hroot : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
      have hεηpos : 0 < ε * η := mul_pos hε0 hη0
      have h1 : 256 * Real.log (N : ℝ) ≤ 256 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have : (0:ℝ) ≤ 256 := by norm_num
        exact mul_le_mul_of_nonneg_left hlogN this
      have h2 : 256 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ ε * η * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        have h1' : 256 ≤ ε * η * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [div_le_iff₀ hεηpos] at hpowN
          linarith [hpowN]
        calc 256 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (ε * η * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg (by positivity) _)
          _ = ε * η * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      have h3 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [h3] at h2
      rw [← hroot] at h2
      simpa [one_div] using h1.trans h2
    exact h1.and (h2.and h3)
  filter_upwards [hbig] with N hbigN
  obtain ⟨hN8, hC, hlog⟩ := hbigN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hεη : 0 < ε * η := mul_pos hε0 hη0
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    unfold scheduleL
    exact Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ)) (by positivity)
  have hLge : (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
    unfold scheduleL
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
      (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
    nlinarith
  have hVle : scheduleVA ε η scheduleL N ≤
      80 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
    unfold scheduleVA
    rw [show 80 * (scheduleL N : ℝ) / (ε * (N : ℝ) * (η * (1 - η))) =
        80 * ((scheduleL N : ℝ) / (N : ℝ)) / (ε * η * (1 - η)) by
          field_simp]
    have hLN : (scheduleL N : ℝ) / (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ hN0]
      calc (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hLle
        _ = Real.sqrt (N : ℝ) * (N : ℝ) := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 80 * ((scheduleL N : ℝ) / (N : ℝ)) * (ε * η * (1 - η))
        = (80 * ((scheduleL N : ℝ) / (N : ℝ))) * (ε * η * (1 - η)) := by ring
      _ ≤ (80 * Real.sqrt (N : ℝ)) * (ε * η * (1 - η)) := by
          exact mul_le_mul_of_nonneg_right
            (by linarith [hLN]) (by positivity)
      _ = 80 * Real.sqrt (N : ℝ) * (ε * η * (1 - η)) := by ring
  have hVge : 40 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) ≤ scheduleVA ε η scheduleL N := by
    unfold scheduleVA
    rw [show 80 * (scheduleL N : ℝ) / (ε * (N : ℝ) * (η * (1 - η))) =
        80 * ((scheduleL N : ℝ) / (N : ℝ)) / (ε * η * (1 - η)) by
          field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hLN : Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN0]
      calc Real.sqrt (N : ℝ) / 2 * (N : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) / 2 := by ring
        _ ≤ (scheduleL N : ℝ) := hLge
    calc 40 * Real.sqrt (N : ℝ) * (ε * η * (1 - η))
        = (80 * (Real.sqrt (N : ℝ) / 2)) * (ε * η * (1 - η)) := by ring
      _ ≤ (80 * ((scheduleL N : ℝ) / (N : ℝ))) * (ε * η * (1 - η)) :=
          mul_le_mul_of_nonneg_right (by linarith [hLN]) (by positivity)
      _ = 80 * ((scheduleL N : ℝ) / (N : ℝ)) * (ε * η * (1 - η)) := by ring
  have ht_def : scheduleT ε η N =
      64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := rfl
  have ht_le : scheduleT ε η N ≤
      64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := le_rfl
  -- `8t/3 ≤ V`
  have hsmall : 8 * scheduleT ε η N / 3 ≤ scheduleVA ε η scheduleL N := by
    rw [ht_def]
    have hs : Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
        Real.sqrt (N : ℝ) / 16 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [div_pow, Real.sq_sqrt (by positivity)]
        have hlog' : Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) / 256 := by linarith [hlog]
        rw [div_le_iff₀ hεη]
        have hmul := mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg (N : ℝ))
        have hsq := Real.sq_sqrt hN0.le
        nlinarith [hmul, hsq]
    have h1 : 8 * (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) / 3 ≤
        8 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3 := by
      have : 8 * (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) / 3 =
          (8 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := by ring
      rw [this]
      have h2 : (8 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
          (8 * 64 / 3) * (Real.sqrt (N : ℝ) / 16) := by
        have : (0:ℝ) ≤ 8 * 64 / 3 := by norm_num
        exact mul_le_mul_of_nonneg_left hs this
      calc (8 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))
          ≤ (8 * 64 / 3) * (Real.sqrt (N : ℝ) / 16) := h2
        _ = 8 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3 := by ring
    refine h1.trans ?_
    calc 8 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3
        = 32 / 3 * Real.sqrt (N : ℝ) := by ring
      _ ≤ 40 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
          rw [le_div_iff₀ (by positivity)]
          have hεη1 : ε * η * (1 - η) ≤ 1 := by
            have h1 : ε * η ≤ 1 := by nlinarith [hε0.le, hε1, hη0.le]
            nlinarith [h1, h1η.le]
          have hεη1nn : 0 ≤ ε * η * (1 - η) := by positivity
          nlinarith [Real.sqrt_nonneg (N : ℝ), hεη1, hεη1nn]
      _ ≤ scheduleVA ε η scheduleL N := hVge
  -- exponent bound
  have hden : 2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3) ≤
      320 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
    have h1 : 8 * scheduleT ε η N / 3 ≤ scheduleVA ε η scheduleL N := hsmall
    have h2 : scheduleVA ε η scheduleL N ≤ 80 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := hVle
    have h3 : 0 ≤ scheduleVA ε η scheduleL N := by
      unfold scheduleVA
      positivity
    have h4 : 0 ≤ 8 * scheduleT ε η N / 3 := by
      unfold scheduleT
      positivity
    calc 2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3)
        ≤ 2 * (scheduleVA ε η scheduleL N + scheduleVA ε η scheduleL N) := by
          nlinarith
      _ = 4 * scheduleVA ε η scheduleL N := by ring
      _ ≤ 4 * (80 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) := by linarith
      _ = 320 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by ring
  have ht2 : scheduleT ε η N ^ 2 =
      4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) :=
    scheduleT_sq ε η N (by positivity)
  have hexp : 3 * Real.log (N : ℝ) ≤
      scheduleT ε η N ^ 2 / (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3)) := by
    have hdenpos : 0 < 2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3) := by
      have hVpos : 0 < scheduleVA ε η scheduleL N :=
        lt_of_lt_of_le (by positivity) hVge
      have htpos : 0 ≤ 8 * scheduleT ε η N / 3 := by
        unfold scheduleT
        positivity
      linarith
    rw [le_div_iff₀ hdenpos]
    have h1 : scheduleT ε η N ^ 2 = 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := ht2
    calc 3 * Real.log (N : ℝ) * (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3))
        ≤ 3 * Real.log (N : ℝ) * (320 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) := by
          have hlog3 : 0 ≤ 3 * Real.log (N : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left hden hlog3
      _ ≤ 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := by
          rw [show 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) =
              4096 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η) by ring]
          rw [show 3 * Real.log (N : ℝ) * (320 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) =
              960 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η * (1 - η)) by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1η' : (1 / 4 : ℝ) ≤ 1 - η := by linarith
          have hlog' : 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
            mul_nonneg (Real.sqrt_nonneg _) hlog0
          have hmul := mul_le_mul_of_nonneg_right h1η'
            (show 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (ε * η) by positivity)
          nlinarith [hmul]
      _ = scheduleT ε η N ^ 2 := h1.symm
  have hexp2 : Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3))) ≤
      Real.exp (-(3 * Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith [hexp]
  unfold scheduleErrA
  rw [ite_eq_left ⟨hN8, hC⟩]
  have he : 2 * (N : ℝ) * Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3))) ≤
      2 * (N : ℝ) * Real.exp (-(3 * Real.log (N : ℝ))) := by
    have : (0:ℝ) ≤ 2 * (N : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hexp2 this
  have h3 : Real.exp (-(3 * Real.log (N : ℝ))) ≤ 1 / (N : ℝ) ^ 3 :=
    exp_neg_three_log_le (by omega : 0 < N)
  have hN2 : (0:ℝ) < (N : ℝ) ^ 2 := by positivity
  calc 2 * (N : ℝ) * Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVA ε η scheduleL N + 8 * scheduleT ε η N / 3)))
      ≤ 2 * (N : ℝ) * Real.exp (-(3 * Real.log (N : ℝ))) := he
    _ ≤ 2 * (N : ℝ) * (1 / (N : ℝ) ^ 3) := by
        have h6 : 0 ≤ 2 * (N : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left h3 h6
    _ = 2 / (N : ℝ) ^ 2 := by
        field_simp

/-- The `D`-event error decays faster than `1/N`. -/
theorem eventually_scheduleErrD_le {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hηsmall : η ≤ 3 / 4) :
    ∀ᶠ N : ℕ in Filter.atTop, scheduleErrD ε η scheduleL N ≤ 2 / (N : ℝ) := by
  have hηpos : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  have hbig : ∀ᶠ N : ℕ in Filter.atTop,
      8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ) ∧
      256 * Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, (8 : ℕ) ≤ N := Filter.eventually_ge_atTop (8 : ℕ)
    have h2 : ∀ᶠ N : ℕ in Filter.atTop, 1 / (η * (1 - η)) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (1 / (η * (1 - η))))
    have h3 : ∀ᶠ N : ℕ in Filter.atTop,
        256 * Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) := by
      have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        eventually_log_le_quarter
      have hpow : ∀ᶠ N : ℕ in Filter.atTop,
          (256 : ℝ) / (ε * η) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
          tendsto_natCast_atTop_atTop
        exact ht.eventually (Filter.eventually_ge_atTop ((256 : ℝ) / (ε * η)))
      filter_upwards [hlog, hpow, Filter.eventually_ge_atTop 1] with N hlogN hpowN hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hroot : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
      have hεηpos : 0 < ε * η := mul_pos hε0 hη0
      have h1 : 256 * Real.log (N : ℝ) ≤ 256 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have : (0:ℝ) ≤ 256 := by norm_num
        exact mul_le_mul_of_nonneg_left hlogN this
      have h2 : 256 * (N : ℝ) ^ (1 / 4 : ℝ) ≤
          ε * η * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        have h1' : 256 ≤ ε * η * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [div_le_iff₀ hεηpos] at hpowN
          linarith [hpowN]
        calc 256 * (N : ℝ) ^ (1 / 4 : ℝ) ≤
            (ε * η * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg (by positivity) _)
          _ = ε * η * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      have h4 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [h4] at h2
      rw [← hroot] at h2
      simpa [one_div] using h1.trans h2
    exact h1.and (h2.and h3)
  filter_upwards [hbig] with N hbigN
  obtain ⟨hN8, hC, hlog⟩ := hbigN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hεη : 0 < ε * η := mul_pos hε0 hη0
  have h1η : (0 : ℝ) < 1 - η := by linarith
  have hεη1 : ε * η * (1 - η) ≤ 1 := by
    have h1 : ε * η ≤ 1 := by nlinarith [hε0.le, hε1, hη0.le]
    nlinarith [h1, h1η.le]
  have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    unfold scheduleL
    exact Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ)) (by positivity)
  have hLge : (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
    unfold scheduleL
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
      (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    nlinarith
  have hVle : scheduleVD ε η scheduleL N ≤
      128 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
    unfold scheduleVD
    rw [show 128 * (scheduleL N : ℝ) / (ε * (N : ℝ) * (η * (1 - η))) =
        128 * ((scheduleL N : ℝ) / (N : ℝ)) / (ε * η * (1 - η)) by
          field_simp]
    have hLN : (scheduleL N : ℝ) / (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ hN0]
      calc (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hLle
        _ = Real.sqrt (N : ℝ) * (N : ℝ) := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 128 * ((scheduleL N : ℝ) / (N : ℝ)) * (ε * η * (1 - η))
        = (128 * ((scheduleL N : ℝ) / (N : ℝ))) * (ε * η * (1 - η)) := by ring
      _ ≤ (128 * Real.sqrt (N : ℝ)) * (ε * η * (1 - η)) :=
          mul_le_mul_of_nonneg_right (by linarith [hLN]) (by positivity)
      _ = 128 * Real.sqrt (N : ℝ) * (ε * η * (1 - η)) := by ring
  have hVge : 64 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) ≤ scheduleVD ε η scheduleL N := by
    unfold scheduleVD
    rw [show 128 * (scheduleL N : ℝ) / (ε * (N : ℝ) * (η * (1 - η))) =
        128 * ((scheduleL N : ℝ) / (N : ℝ)) / (ε * η * (1 - η)) by
          field_simp]
    have hLN : Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN0]
      calc Real.sqrt (N : ℝ) / 2 * (N : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) / 2 := by ring
        _ ≤ (scheduleL N : ℝ) := hLge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 64 * Real.sqrt (N : ℝ) * (ε * η * (1 - η))
        = (128 * (Real.sqrt (N : ℝ) / 2)) * (ε * η * (1 - η)) := by ring
      _ ≤ (128 * ((scheduleL N : ℝ) / (N : ℝ))) * (ε * η * (1 - η)) :=
          mul_le_mul_of_nonneg_right (by linarith [hLN]) (by positivity)
      _ = 128 * ((scheduleL N : ℝ) / (N : ℝ)) * (ε * η * (1 - η)) := by ring
  have htdef : scheduleT ε η N =
      64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := rfl
  have hsmall : 2 * scheduleT ε η N / 3 ≤ scheduleVD ε η scheduleL N := by
    rw [htdef]
    have hs : Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
        Real.sqrt (N : ℝ) / 16 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [div_pow, Real.sq_sqrt (by positivity)]
        have hlog' : Real.log (N : ℝ) ≤ ε * η * Real.sqrt (N : ℝ) / 256 := by linarith [hlog]
        rw [div_le_iff₀ hεη]
        have hmul := mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg (N : ℝ))
        have hsq := Real.sq_sqrt hN0.le
        nlinarith [hmul, hsq]
    have h1 : 2 * (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) / 3 ≤
        2 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3 := by
      have : 2 * (64 * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))) / 3 =
          (2 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) := by ring
      rw [this]
      have h2 : (2 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) ≤
          (2 * 64 / 3) * (Real.sqrt (N : ℝ) / 16) := by
        have : (0 : ℝ) ≤ 2 * 64 / 3 := by norm_num
        exact mul_le_mul_of_nonneg_left hs this
      calc (2 * 64 / 3) * Real.sqrt (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η))
          ≤ (2 * 64 / 3) * (Real.sqrt (N : ℝ) / 16) := h2
        _ = 2 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3 := by ring
    refine h1.trans ?_
    calc 2 * (64 * (Real.sqrt (N : ℝ) / 16)) / 3
        = 8 / 3 * Real.sqrt (N : ℝ) := by ring
      _ ≤ 64 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
          rw [le_div_iff₀ (by positivity)]
          have hεη1' : 0 ≤ ε * η * (1 - η) := by positivity
          nlinarith [Real.sqrt_nonneg (N : ℝ), hεη1, hεη1']
      _ ≤ scheduleVD ε η scheduleL N := hVge
  have hden : 2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3) ≤
      512 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by
    have h1 : 2 * scheduleT ε η N / 3 ≤ scheduleVD ε η scheduleL N := hsmall
    have h2 : scheduleVD ε η scheduleL N ≤ 128 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := hVle
    have h3 : 0 ≤ scheduleVD ε η scheduleL N := by unfold scheduleVD; positivity
    have h4 : 0 ≤ 2 * scheduleT ε η N / 3 := by unfold scheduleT; positivity
    calc 2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3)
        ≤ 2 * (scheduleVD ε η scheduleL N + scheduleVD ε η scheduleL N) := by nlinarith
      _ = 4 * scheduleVD ε η scheduleL N := by ring
      _ ≤ 4 * (128 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) := by linarith
      _ = 512 * Real.sqrt (N : ℝ) / (ε * η * (1 - η)) := by ring
  have ht2 : scheduleT ε η N ^ 2 =
      4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) :=
    scheduleT_sq ε η N (by positivity)
  have hexp : 2 * Real.log (N : ℝ) ≤
      scheduleT ε η N ^ 2 / (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3)) := by
    have hdenpos : 0 < 2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3) := by
      have hVpos : 0 < scheduleVD ε η scheduleL N := lt_of_lt_of_le (by positivity) hVge
      have htpos : 0 ≤ 2 * scheduleT ε η N / 3 := by unfold scheduleT; positivity
      linarith
    rw [le_div_iff₀ hdenpos]
    rw [ht2]
    rw [show 4096 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η)) =
        4096 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η) by ring]
    calc 2 * Real.log (N : ℝ) * (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3))
        ≤ 2 * Real.log (N : ℝ) * (512 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) := by
          have hlog3 : 0 ≤ 2 * Real.log (N : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left hden hlog3
      _ ≤ 4096 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η) := by
          rw [show 2 * Real.log (N : ℝ) * (512 * Real.sqrt (N : ℝ) / (ε * η * (1 - η))) =
              1024 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (ε * η * (1 - η)) by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1η' : (1 / 4 : ℝ) ≤ 1 - η := by linarith
          have hmul := mul_le_mul_of_nonneg_right h1η'
            (show 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (ε * η) by positivity)
          nlinarith [hmul]
  have hexp2 : Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3))) ≤
      Real.exp (-(2 * Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith [hexp]
  unfold scheduleErrD
  rw [ite_eq_left ⟨hN8, hC⟩]
  have h3 : Real.exp (-(2 * Real.log (N : ℝ))) ≤ 1 / (N : ℝ) ^ 2 := by
    rw [show -(2 * Real.log (N : ℝ)) = -((2 : ℕ) * Real.log (N : ℝ)) by push_cast; ring]
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN0, one_div]
  calc (N : ℝ) * (2 * Real.exp (-(scheduleT ε η N ^ 2) /
        (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3))))
      ≤ (N : ℝ) * (2 * Real.exp (-(2 * Real.log (N : ℝ)))) := by
        have hNn : 0 ≤ (N : ℝ) := hN0.le
        have h2 : 2 * Real.exp (-(scheduleT ε η N ^ 2) /
            (2 * (scheduleVD ε η scheduleL N + 2 * scheduleT ε η N / 3))) ≤
            2 * Real.exp (-(2 * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp2 (by norm_num)
        exact mul_le_mul_of_nonneg_left h2 hNn
    _ ≤ (N : ℝ) * (2 * (1 / (N : ℝ) ^ 2)) := by
        have hNn : 0 ≤ (N : ℝ) := hN0.le
        have h2 : 2 * Real.exp (-(2 * Real.log (N : ℝ))) ≤ 2 * (1 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
        exact mul_le_mul_of_nonneg_left h2 hNn
    _ = 2 / (N : ℝ) := by
        field_simp

/-- Eventual side condition for the jump domination: `64 log N ≤ 9 L N`. -/
theorem eventually_64_log_le_scheduleL :
    ∀ᶠ N : ℕ in Filter.atTop,
      64 * Real.log (N : ℝ) ≤ 9 * (scheduleL N : ℝ) := by
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    eventually_log_le_quarter
  have hLge : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 8] with N hN8
    unfold scheduleL
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
      (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
    nlinarith
  filter_upwards [hlog, hLge, Filter.eventually_ge_atTop 16] with N hlogN hLgeN hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hquarter : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hLdiv : Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN0]
    calc Real.sqrt (N : ℝ) / 2 * (N : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) / 2 := by ring
      _ ≤ (scheduleL N : ℝ) := hLgeN
  have hmain : Real.log (N : ℝ) ≤ 2 * (scheduleL N : ℝ) / (N : ℝ) := by
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hlogN
      _ ≤ Real.sqrt (N : ℝ) := hquarter
      _ ≤ 2 * ((scheduleL N : ℝ) / (N : ℝ)) := by linarith [hLdiv]
      _ = 2 * (scheduleL N : ℝ) / (N : ℝ) := by ring
  have hN15 : (15 : ℝ) ≤ (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  calc 64 * Real.log (N : ℝ) ≤ 64 * (2 * (scheduleL N : ℝ) / (N : ℝ)) := by nlinarith
    _ ≤ 9 * (scheduleL N : ℝ) := by
        have hLnn : 0 ≤ (scheduleL N : ℝ) := Nat.cast_nonneg _
        rw [show 64 * (2 * (scheduleL N : ℝ) / (N : ℝ)) = 128 * (scheduleL N : ℝ) / (N : ℝ) by ring]
        rw [div_le_iff₀ hN0]
        nlinarith [hLnn, hN15]

/-- Eventually `log N ≤ c·N` for any positive `c`. -/
theorem eventually_log_le_linear (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ c * (N : ℝ) := by
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by norm_num) hN)
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
          Real.log_le_rpow_div hN0 (by norm_num)
      _ = 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, 4 / c ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_ge_atTop (4 / c))
  filter_upwards [hlog, hpow, Filter.eventually_ge_atTop 1] with N hlogN hpowN hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h4 : 4 ≤ c * (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [div_le_iff₀ hc] at hpowN
    linarith [hpowN]
  calc Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := hlogN
    _ ≤ (c * (N : ℝ) ^ (3 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le _)
    _ = c * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = c * (N : ℝ) := by
        rw [← Real.rpow_add hN0]
        norm_num

/-- Eventually `log N ≤ c·√N` for any positive `c`. -/
theorem eventually_log_le_mul_sqrt (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ c * Real.sqrt (N : ℝ) := by
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    eventually_log_le_quarter
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, 1 / c ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_ge_atTop (1 / c))
  filter_upwards [hlog, hpow, Filter.eventually_ge_atTop 1] with N hlogN hpowN hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hquarter_nonneg : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN0.le _
  have hquarter_sq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow]; norm_num
  have h1 : 1 ≤ c * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ hc] at hpowN
    linarith
  calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hlogN
    _ ≤ c * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        nlinarith [h1, hquarter_nonneg]
    _ = c * Real.sqrt (N : ℝ) := by rw [hquarter_sq]

/-- Generic Freedman-tail decay: if `t² = 64 V log N` and the jump term `J t/3` is at
most `V`, the tail is at most `A/N^16`. -/
theorem freedman_tail_le_inv_pow {A V J t : ℝ} {N : ℕ}
    (hN : 0 < N) (hA : 0 ≤ A) (hV : 0 < V) (hJ : 0 ≤ J) (ht0 : 0 ≤ t)
    (ht2 : t ^ 2 = 64 * V * Real.log (N : ℝ))
    (hJt : J * t / 3 ≤ V) :
    A * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))) ≤ A * (1 / (N : ℝ) ^ 16) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hJt0 : 0 ≤ J * t / 3 := by positivity
  have hdenpos : 0 < 2 * (V + J * t / 3) := by linarith
  have hden : 2 * (V + J * t / 3) ≤ 4 * V := by linarith
  have hratio : 16 * Real.log (N : ℝ) ≤ t ^ 2 / (2 * (V + J * t / 3)) := by
    rw [le_div_iff₀ hdenpos]
    rw [ht2]
    nlinarith [hden, hlog0]
  have hexp : Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))) ≤
      Real.exp (-(16 * Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith [hratio]
  have hexpN : Real.exp (-(16 * Real.log (N : ℝ))) = 1 / (N : ℝ) ^ 16 := by
    rw [show -(16 * Real.log (N : ℝ)) = -((16 : ℕ) * Real.log (N : ℝ)) by push_cast; ring]
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hN), one_div]
  calc A * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3)))
      ≤ A * Real.exp (-(16 * Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left hexp hA
    _ = A * (1 / (N : ℝ) ^ 16) := by rw [hexpN]

/-- Eventual side condition: `log N ≤ (9/16) L N` for `L N = ⌊N√N⌋`. -/
theorem eventually_log_le_scheduleL :
    ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (N : ℝ) ≤ 9 / 16 * (scheduleL N : ℝ) := by
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    eventually_log_le_quarter
  have hLge : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 8] with N hN8
    unfold scheduleL
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
      (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
    nlinarith
  filter_upwards [hlog, hLge, Filter.eventually_ge_atTop 16] with N hlogN hLgeN hN8
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    linarith
  have hquarter : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) :=
    Real.rpow_le_self_of_one_le hN1 (by norm_num)
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 16 ≤ N))
  have hmid : (N : ℝ) ≤ 9 / 16 * ((N : ℝ) * Real.sqrt (N : ℝ) / 2) := by
    have h1 : (1 : ℝ) ≤ 9 / 16 * (Real.sqrt (N : ℝ) / 2) := by nlinarith [hsqrt4]
    nlinarith [h1, hN1]
  calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hlogN
    _ ≤ (N : ℝ) := hquarter
    _ ≤ 9 / 16 * ((N : ℝ) * Real.sqrt (N : ℝ) / 2) := hmid
    _ ≤ 9 / 16 * (scheduleL N : ℝ) := by linarith [hLgeN]

/-- The `φφᵀ` drift error decays faster than `N⁻¹⁵`. -/
theorem eventually_errPhi_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      errPhi N (scheduleL N) q (schedTPhi q scheduleL N) ≤ 2 / (N : ℝ) ^ 15 := by
  filter_upwards [eventually_log_le_scheduleL, Filter.eventually_ge_atTop 16]
    with N hlogL hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hLpos : 0 < (scheduleL N : ℝ) := by
    unfold scheduleL
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    linarith
  have hq1q : 0 < 1 - q := by linarith
  have hfacpos : 0 < (1 - q) / (2 * q * (N : ℝ)) := by positivity
  set F : ℝ := ((1 - q) / (2 * q * (N : ℝ))) ^ 2 with hF
  set V : ℝ := phiVarBudget N (scheduleL N) q with hV
  set J : ℝ := phiJumpBudget N q with hJ
  set t : ℝ := schedTPhi q scheduleL N with ht
  have hVval : V = F * (16384 * (scheduleL N : ℝ) * (N : ℝ)) := by
    rw [hV, hF]; unfold phiVarBudget; ring
  have hJval : J = (1 - q) / (2 * q * (N : ℝ)) * (32 * Real.sqrt (N : ℝ) + 32) := by
    rw [hJ]; rfl
  have hVpos : 0 < V := by
    rw [hVval]
    have : 0 < F := by rw [hF]; positivity
    positivity
  have hJ0 : 0 ≤ J := by
    rw [hJval]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; unfold schedTPhi; positivity
  have ht2 : t ^ 2 = 64 * V * Real.log (N : ℝ) := by
    rw [ht]
    unfold schedTPhi
    have hVdef : V = phiVarBudget N (scheduleL N) q := rfl
    rw [hVdef]
    rw [show (8 * Real.sqrt (phiVarBudget N (scheduleL N) q * Real.log (N : ℝ))) ^ 2 =
        64 * (phiVarBudget N (scheduleL N) q * Real.log (N : ℝ)) by
      rw [show (8 * Real.sqrt (phiVarBudget N (scheduleL N) q * Real.log (N : ℝ))) ^ 2 =
          64 * (Real.sqrt (phiVarBudget N (scheduleL N) q * Real.log (N : ℝ))) ^ 2 by ring]
      rw [Real.sq_sqrt (by positivity)]]
    ring
  have hkey : 64 * (32 * Real.sqrt (N : ℝ) + 32) ^ 2 * Real.log (N : ℝ) ≤
      147456 * (scheduleL N : ℝ) * (N : ℝ) := by
    have hsq : (32 * Real.sqrt (N : ℝ) + 32) ^ 2 =
        1024 * (N : ℝ) + 2048 * Real.sqrt (N : ℝ) + 1024 := by
      rw [show (32 * Real.sqrt (N : ℝ) + 32) ^ 2 =
          1024 * (Real.sqrt (N : ℝ)) ^ 2 + 2048 * Real.sqrt (N : ℝ) + 1024 by ring]
      rw [Real.sq_sqrt hN0.le]
    have hsqrtle : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    have hA2 : (32 * Real.sqrt (N : ℝ) + 32) ^ 2 ≤ 4096 * (N : ℝ) := by
      rw [hsq]; nlinarith
    have hLNN : (N : ℝ) ≤ 4 * (scheduleL N : ℝ) := by
      have hLge : (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
        unfold scheduleL
        have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
        have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
          have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
          have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
            rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
            exact Real.sqrt_le_sqrt (by linarith)
          nlinarith
        have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
          (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
        nlinarith [hx]
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt hN1
      nlinarith [hLge, hsqrt1]
    calc 64 * (32 * Real.sqrt (N : ℝ) + 32) ^ 2 * Real.log (N : ℝ)
        ≤ 64 * (4096 * (N : ℝ)) * Real.log (N : ℝ) := by
          have : 0 ≤ 64 * Real.log (N : ℝ) := by positivity
          nlinarith
      _ = 262144 * (Real.log (N : ℝ) * (N : ℝ)) := by ring
      _ ≤ 262144 * (9 / 16 * (scheduleL N : ℝ) * (N : ℝ)) := by
          have : 0 ≤ 262144 * (N : ℝ) := by positivity
          nlinarith [hlogL]
      _ = 147456 * (scheduleL N : ℝ) * (N : ℝ) := by ring
  have hJt : J * t / 3 ≤ V := by
    have hsq : (J * t / 3) ^ 2 ≤ V ^ 2 := by
      rw [div_pow, mul_pow, ht2]
      have hF2 : 0 < F := by rw [hF]; positivity
      have hB : 0 < 16384 * (scheduleL N : ℝ) * (N : ℝ) := by positivity
      have hV2 : V = F * (16384 * (scheduleL N : ℝ) * (N : ℝ)) := hVval
      have hJ2 : J ^ 2 = F * (32 * Real.sqrt (N : ℝ) + 32) ^ 2 := by
        rw [hJval, hF]; ring
      rw [hJ2, hV2]
      rw [show (F * (32 * Real.sqrt (N : ℝ) + 32) ^ 2) * (64 * (F * (16384 * (scheduleL N : ℝ) * (N : ℝ))) * Real.log (N : ℝ)) / 3 ^ 2 =
          (F ^ 2 * (16384 * (scheduleL N : ℝ) * (N : ℝ))) *
            (64 * (32 * Real.sqrt (N : ℝ) + 32) ^ 2 * Real.log (N : ℝ)) / 9 by ring]
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 9)]
      calc (F ^ 2 * (16384 * (scheduleL N : ℝ) * (N : ℝ))) *
            (64 * (32 * Real.sqrt (N : ℝ) + 32) ^ 2 * Real.log (N : ℝ))
          ≤ (F ^ 2 * (16384 * (scheduleL N : ℝ) * (N : ℝ))) *
              (147456 * (scheduleL N : ℝ) * (N : ℝ)) := by
            have h9F : 0 ≤ F ^ 2 * (16384 * (scheduleL N : ℝ) * (N : ℝ)) := by positivity
            nlinarith [hkey, h9F]
        _ = (F * (16384 * (scheduleL N : ℝ) * (N : ℝ))) ^ 2 * 9 := by ring
    have hJt0 : 0 ≤ J * t / 3 := by positivity
    nlinarith [hsq, hJt0, sq_nonneg (V - J * t / 3)]
  have hmain := freedman_tail_le_inv_pow (A := 2 * (N : ℝ)) (V := V) (J := J) (t := t)
    (by omega : 0 < N) (by positivity) hVpos hJ0 ht0 ht2 hJt
  have : 2 * (N : ℝ) * (1 / (N : ℝ) ^ 16) = 2 / (N : ℝ) ^ 15 := by
    field_simp
  unfold errPhi
  rw [show (schedTPhi q scheduleL N) ^ 2 = t ^ 2 by rw [ht]]
  rw [show phiVarBudget N (scheduleL N) q = V from rfl, show phiJumpBudget N q = J from rfl]
  calc 2 * (N : ℝ) * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3)))
      ≤ 2 * (N : ℝ) * (1 / (N : ℝ) ^ 16) := hmain
    _ = 2 / (N : ℝ) ^ 15 := this

/-- If `V = L J²` and `64 log N ≤ 9 L`, then the Freedman jump term is dominated:
`J t/3 ≤ V` whenever `t² = 64 V log N`. -/
theorem jump_term_le {J V t L : ℝ} {N : ℕ}
    (hJ : 0 ≤ J) (hL : 0 < L) (hV : V = L * J ^ 2) (ht0 : 0 ≤ t)
    (ht2 : t ^ 2 = 64 * V * Real.log (N : ℝ))
    (hlogL : 64 * Real.log (N : ℝ) ≤ 9 * L) :
    J * t / 3 ≤ V := by
  by_cases hJ0 : J = 0
  · rw [hV, hJ0]
    simp
  have hJpos : 0 < J := lt_of_le_of_ne hJ (Ne.symm hJ0)
  have hVpos : 0 < V := by rw [hV]; positivity
  have hsq : (J * t / 3) ^ 2 ≤ V ^ 2 := by
    rw [div_pow, mul_pow, ht2, hV]
    have hm := mul_le_mul_of_nonneg_left hlogL
      (show 0 ≤ J ^ 4 * L / 9 by positivity)
    nlinarith [hm, sq_nonneg J, hL.le, hJ]
  have hJt0 : 0 ≤ J * t / 3 := by positivity
  nlinarith [hsq, hJt0, sq_nonneg (V - J * t / 3)]

/-- The schedule length is nonnegative. -/
theorem scheduleL_nonneg (N : ℕ) : 0 ≤ (scheduleL N : ℝ) := Nat.cast_nonneg _

/-- The schedule length is at most `N√N`. -/
theorem scheduleL_le (N : ℕ) : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
  unfold scheduleL
  exact Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ)) (by positivity)

/-- The matrix-`μφ` drift error decays faster than `N⁻¹⁵`. -/
theorem eventually_errMuMatrix_le {q ε η : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      errMuMatrix N (scheduleL N) q ε η (schedTMu q ε η scheduleL N) ≤ 2 / (N : ℝ) ^ 15 := by
  filter_upwards [eventually_64_log_le_scheduleL, Filter.eventually_ge_atTop 16]
    with N hlogL hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hLpos : 0 < (scheduleL N : ℝ) := by
    unfold scheduleL
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    linarith
  have hq1q : 0 < 1 - q := by linarith
  set J : ℝ := muPhiJumpBudget N q ε η with hJdef
  set V : ℝ := muPhiVarBudget N (scheduleL N) q ε η with hVdef
  have hJval : J = (1 - q) / (q * (N : ℝ)) * (2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η) := by
    rw [hJdef]; rfl
  have hJpos : 0 < J := by
    rw [hJval]; unfold muPhiJumpConst; positivity
  have hJ0 : 0 ≤ J := hJpos.le
  have hVJ : V = (scheduleL N : ℝ) * J ^ 2 := by
    rw [hVdef, hJdef]
    unfold muPhiVarBudget muPhiJumpBudget
    ring
  have hVpos : 0 < V := by rw [hVJ]; positivity
  set t : ℝ := schedTMu q ε η scheduleL N with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; unfold schedTMu; positivity
  have ht2 : t ^ 2 = 64 * V * Real.log (N : ℝ) := by
    rw [htdef]
    unfold schedTMu
    have hVeq : V = muPhiVarBudget N (scheduleL N) q ε η := rfl
    rw [hVeq]
    rw [show (8 * Real.sqrt (muPhiVarBudget N (scheduleL N) q ε η * Real.log (N : ℝ))) ^ 2 =
        64 * (Real.sqrt (muPhiVarBudget N (scheduleL N) q ε η * Real.log (N : ℝ))) ^ 2 by ring]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hJt : J * t / 3 ≤ V := jump_term_le hJ0 hLpos hVJ ht0 ht2 hlogL
  have hmain := freedman_tail_le_inv_pow (A := 2 * (N : ℝ)) (V := V) (J := J) (t := t)
    (by omega : 0 < N) (by positivity) hVpos hJ0 ht0 ht2 hJt
  have : 2 * (N : ℝ) * (1 / (N : ℝ) ^ 16) = 2 / (N : ℝ) ^ 15 := by field_simp
  unfold errMuMatrix
  rw [show (schedTMu q ε η scheduleL N) ^ 2 = t ^ 2 by rw [htdef]]
  rw [show muPhiVarBudget N (scheduleL N) q ε η = V from rfl,
    show muPhiJumpBudget N q ε η = J from rfl]
  calc 2 * (N : ℝ) * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3)))
      ≤ 2 * (N : ℝ) * (1 / (N : ℝ) ^ 16) := hmain
    _ = 2 / (N : ℝ) ^ 15 := this

/-- The `μ`-stability error decays faster than `N⁻¹⁴`. -/
theorem eventually_errMuStab_le :
    ∀ᶠ N : ℕ in Filter.atTop,
      errMuStab N (scheduleL N) (schedDMu scheduleL N) ≤ 4 / (N : ℝ) ^ 14 := by
  filter_upwards [eventually_64_log_le_scheduleL, Filter.eventually_ge_atTop 16]
    with N hlogL hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hLpos : 0 < (scheduleL N : ℝ) := by
    unfold scheduleL
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    linarith
  set J : ℝ := 4 / (N : ℝ) with hJdef
  set V : ℝ := (scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 with hVdef
  have hJpos : 0 < J := by rw [hJdef]; positivity
  have hVJ : V = (scheduleL N : ℝ) * J ^ 2 := by rw [hVdef, hJdef]
  have hVpos : 0 < V := by rw [hVJ]; positivity
  set t : ℝ := schedDMu scheduleL N with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; unfold schedDMu; positivity
  have ht2 : t ^ 2 = 64 * V * Real.log (N : ℝ) := by
    rw [htdef]
    unfold schedDMu
    have hVeq : V = (scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 := rfl
    rw [hVeq]
    rw [show (8 * Real.sqrt ((scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ))) ^ 2 =
        64 * (Real.sqrt ((scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ))) ^ 2 by ring]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hJt : J * t / 3 ≤ V := jump_term_le hJpos.le hLpos hVJ ht0 ht2 hlogL
  have hmain := freedman_tail_le_inv_pow (A := ((scheduleL N : ℝ) + 1) * 2) (V := V) (J := J) (t := t)
    (by omega : 0 < N) (by positivity) hVpos hJpos.le ht0 ht2 hJt
  have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := scheduleL_le N
  have hLpow : (scheduleL N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    calc (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hLle
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
  have hA : ((scheduleL N : ℝ) + 1) * 2 ≤ 4 * (N : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.one_rpow (3 / 2 : ℝ)]
      exact Real.rpow_le_rpow (by norm_num) hN1 (by norm_num)
    nlinarith [hLpow, h1]
  unfold errMuStab
  calc ((scheduleL N : ℝ) + 1) * (2 * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))))
      = ((scheduleL N : ℝ) + 1) * 2 * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))) := by ring
    _ ≤ ((scheduleL N : ℝ) + 1) * 2 * (1 / (N : ℝ) ^ 16) := hmain
    _ ≤ 4 * (N : ℝ) ^ (3 / 2 : ℝ) * (1 / (N : ℝ) ^ 16) := by
        have h1 : 0 ≤ 1 / (N : ℝ) ^ 16 := by positivity
        exact mul_le_mul_of_nonneg_right hA h1
    _ ≤ 4 / (N : ℝ) ^ 14 := by
        have hpow : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN0, Real.rpow_one]
        have hx : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
        rw [hpow]
        have hpow16 : (N : ℝ) ^ 16 = (N : ℝ) ^ 14 * (N : ℝ) ^ 2 := by ring
        rw [hpow16]
        rw [show 4 * ((N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (1 / ((N : ℝ) ^ 14 * (N : ℝ) ^ 2)) =
            4 * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ 15 by
          field_simp]
        have hxle : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) :=
          Real.rpow_le_self_of_one_le hN1 (by norm_num)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hxle, pow_pos hN0 14]

/-- The Duhamel drift error decays faster than `N⁻¹³`. -/
theorem eventually_errDuhamel_le {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      errDuhamel N (scheduleL N) q (1 / 4) (schedTW q (1 / 4) N) ≤ 4 / (N : ℝ) ^ 13 := by
  filter_upwards [eventually_log_le_linear (9 / 16) (by norm_num),
    Filter.eventually_ge_atTop 16] with N hlogN hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hq1qle : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hLpos : 0 < (scheduleL N : ℝ) := by
    unfold scheduleL
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    linarith
  set J : ℝ := 64 * (1 + 1 / 4) with hJdef
  set V : ℝ := (64 * (1 + 1 / 4)) ^ 2 * (N : ℝ) / (q * (1 - q)) with hVdef
  have hJpos : 0 < J := by rw [hJdef]; norm_num
  have hL'pos : 0 < (N : ℝ) / (q * (1 - q)) := by positivity
  have hVJ : V = ((N : ℝ) / (q * (1 - q))) * J ^ 2 := by
    rw [hVdef, hJdef]; ring
  have hVpos : 0 < V := by rw [hVJ]; positivity
  set t : ℝ := schedTW q (1 / 4) N with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; unfold schedTW; positivity
  have ht2 : t ^ 2 = 64 * V * Real.log (N : ℝ) := by
    rw [htdef]
    unfold schedTW
    have hVeq : V = (64 * (1 + 1 / 4)) ^ 2 * (N : ℝ) / (q * (1 - q)) := rfl
    rw [hVeq]
    rw [show (8 * Real.sqrt ((64 * (1 + 1 / 4)) ^ 2 * (N : ℝ) / (q * (1 - q)) *
        Real.log (N : ℝ))) ^ 2 =
        64 * (Real.sqrt ((64 * (1 + 1 / 4)) ^ 2 * (N : ℝ) / (q * (1 - q)) *
          Real.log (N : ℝ))) ^ 2 by ring]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hlogL' : 64 * Real.log (N : ℝ) ≤ 9 * ((N : ℝ) / (q * (1 - q))) := by
    have hlog' : Real.log (N : ℝ) ≤ 9 / 16 * (N : ℝ) := by linarith [hlogN]
    rw [show 9 * ((N : ℝ) / (q * (1 - q))) = 9 * (N : ℝ) / (q * (1 - q)) by ring]
    rw [le_div_iff₀ hq1q]
    nlinarith [hlog', hq1qle, hq0.le, hq1.le, hN1]
  have hJt : J * t / 3 ≤ V := jump_term_le hJpos.le hL'pos hVJ ht0 ht2 hlogL'
  have hmain := freedman_tail_le_inv_pow
    (A := (N : ℝ) * ((scheduleL N : ℝ) + 1) * 2) (V := V) (J := J) (t := t)
    (by omega : 0 < N) (by positivity) hVpos hJpos.le ht0 ht2 hJt
  have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := scheduleL_le N
  have hLpow : (scheduleL N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    calc (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hLle
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
  have hA : (N : ℝ) * ((scheduleL N : ℝ) + 1) * 2 ≤ 4 * (N : ℝ) ^ (5 / 2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.one_rpow (3 / 2 : ℝ)]
      exact Real.rpow_le_rpow (by norm_num) hN1 (by norm_num)
    have hN52 : (N : ℝ) ^ (5 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hN0, Real.rpow_one]
    rw [hN52]
    nlinarith [hLpow, h1, hN1]
  unfold errDuhamel
  calc (N : ℝ) * ((scheduleL N : ℝ) + 1) *
        (2 * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))))
      = (N : ℝ) * ((scheduleL N : ℝ) + 1) * 2 *
          Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))) := by ring
    _ ≤ (N : ℝ) * ((scheduleL N : ℝ) + 1) * 2 * (1 / (N : ℝ) ^ 16) := hmain
    _ ≤ 4 * (N : ℝ) ^ (5 / 2 : ℝ) * (1 / (N : ℝ) ^ 16) := by
        have h1 : 0 ≤ 1 / (N : ℝ) ^ 16 := by positivity
        exact mul_le_mul_of_nonneg_right hA h1
    _ ≤ 4 / (N : ℝ) ^ 13 := by
        have hpow : (N : ℝ) ^ (5 / 2 : ℝ) = (N : ℝ) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hN0,
            Real.rpow_natCast]
        rw [hpow]
        have hxle : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) :=
          Real.rpow_le_self_of_one_le hN1 (by norm_num)
        rw [show 4 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (1 / (N : ℝ) ^ 16) =
            4 * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ 14 by
          field_simp]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hxle, pow_pos hN0 13]

/-- The coordinate `μφ` drift error (times `N`) decays faster than `N⁻¹⁵`. -/
theorem eventually_errMuCoord_le {q ε η : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * errMuCoord N (scheduleL N) q ε η
        (((1 - q) / (q * (N : ℝ))) * schedTMuC q ε η scheduleL N) ≤ 2 / (N : ℝ) ^ 15 := by
  filter_upwards [eventually_log_le_mul_sqrt q hq0, Filter.eventually_ge_atTop 16]
    with N hlogq hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hη1' : 0 < 1 - η := by linarith
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hLpos : 0 < (scheduleL N : ℝ) := by
    unfold scheduleL
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    linarith
  have hLdiv : Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN0]
    calc Real.sqrt (N : ℝ) / 2 * (N : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) / 2 := by ring
      _ ≤ (scheduleL N : ℝ) := by
          unfold scheduleL
          have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
          have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
            have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
            have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
              rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
              exact Real.sqrt_le_sqrt (by linarith)
            nlinarith
          have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
            (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
          nlinarith
  set J : ℝ := (1 - q) / (q * (N : ℝ)) * (14 * (ε * η * (1 - η))⁻¹) with hJdef
  set V : ℝ := muPhiCoordConst ε η * (1 - q) ^ 2 * (scheduleL N : ℝ) / (q * (N : ℝ) ^ 3) with hVdef
  set Lc : ℝ := 4096 * q * (scheduleL N : ℝ) / (196 * (N : ℝ)) with hLc
  have hJpos : 0 < J := by rw [hJdef]; positivity
  have hLpos' : 0 < Lc := by rw [hLc]; positivity
  have hVJ : V = Lc * J ^ 2 := by
    rw [hVdef, hJdef, hLc]
    unfold muPhiCoordConst
    field_simp
    norm_num
  have hVpos : 0 < V := by rw [hVJ]; positivity
  set t : ℝ := ((1 - q) / (q * (N : ℝ))) * schedTMuC q ε η scheduleL N with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; unfold schedTMuC; positivity
  have hcancel : t = 8 * Real.sqrt (V * Real.log (N : ℝ)) := by
    rw [htdef]
    unfold schedTMuC
    have hVeq : V = muPhiCoordConst ε η * (1 - q) ^ 2 * (scheduleL N : ℝ) /
        (q * (N : ℝ) ^ 3) := rfl
    rw [hVeq]
    field_simp
  have ht2 : t ^ 2 = 64 * V * Real.log (N : ℝ) := by
    rw [hcancel]
    rw [show (8 * Real.sqrt (V * Real.log (N : ℝ))) ^ 2 =
        64 * (Real.sqrt (V * Real.log (N : ℝ))) ^ 2 by ring]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hlogL' : 64 * Real.log (N : ℝ) ≤ 9 * Lc := by
    have h1 : Real.log (N : ℝ) ≤ q * Real.sqrt (N : ℝ) := hlogq
    have h2 : Real.sqrt (N : ℝ) ≤ 2 * ((scheduleL N : ℝ) / (N : ℝ)) := by linarith [hLdiv]
    have hLnn : 0 ≤ (scheduleL N : ℝ) / (N : ℝ) := by positivity
    have h3 : 64 * Real.log (N : ℝ) ≤ 128 * q * ((scheduleL N : ℝ) / (N : ℝ)) := by
      nlinarith [h1, h2, hq0.le]
    have h4 : 128 * q * ((scheduleL N : ℝ) / (N : ℝ)) ≤ 9 * Lc := by
      rw [hLc]
      rw [show 9 * (4096 * q * (scheduleL N : ℝ) / (196 * (N : ℝ))) =
          36864 * q * ((scheduleL N : ℝ) / (N : ℝ)) / 196 by field_simp; ring]
      have h5 : 0 ≤ q * ((scheduleL N : ℝ) / (N : ℝ)) := by positivity
      nlinarith [h5]
    linarith
  have hJt : J * t / 3 ≤ V := jump_term_le hJpos.le hLpos' hVJ ht0 ht2 hlogL'
  have hmain := freedman_tail_le_inv_pow (A := (2 : ℝ)) (V := V) (J := J) (t := t)
    (by omega : 0 < N) (by norm_num) hVpos hJpos.le ht0 ht2 hJt
  unfold errMuCoord
  calc (N : ℝ) * (2 * Real.exp (-(t ^ 2) / (2 * (V + J * t / 3))))
      ≤ (N : ℝ) * (2 * (1 / (N : ℝ) ^ 16)) :=
        mul_le_mul_of_nonneg_left hmain hN0.le
    _ = 2 / (N : ℝ) ^ 15 := by field_simp

/-- The drift good-`N` predicate holds eventually. -/
theorem eventually_scheduleGoodDrift {ε η : ℝ} (_hε0 : 0 < ε) (hη0 : 0 < η)
    (hη1 : η < 1) :
    ∀ᶠ N : ℕ in Filter.atTop, scheduleGoodDrift ε η scheduleL N := by
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, 8 ≤ N := Filter.eventually_ge_atTop (8 : ℕ)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, 1 / (η * (1 - η)) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_ge_atTop (1 / (η * (1 - η))))
  have h3 : ∀ᶠ N : ℕ in Filter.atTop,
      schedDMu scheduleL N ≤ η * (1 - η) / 16 := by
    have hlog : ∀ᶠ N : ℕ in Filter.atTop,
        Real.log (N : ℝ) ≤ ((η * (1 - η)) ^ 2 / 262144) * Real.sqrt (N : ℝ) :=
      eventually_log_le_mul_sqrt _ (by positivity)
    filter_upwards [hlog, Filter.eventually_ge_atTop 16] with N hlogN hN16
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := scheduleL_le N
    have hL0 : 0 ≤ (scheduleL N : ℝ) := Nat.cast_nonneg _
    have hmul : (scheduleL N : ℝ) * Real.log (N : ℝ) ≤
        ((η * (1 - η)) ^ 2 / 262144) * (N : ℝ) ^ 2 := by
      have hprod : (scheduleL N : ℝ) * Real.log (N : ℝ) ≤
          ((N : ℝ) * Real.sqrt (N : ℝ)) * (((η * (1 - η)) ^ 2 / 262144) * Real.sqrt (N : ℝ)) := by
        exact mul_le_mul hLle hlogN (Real.log_nonneg hN1) (by positivity)
      calc (scheduleL N : ℝ) * Real.log (N : ℝ)
          ≤ ((N : ℝ) * Real.sqrt (N : ℝ)) * (((η * (1 - η)) ^ 2 / 262144) * Real.sqrt (N : ℝ)) := hprod
        _ = ((η * (1 - η)) ^ 2 / 262144) * ((N : ℝ) * (Real.sqrt (N : ℝ)) ^ 2) := by ring
        _ = ((η * (1 - η)) ^ 2 / 262144) * (N : ℝ) ^ 2 := by
            rw [Real.sq_sqrt hN0.le]; ring
    have hsq : (schedDMu scheduleL N) ^ 2 ≤ (η * (1 - η) / 16) ^ 2 := by
      unfold schedDMu
      rw [show (8 * Real.sqrt ((scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ))) ^ 2 =
          64 * (((scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ))) by
        rw [show (8 * Real.sqrt ((scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ))) ^ 2 =
            64 * (Real.sqrt ((scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ))) ^ 2 by ring]
        rw [Real.sq_sqrt (by positivity)]]
      have hkey : 64 * ((scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ)) ≤
          (η * (1 - η) / 16) ^ 2 := by
        rw [show 64 * ((scheduleL N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ)) =
            1024 * ((scheduleL N : ℝ) * Real.log (N : ℝ)) / (N : ℝ) ^ 2 by field_simp; ring]
        rw [div_le_iff₀ (by positivity : (0:ℝ) < (N : ℝ) ^ 2)]
        have hkey2 : (η * (1 - η) / 16) ^ 2 * (N : ℝ) ^ 2 =
            ((η * (1 - η)) ^ 2 / 256) * (N : ℝ) ^ 2 := by ring
        rw [hkey2]
        nlinarith [hmul]
      linarith [hkey]
    have hspos : 0 ≤ schedDMu scheduleL N := by unfold schedDMu; positivity
    have htarget : 0 ≤ η * (1 - η) / 16 := by positivity
    nlinarith [hsq, hspos, htarget, sq_nonneg (η * (1 - η) / 16 - schedDMu scheduleL N)]
  filter_upwards [h1, h2, h3] with N hN8 hNc hNd
  unfold scheduleGoodDrift
  exact ⟨hN8, hNc, hNd⟩

/-- `1/N^b ≤ 1/N^a` for `1 ≤ N` and `a ≤ b`. -/
theorem inv_pow_le_inv_pow {N a b : ℕ} (hN : (1 : ℝ) ≤ (N : ℝ)) (hab : a ≤ b) :
    (1 : ℝ) / (N : ℝ) ^ b ≤ 1 / (N : ℝ) ^ a := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  rw [div_le_div_iff₀ (pow_pos hN0 b) (pow_pos hN0 a)]
  have h : (N : ℝ) ^ a ≤ (N : ℝ) ^ b := pow_le_pow_right₀ hN hab
  nlinarith [h]

/-- The total scheduled drift error is eventually below `20/N¹³`. -/
theorem eventually_scheduleErrDriftAll_le {q ε η : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      scheduleErrDriftAll q ε η (1 / 4) scheduleL N ≤ 20 / (N : ℝ) ^ 13 := by
  filter_upwards [eventually_scheduleGoodDrift hε0 hη0 hη1,
    eventually_errPhi_le hq0 hq1, eventually_errMuMatrix_le hq0 hq1 hε0 hη0 hη1,
    eventually_errMuCoord_le hq0 hq1 hε0 hη0 hη1, eventually_errMuStab_le,
    eventually_errDuhamel_le hq0 hq1 hε0 hε1,
    Filter.eventually_ge_atTop 1] with N hgood hphi hmu hcoord hstab hduh hN1
  unfold scheduleErrDriftAll
  rw [ite_eq_left hgood]
  unfold schedErrDrift
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hphi' : errPhi N (scheduleL N) q (schedTPhi q scheduleL N) ≤ 2 / (N : ℝ) ^ 13 := by
    refine hphi.trans ?_
    calc 2 / (N : ℝ) ^ 15 = 2 * (1 / (N : ℝ) ^ 15) := by ring
      _ ≤ 2 * (1 / (N : ℝ) ^ 13) := by
          exact mul_le_mul_of_nonneg_left (inv_pow_le_inv_pow hN1' (by norm_num : 13 ≤ 15))
            (by norm_num)
      _ = 2 / (N : ℝ) ^ 13 := by ring
  have hmu' : errMuMatrix N (scheduleL N) q ε η (schedTMu q ε η scheduleL N) ≤ 2 / (N : ℝ) ^ 13 := by
    refine hmu.trans ?_
    calc 2 / (N : ℝ) ^ 15 = 2 * (1 / (N : ℝ) ^ 15) := by ring
      _ ≤ 2 * (1 / (N : ℝ) ^ 13) := by
          exact mul_le_mul_of_nonneg_left (inv_pow_le_inv_pow hN1' (by norm_num : 13 ≤ 15))
            (by norm_num)
      _ = 2 / (N : ℝ) ^ 13 := by ring
  have hcoord' : (N : ℝ) * errMuCoord N (scheduleL N) q ε η
      (((1 - q) / (q * (N : ℝ))) * schedTMuC q ε η scheduleL N) ≤ 2 / (N : ℝ) ^ 13 := by
    refine hcoord.trans ?_
    calc 2 / (N : ℝ) ^ 15 = 2 * (1 / (N : ℝ) ^ 15) := by ring
      _ ≤ 2 * (1 / (N : ℝ) ^ 13) := by
          exact mul_le_mul_of_nonneg_left (inv_pow_le_inv_pow hN1' (by norm_num : 13 ≤ 15))
            (by norm_num)
      _ = 2 / (N : ℝ) ^ 13 := by ring
  have hstab' : errMuStab N (scheduleL N) (schedDMu scheduleL N) ≤ 4 / (N : ℝ) ^ 13 := by
    refine hstab.trans ?_
    calc 4 / (N : ℝ) ^ 14 = 4 * (1 / (N : ℝ) ^ 14) := by ring
      _ ≤ 4 * (1 / (N : ℝ) ^ 13) := by
          exact mul_le_mul_of_nonneg_left (inv_pow_le_inv_pow hN1' (by norm_num : 13 ≤ 14))
            (by norm_num)
      _ = 4 / (N : ℝ) ^ 13 := by ring
  have hpos : 0 ≤ 1 / (N : ℝ) ^ 13 := by positivity
  have hphi'' : errPhi N (scheduleL N) q (schedTPhi q scheduleL N) ≤
      2 * (1 / (N : ℝ) ^ 13) := by
    rw [show 2 * (1 / (N : ℝ) ^ 13) = 2 / (N : ℝ) ^ 13 by ring]; exact hphi'
  have hmu'' : errMuMatrix N (scheduleL N) q ε η (schedTMu q ε η scheduleL N) ≤
      2 * (1 / (N : ℝ) ^ 13) := by
    rw [show 2 * (1 / (N : ℝ) ^ 13) = 2 / (N : ℝ) ^ 13 by ring]; exact hmu'
  have hcoord'' : (N : ℝ) * errMuCoord N (scheduleL N) q ε η
      (((1 - q) / (q * (N : ℝ))) * schedTMuC q ε η scheduleL N) ≤
      2 * (1 / (N : ℝ) ^ 13) := by
    rw [show 2 * (1 / (N : ℝ) ^ 13) = 2 / (N : ℝ) ^ 13 by ring]; exact hcoord'
  have hstab'' : errMuStab N (scheduleL N) (schedDMu scheduleL N) ≤
      4 * (1 / (N : ℝ) ^ 13) := by
    rw [show 4 * (1 / (N : ℝ) ^ 13) = 4 / (N : ℝ) ^ 13 by ring]; exact hstab'
  have hduh'' : errDuhamel N (scheduleL N) q (1 / 4) (schedTW q (1 / 4) N) ≤
      4 * (1 / (N : ℝ) ^ 13) := by
    rw [show 4 * (1 / (N : ℝ) ^ 13) = 4 / (N : ℝ) ^ 13 by ring]; exact hduh
  rw [show (20 : ℝ) / (N : ℝ) ^ 13 = 20 * (1 / (N : ℝ) ^ 13) by ring]
  nlinarith [hphi'', hmu'', hcoord'', hstab'', hduh'', hpos]

/-- The Part-C error `3N exp(-εN/32)` decays faster than `3/N²`. -/
theorem eventually_errC_le {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) ≤ 3 / (N : ℝ) ^ 2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) (ε / 32)
    (by positivity)).comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (3 : ℝ) * Real.exp (-(ε / 32) * (N : ℝ)) ≤ 1 := by
    have h := ht.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [h] with N hN
    exact le_of_lt hN
  filter_upwards [hb, Filter.eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hN3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := Real.rpow_natCast (N : ℝ) 3
  rw [hN3] at hN
  have harg : -(ε * (N : ℝ) / 32) = -(ε / 32) * (N : ℝ) := by ring
  rw [harg]
  calc 3 * (N : ℝ) * Real.exp (-(ε / 32) * (N : ℝ))
      = 3 * ((N : ℝ) ^ 3 * Real.exp (-(ε / 32) * (N : ℝ))) / (N : ℝ) ^ 2 := by
        field_simp
    _ ≤ 3 * 1 / (N : ℝ) ^ 2 := by
        have h3 : (0 : ℝ) ≤ 3 := by norm_num
        have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
        gcongr
    _ = 3 / (N : ℝ) ^ 2 := by ring

/-- The number of epochs is eventually at most `2√N/(1-q)`. -/
theorem eventually_hMainK_le_sqrt {q : ℝ} (hq1 : q < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (hMainK q scheduleL N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (1 - q) := by
  filter_upwards [Filter.eventually_ge_atTop 8] with N hN8
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h1mq : 0 < 1 - q := by linarith
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ N)
  have hCeq : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := Nat.cast_choose_two (K := ℝ) N
  have hCle : (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by rw [hCeq]; nlinarith
  have hLge : (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
    unfold scheduleL
    have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
    have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
      (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
    nlinarith
  have hLpos : 0 < (scheduleL N : ℝ) := lt_of_lt_of_le (by positivity) hLge
  have hK := hMainK_le (q := q) (L := scheduleL) (N := N) hq1 (by
    rcases Nat.eq_zero_or_pos (scheduleL N) with h | h
    · rw [h] at hLpos; norm_num at hLpos
    · exact h)
  have htarget : 2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)) ≤
      2 * Real.sqrt (N : ℝ) / (1 - q) := by
    rw [div_le_div_iff₀ (by positivity) h1mq]
    have h2 : 2 * (Nat.choose N 2 : ℝ) * (1 - q) ≤
        (2 * Real.sqrt (N : ℝ)) * ((1 - q) * (scheduleL N : ℝ)) := by
      have hbase : (Nat.choose N 2 : ℝ) ≤ Real.sqrt (N : ℝ) * (scheduleL N : ℝ) := by
        calc (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := hCle
          _ = (N : ℝ) * (N : ℝ) / 2 := by ring
          _ ≤ Real.sqrt (N : ℝ) * (scheduleL N : ℝ) := by
              have h3 : (N : ℝ) * (N : ℝ) / 2 ≤ Real.sqrt (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) / 2) := by
                have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := by
                  rw [← sq]; exact Real.sq_sqrt hN0.le
                nlinarith [hsq, Real.sqrt_nonneg (N : ℝ), hN0]
              exact h3.trans (mul_le_mul_of_nonneg_left hLge (Real.sqrt_nonneg _))
      nlinarith [hbase, h1mq.le]
    nlinarith [h2]
  exact le_trans hK (by simpa using htarget)

/-- The binomial lower tail in the final epoch bound is eventually below `δ/4`. -/
theorem eventually_binom_tail_le {q ε δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
        OffendedVoterModel.Foundations.Probability.binomProb (hMainK q scheduleL N * scheduleL N) (1 - q) k) <
        δ / 4 := by
  have hCge : ∀ N : ℕ, 2 ≤ N → (N : ℝ) ^ 2 / 4 ≤ (Nat.choose N 2 : ℝ) := by
    intro N hN
    rw [Nat.cast_choose_two (K := ℝ) N]
    have hN1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  -- eventual: L ≤ C/(2(1−q))
  have hLC : ∀ᶠ N : ℕ in Filter.atTop,
      (scheduleL N : ℝ) ≤ (Nat.choose N 2 : ℝ) / (2 * (1 - q)) := by
    have hbig : ∀ᶠ N : ℕ in Filter.atTop, 8 * (1 - q) ≤ Real.sqrt (N : ℝ) := by
      have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
        tendsto_natCast_atTop_atTop
      have h8 : ∀ᶠ N : ℕ in Filter.atTop, 8 * (1 - q) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        ht.eventually (Filter.eventually_ge_atTop (8 * (1 - q)))
      filter_upwards [h8] with N hN
      simpa [Real.sqrt_eq_rpow] using hN
    filter_upwards [hbig, Filter.eventually_ge_atTop 8] with N hN hN8
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1mq : 0 < 1 - q := by linarith
    have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := scheduleL_le N
    have hCge' : (N : ℝ) ^ 2 / 4 ≤ (Nat.choose N 2 : ℝ) := hCge N (by omega)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - q))]
    -- L * (2(1−q)) ≤ C
    have h1 : (scheduleL N : ℝ) * (2 * (1 - q)) ≤ (N : ℝ) * Real.sqrt (N : ℝ) * (2 * (1 - q)) :=
      mul_le_mul_of_nonneg_right hLle (by positivity)
    have h2 : (N : ℝ) * Real.sqrt (N : ℝ) * (2 * (1 - q)) ≤ (N : ℝ) ^ 2 / 4 := by
      nlinarith [hN, h1mq.le, Real.sqrt_nonneg (N : ℝ), Real.sq_sqrt hN0.le,
        mul_le_mul_of_nonneg_right hN (by positivity : (0:ℝ) ≤ 2 * (1 - q))]
    nlinarith [h1, h2, hCge']
  have hKlow : ∀ᶠ N : ℕ in Filter.atTop,
      (hMainK q scheduleL N : ℝ) * (scheduleL N : ℝ) ≥
        (Nat.choose N 2 : ℝ) := by
    filter_upwards [hLC, Filter.eventually_ge_atTop 8] with N hLCN hN8
    have h1mq : 0 < 1 - q := by linarith
    have hLpos : 0 < (scheduleL N : ℝ) := by
      refine lt_of_lt_of_le (by positivity) ?_
      unfold scheduleL
      have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
      have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
        have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
          exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
        (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
      nlinarith
    have hKlt := Nat.sub_one_lt_floor
      (a := 2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)))
    have hKlb : 2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)) - 1 ≤
        (hMainK q scheduleL N : ℝ) := by
      unfold hMainK
      exact le_of_lt hKlt
    have hmul : ((hMainK q scheduleL N : ℝ)) * (scheduleL N : ℝ) ≥
        (2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)) - 1) * (scheduleL N : ℝ) :=
      mul_le_mul_of_nonneg_right hKlb hLpos.le
    have hcalc : (2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)) - 1) *
        (scheduleL N : ℝ) = 2 * (Nat.choose N 2 : ℝ) / (1 - q) - (scheduleL N : ℝ) := by
      field_simp
    have h2 : 2 * (Nat.choose N 2 : ℝ) / (1 - q) - (scheduleL N : ℝ) ≥
        2 * (Nat.choose N 2 : ℝ) / (1 - q) -
          (Nat.choose N 2 : ℝ) / (2 * (1 - q)) := by linarith [hLCN]
    have h3 : 2 * (Nat.choose N 2 : ℝ) / (1 - q) -
          (Nat.choose N 2 : ℝ) / (2 * (1 - q)) =
        (3 / 2) * (Nat.choose N 2 : ℝ) / (1 - q) := by
      field_simp
      ring
    have h4 : (Nat.choose N 2 : ℝ) ≤ (3 / 2) * (Nat.choose N 2 : ℝ) / (1 - q) := by
      rw [le_div_iff₀ h1mq]
      have hCpos : 0 < (Nat.choose N 2 : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : 2 ≤ N)
      nlinarith [hCpos, h1mq.le]
    rw [hcalc] at hmul
    linarith [h2, h3, h4, hmul]
  have hKL3 : ∀ᶠ N : ℕ in Filter.atTop,
      (3 / 2 : ℝ) * (Nat.choose N 2 : ℝ) ≤ (1 - q) * ((hMainK q scheduleL N : ℝ) * (scheduleL N : ℝ)) := by
    filter_upwards [hLC, Filter.eventually_ge_atTop 8] with N hLCN hN8
    have h1mq : 0 < 1 - q := by linarith
    have hLpos : 0 < (scheduleL N : ℝ) := by
      refine lt_of_lt_of_le (by positivity) ?_
      unfold scheduleL
      have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
      have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
        have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
          exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      have hf := Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ))
        (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
      nlinarith
    have hKlt := Nat.sub_one_lt_floor
      (a := 2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)))
    have hKlb : 2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)) - 1 <
        (hMainK q scheduleL N : ℝ) := by
      unfold hMainK
      exact hKlt
    have hmul : (2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)) - 1) *
        (scheduleL N : ℝ) ≤ (hMainK q scheduleL N : ℝ) * (scheduleL N : ℝ) :=
      mul_le_mul_of_nonneg_right hKlb.le hLpos.le
    have hcalc : (2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)) - 1) *
        (scheduleL N : ℝ) = 2 * (Nat.choose N 2 : ℝ) / (1 - q) - (scheduleL N : ℝ) := by
      field_simp
    have h1 : (1 - q) * (scheduleL N : ℝ) ≤ (Nat.choose N 2 : ℝ) / 2 := by
      calc (1 - q) * (scheduleL N : ℝ) ≤ (1 - q) * ((Nat.choose N 2 : ℝ) / (2 * (1 - q))) :=
            mul_le_mul_of_nonneg_left hLCN h1mq.le
        _ = (Nat.choose N 2 : ℝ) / 2 := by field_simp
    have hmul2 : (1 - q) * ((2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (scheduleL N : ℝ)) - 1) *
        (scheduleL N : ℝ)) ≤ (1 - q) * ((hMainK q scheduleL N : ℝ) * (scheduleL N : ℝ)) :=
      mul_le_mul_of_nonneg_left hmul h1mq.le
    have h2 : (1 - q) * (2 * (Nat.choose N 2 : ℝ) / (1 - q) - (scheduleL N : ℝ)) =
        2 * (Nat.choose N 2 : ℝ) - (1 - q) * (scheduleL N : ℝ) := by
      field_simp
    rw [hcalc, h2] at hmul2
    linarith [h1, hmul2]
  have hbigC : ∀ᶠ N : ℕ in Filter.atTop, 64 / δ ≤ (Nat.choose N 2 : ℝ) := by
    have hNge : ∀ᶠ M : ℕ in Filter.atTop, 32 / Real.sqrt δ ≤ (M : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually
        (Filter.eventually_ge_atTop (32 / Real.sqrt δ))
    filter_upwards [hNge, Filter.eventually_ge_atTop 2] with M hM hM2
    have hδpos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hNs : 32 ≤ (M : ℝ) * Real.sqrt δ := by
      rw [div_le_iff₀ hδpos] at hM
      linarith
    have hNs2 : 1024 ≤ ((M : ℝ) * Real.sqrt δ) ^ 2 := by
      nlinarith [hNs, Real.sqrt_nonneg δ]
    have hsq : ((M : ℝ) * Real.sqrt δ) ^ 2 = (M : ℝ) ^ 2 * δ := by
      rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [hsq] at hNs2
    have hC' := hCge M hM2
    have hgoal : 64 / δ ≤ (M : ℝ) ^ 2 / 4 := by
      rw [div_le_div_iff₀ hδ (by norm_num : (0:ℝ) < 4)]
      nlinarith [hNs2, hδ.le]
    linarith
  filter_upwards [hLC, hKlow, hKL3, hbigC, Filter.eventually_ge_atTop 8]
    with N hLCN hKLlow hKL3N hbigN hN8
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have h1mq0 : 0 ≤ 1 - q := by linarith
  have h1mq1 : 1 - q ≤ 1 := by linarith
  have hCpos : 0 < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ N)
  set n : ℕ := hMainK q scheduleL N * scheduleL N with hn
  set C : ℝ := (Nat.choose N 2 : ℝ) with hC
  set m : ℝ := (1 - ε) * C with hm
  have hCpos' : 0 < C := by rw [hC]; exact hCpos
  have hnC : C ≤ (n : ℝ) := by
    rw [hn, Nat.cast_mul, hC]; exact hKLlow
  have hn3 : (3 / 2 : ℝ) * C ≤ (1 - q) * (n : ℝ) := by
    rw [hn, Nat.cast_mul, hC]; exact hKL3N
  have hmle : m ≤ (n : ℝ) := by
    rw [hm]
    have : (1 - ε) ≤ 1 := by linarith
    nlinarith [hCpos, hnC]
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith [hCpos, hε1]
  have hfloor : Nat.floor m + 1 ≤ n + 1 := by
    have h1 : (Nat.floor m : ℝ) ≤ m := Nat.floor_le hm0
    have h2 : Nat.floor m ≤ n := by
      have h3 : (Nat.floor m : ℝ) ≤ (n : ℝ) := h1.trans hmle
      exact_mod_cast h3
    omega
  have hsub : Finset.range (Nat.floor m + 1) ⊆
      (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ m) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · omega
    · have hk' : (k : ℝ) ≤ (Nat.floor m : ℝ) := by
        have : k ≤ Nat.floor m := by omega
        exact_mod_cast this
      exact hk'.trans (Nat.floor_le hm0)
  have hcher := OffendedVoterModel.Foundations.Probability.binom_lower_tail_chernoff n (1 - q) h1mq0 h1mq1 m (1 / 2)
    (by norm_num)
  have hsum_le : (∑ k ∈ Finset.range (Nat.floor m + 1),
        OffendedVoterModel.Foundations.Probability.binomProb n (1 - q) k) ≤
      Real.exp (1 / 2 * m - (n : ℝ) * (1 - q) * (1 / 2 - (1 / 2) ^ 2 / 2)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans hcher
    intro k _ _
    exact binomProb_nonneg' n (1 - q) h1mq0 h1mq1 k
  have hexp_le : Real.exp (1 / 2 * m - (n : ℝ) * (1 - q) * (1 / 2 - (1 / 2) ^ 2 / 2)) ≤
      Real.exp (-(C / 16)) := by
    apply Real.exp_le_exp.mpr
    have hm2 : (1 / 2 : ℝ) * m = (1 - ε) * C / 2 := by rw [hm]; ring
    have hcoef : (1 / 2 - (1 / 2) ^ 2 / 2 : ℝ) = 3 / 8 := by norm_num
    rw [hm2, hcoef]
    nlinarith [hn3, hCpos, hε1, hε0.le]
  have hexp_small : Real.exp (-(C / 16)) < δ / 4 := by
    have hCbig : 64 / δ ≤ C := by rw [hC]; exact hbigN
    have hbound : Real.exp (-(C / 16)) < 16 / C := by
      rw [Real.exp_neg]
      have hx : (0 : ℝ) < C / 16 := by positivity
      have h : 1 + C / 16 < Real.exp (C / 16) := by
        simpa [add_comm] using Real.add_one_lt_exp (ne_of_gt hx)
      have h1 : 1 / Real.exp (C / 16) < 1 / (1 + C / 16) :=
        one_div_lt_one_div_of_lt (by positivity) h
      have h2 : 1 / (1 + C / 16) ≤ 16 / C := by
        rw [div_le_div_iff₀ (by positivity) hCpos']
        nlinarith [hCpos']
      exact lt_of_lt_of_le (by simpa [one_div] using h1) h2
    have h64 : 64 ≤ δ * C := by
      have := hCbig
      rw [div_le_iff₀ hδ] at this
      linarith
    have h1 : 16 / C ≤ δ / 4 := by
      rw [div_le_div_iff₀ hCpos' (by norm_num : (0:ℝ) < 4)]
      nlinarith [h64]
    exact lt_of_lt_of_le hbound h1
  have hfin : (∑ k ∈ Finset.range (Nat.floor m + 1),
        OffendedVoterModel.Foundations.Probability.binomProb n (1 - q) k) < δ / 4 :=
    lt_of_le_of_lt (hsum_le.trans hexp_le) hexp_small
  simpa [hn, hm, hC] using hfin

/-- Eventually `1/N < c`. -/
theorem eventually_inv_nat_lt (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, 1 / (N : ℝ) < c := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (isOpen_Iio.mem_nhds hc)
  simpa [one_div] using h

/-- Eventually `1/√N < c`. -/
theorem eventually_inv_sqrt_lt (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, (Real.sqrt (N : ℝ))⁻¹ < c := by
  have hsqrt : Filter.Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsqrt
  exact h.eventually (isOpen_Iio.mem_nhds hc)

/-- The total `K·err` term is eventually below `δ/4`. -/
theorem eventually_K_mul_err_lt {q ε η δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hηsmall : η ≤ 3 / 4) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (hMainK q scheduleL N : ℝ) *
        (scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
          scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
          3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32))) < δ / 4 := by
  have hinv := eventually_inv_sqrt_lt (δ * (1 - q) / 216) (by positivity)
  filter_upwards [eventually_hMainK_le_sqrt hq1,
    eventually_scheduleErrA_le hε0 hε1 hη0 hη1 hηsmall,
    eventually_scheduleErrD_le hε0 hε1 hη0 hη1 hηsmall,
    eventually_scheduleErrDriftAll_le hq0 hq1 hε0 hε1 hη0 hη1,
    eventually_errC_le hε0, hinv, Filter.eventually_ge_atTop 1]
    with N hK hA hD hDr hE hinvN hN1
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have hK0 : 0 ≤ (hMainK q scheduleL N : ℝ) := Nat.cast_nonneg _
  have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
  have hinv13 : (20 : ℝ) / (N : ℝ) ^ 13 ≤ 20 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (N : ℝ) ≤ (N : ℝ) ^ 13 := by
      simpa using pow_le_pow_right₀ hN1' (by norm_num : 1 ≤ 13)
    nlinarith [h]
  have hA2 : scheduleErrA ε η scheduleL N ≤ 2 / (N : ℝ) := by
    refine hA.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      simpa using pow_le_pow_right₀ hN1' (by norm_num : 1 ≤ 2)
    nlinarith [h]
  have hD2 : scheduleErrD ε η scheduleL N ≤ 2 / (N : ℝ) := hD
  have hDr2 : scheduleErrDriftAll q ε η (1 / 4) scheduleL N ≤ 20 / (N : ℝ) :=
    le_trans hDr hinv13
  have hsqinv : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      simpa using pow_le_pow_right₀ hN1' (by norm_num : 1 ≤ 2)
    nlinarith [h]
  have hE2 : 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) ≤ 3 / (N : ℝ) := by
    refine hE.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      simpa using pow_le_pow_right₀ hN1' (by norm_num : 1 ≤ 2)
    nlinarith [h]
  have hA3 : scheduleErrA ε η scheduleL N ≤ 2 * (1 / (N : ℝ)) := by
    rw [show 2 * (1 / (N : ℝ)) = 2 / (N : ℝ) by ring]; exact hA2
  have hD3 : scheduleErrD ε η scheduleL N ≤ 2 * (1 / (N : ℝ)) := by
    rw [show 2 * (1 / (N : ℝ)) = 2 / (N : ℝ) by ring]; exact hD2
  have hDr3 : scheduleErrDriftAll q ε η (1 / 4) scheduleL N ≤ 20 * (1 / (N : ℝ)) := by
    rw [show 20 * (1 / (N : ℝ)) = 20 / (N : ℝ) by ring]; exact hDr2
  have hE3 : 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) ≤ 3 * (1 / (N : ℝ)) := by
    rw [show 3 * (1 / (N : ℝ)) = 3 / (N : ℝ) by ring]; exact hE2
  have hsum : scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
      scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
      3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) ≤ 27 * (1 / (N : ℝ)) := by
    nlinarith [hA3, hD3, hDr3, hE3]
  have h2 : 0 ≤ scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
      scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
      3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
    have h11 : 0 ≤ scheduleErrA ε η scheduleL N := scheduleErrA_nonneg _ _ _ _
    have h12 : 0 ≤ scheduleErrD ε η scheduleL N := scheduleErrD_nonneg _ _ _ _
    have h13 : 0 ≤ scheduleErrDriftAll q ε η (1 / 4) scheduleL N :=
      scheduleErrDriftAll_nonneg _ _ _ _ _ _
    have h14 : 0 ≤ 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by positivity
    linarith
  have hKsum : (hMainK q scheduleL N : ℝ) *
        (scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
          scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
          3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32))) ≤
      54 * (Real.sqrt (N : ℝ))⁻¹ / (1 - q) := by
    calc (hMainK q scheduleL N : ℝ) *
          (scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
            scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
            3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)))
        ≤ (2 * Real.sqrt (N : ℝ) / (1 - q)) * (27 * (1 / (N : ℝ))) :=
          mul_le_mul hK hsum h2 (by positivity)
      _ = 54 * (Real.sqrt (N : ℝ))⁻¹ / (1 - q) := by
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := by
            rw [← sq]; exact Real.sq_sqrt hN0.le
          field_simp
          nlinarith [hsq]
  have hsmall : 54 * (Real.sqrt (N : ℝ))⁻¹ / (1 - q) < δ / 4 := by
    have hcoef : 0 < 54 / (1 - q) := by positivity
    have h4 : 54 * (Real.sqrt (N : ℝ))⁻¹ / (1 - q) =
        (54 / (1 - q)) * (Real.sqrt (N : ℝ))⁻¹ := by ring
    rw [h4]
    have h3 : (Real.sqrt (N : ℝ))⁻¹ < δ * (1 - q) / 216 := hinvN
    have h5 := mul_lt_mul_of_pos_left h3 hcoef
    have h6 : (54 / (1 - q)) * (δ * (1 - q) / 216) = δ / 4 := by
      field_simp
      ring
    linarith [h5, h6.le, h6.ge]
  linarith [hKsum, hsmall]

/-- The total error is eventually below `δ/4`. -/
theorem eventually_err_lt {q ε η δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hηsmall : η ≤ 3 / 4) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
        scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
        3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) < δ / 4 := by
  have hinv := eventually_inv_nat_lt (δ / 120) (by positivity)
  filter_upwards [eventually_scheduleErrA_le hε0 hε1 hη0 hη1 hηsmall,
    eventually_scheduleErrD_le hε0 hε1 hη0 hη1 hηsmall,
    eventually_scheduleErrDriftAll_le hq0 hq1 hε0 hε1 hη0 hη1,
    eventually_errC_le hε0, hinv, Filter.eventually_ge_atTop 1]
    with N hA hD hDr hE hinvN hN1
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hinv2 : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      simpa using pow_le_pow_right₀ hN1' (by norm_num : 1 ≤ 2)
    nlinarith [h]
  have hA3 : scheduleErrA ε η scheduleL N ≤ 2 * (1 / (N : ℝ)) := by
    calc scheduleErrA ε η scheduleL N ≤ 2 / (N : ℝ) ^ 2 := hA
      _ = 2 * (1 / (N : ℝ) ^ 2) := by ring
      _ ≤ 2 * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv2 (by norm_num)
  have hD3 : scheduleErrD ε η scheduleL N ≤ 2 * (1 / (N : ℝ)) := by
    rw [show 2 * (1 / (N : ℝ)) = 2 / (N : ℝ) by ring]; exact hD
  have hDr3 : scheduleErrDriftAll q ε η (1 / 4) scheduleL N ≤ 20 * (1 / (N : ℝ)) := by
    calc scheduleErrDriftAll q ε η (1 / 4) scheduleL N ≤ 20 / (N : ℝ) ^ 13 := hDr
      _ ≤ 20 / (N : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 13 := pow_le_pow_right₀ hN1' (by norm_num : 2 ≤ 13)
          nlinarith [h]
      _ = 20 * (1 / (N : ℝ) ^ 2) := by ring
      _ ≤ 20 * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv2 (by norm_num)
  have hE3 : 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) ≤ 3 * (1 / (N : ℝ)) := by
    calc 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) ≤ 3 / (N : ℝ) ^ 2 := hE
      _ = 3 * (1 / (N : ℝ) ^ 2) := by ring
      _ ≤ 3 * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv2 (by norm_num)
  have hsum : scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
      scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
      3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) ≤ 27 * (1 / (N : ℝ)) := by
    nlinarith [hA3, hD3, hDr3, hE3]
  have h2 : 27 * (1 / (N : ℝ)) < δ / 4 := by
    have h3 : 1 / (N : ℝ) < δ / 120 := hinvN
    nlinarith [h3]
  linarith [hsum, h2]

end OffendedVoterModel.Proof
