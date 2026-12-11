module

public import OffendedVoterModel.Proof.EpochScheduleDecay
public import OffendedVoterModel.Proof.EpochInduction

open scoped BigOperators

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000

public section

namespace OffendedVoterModel.Proof

/-- The initial envelope is at most `γmax`. -/
theorem hMainGamma0_le_gammaMax {q εg γmax : ℝ} (hq1 : q < 1) (hεg : 0 < εg)
    (hγmax : 0 ≤ γmax) :
    hMainGamma0 q εg γmax ≤ γmax := by
  unfold hMainGamma0
  have h1mq : 0 < 1 - q := by linarith
  have hpos : 0 < (1 - q) * εg := mul_pos h1mq hεg
  have h4 : 0 ≤ 4 / ((1 - q) * εg) := div_nonneg (by norm_num) hpos.le
  have h1 : Real.exp (-(4 / ((1 - q) * εg) + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [Real.exp_pos (-(4 / ((1 - q) * εg) + 1)), hγmax]

/-- The schedule starts at `γ0` and never goes below it. -/
theorem hMainGamma_ge_gamma0 {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hq1 : q < 1) (hεg : 0 < εg) (hγmax : 0 ≤ γmax) (hγmax1 : γmax ≤ 1)
    (hεg1 : εg ≤ 1) (hN : 2 ≤ N) :
    hMainGamma0 q εg γmax ≤ hMainGamma q εg γmax L N k := by
  have hmono := hMainGamma_mono (q := q) (εg := εg) (γmax := γmax) (L := L) (N := N)
    hq1 hεg hγmax hγmax1 hN hεg1
  have h0 : hMainGamma q εg γmax L N 0 = hMainGamma0 q εg γmax :=
    hMainGamma_zero q εg γmax L N
  exact le_trans (le_of_eq h0.symm) (hmono (Nat.zero_le k))

/-- For `N < 2` the schedule is either `γ0` or `1/εg`, both above `γ0`. -/
theorem hMainGamma_ge_gamma0_small {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hq1 : q < 1) (hεg : 0 < εg) (hγmax : 0 ≤ γmax)
    (hγmax1 : γmax ≤ 1) (hεg1 : εg ≤ 1) (hN : N < 2) :
    hMainGamma0 q εg γmax ≤ hMainGamma q εg γmax L N k := by
  have hC0 : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hα0 : hMainAlpha εg L N = 0 := by
    unfold hMainAlpha
    rw [hC0, Nat.cast_zero, mul_zero, div_zero]
  have hK0 : hMainK q L N = 0 := by
    unfold hMainK
    rw [hC0, Nat.cast_zero, mul_zero, zero_div]
    simp
  have hγ0le : hMainGamma0 q εg γmax ≤ 1 / εg := by
    unfold hMainGamma0
    have hγmax_le : γmax ≤ 1 / εg := by
      rw [le_div_iff₀ hεg]
      nlinarith [hγmax, hγmax1, hεg1]
    have h1mq : 0 < 1 - q := by linarith
    have hpos : 0 < (1 - q) * εg := mul_pos h1mq hεg
    have h4 : 0 ≤ 4 / ((1 - q) * εg) := div_nonneg (by norm_num) hpos.le
    have he : Real.exp (-(4 / ((1 - q) * εg) + 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-(4 / ((1 - q) * εg) + 1)), hγmax_le]
  unfold hMainGamma
  rw [hK0]
  by_cases hk : k ≤ 0
  · rw [ite_eq_left hk]
    rw [hα0]
    simp
  · rw [ite_eq_right hk]
    exact hγ0le

/-- The `A` drift budget holds pointwise for the `hMain` schedule. -/
theorem hdeltaAe_hMain {q ε η : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hεg0 : 0 < εg) (hεgle : εg ≤ ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024)
    (hγmax : 0 ≤ γmax) (hγmaxpos : 0 < γmax) (hγmax1 : γmax ≤ 1) (hεg14 : εg ≤ 1 / 4) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      hMainGamma q εg γmax scheduleL N (k + 1) ≤ 1 / 4 →
      ¬ bootstrapStop q ε η γmax γmax N s0 →
      GoodGraph N (hMainGamma q εg γmax scheduleL N k)
        (hMainGamma q εg γmax scheduleL N k) s0 →
      scheduleT ε η N +
          schedDeltaA q ε η (hMainGamma q εg γmax scheduleL N (k + 1))
            (hMainGamma q εg γmax scheduleL N (k + 1)) (scheduleL N) N
            (schedTPhi q scheduleL N) (schedTMu q ε η scheduleL N) +
          edgeDensity N s0 * ((scheduleL N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
        hMainGamma q εg γmax scheduleL N k * edgeDensity N s0 * (N : ℝ) *
          ((scheduleL N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
  have h0pos : 0 < hMainGamma0 q εg γmax := by unfold hMainGamma0; positivity
  have h0le : ∀ N k : ℕ,
      hMainGamma0 q εg γmax ≤ hMainGamma q εg γmax scheduleL N k := by
    intro N k
    by_cases hN : 2 ≤ N
    · exact hMainGamma_ge_gamma0 hq1 hεg0 hγmax hγmax1 (le_trans hεg14 (by norm_num)) hN
    · exact hMainGamma_ge_gamma0_small hq1 hεg0 hγmax hγmax1 (le_trans hεg14 (by norm_num)) (by omega)
  have hα2 : ∀ᶠ N : ℕ in Filter.atTop,
      (1 + hMainAlpha εg scheduleL N) ^ 2 ≤ 2 := by
    filter_upwards [eventually_hMainAlpha_le_half hεg0] with N hN
    have hα0 := hMainAlpha_nonneg (L := scheduleL) hεg0 N
    have hsq : (1 + hMainAlpha εg scheduleL N) ^ 2 =
        1 + 2 * hMainAlpha εg scheduleL N + (hMainAlpha εg scheduleL N) ^ 2 := by ring
    rw [hsq]
    nlinarith [hN, hα0, sq_nonneg (hMainAlpha εg scheduleL N)]
  have h := eventually_deltaA_le_budget (q := q) (ε := ε) (η := η) (εg := εg)
    (γ0 := hMainGamma0 q εg γmax)
    (γs := hMainGamma q εg γmax scheduleL)
    (γts := hMainGamma q εg γmax scheduleL)
    (L := scheduleL) (γmaxE := γmax) (γtmaxE := γmax)
    hq0 hq1 hε0 hε1 hη0 hη1 hεg0 hεgle h0pos h0le
    (fun N k => hMainGamma_nonneg hεg0 hγmax) (fun N k => rfl)
    (Filter.Eventually.of_forall scheduleL_le) eventually_scheduleL_ge
  filter_upwards [h, hα2] with N hN hα2N
  intro k s0 hE14 hstop hgood
  have hk := hMainGamma_lt_K_of_le_quarter hεg0 hεg14 hE14
  exact hN k s0 hE14 hα2N (hMainGamma_step hk) hstop hgood

/-- The `d` drift budget holds pointwise for the `hMain` schedule. -/
theorem hdeltade_hMain {q ε η : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hεg0 : 0 < εg) (hεgle : εg ≤ ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024)
    (hγmax : 0 ≤ γmax) (hγmaxpos : 0 < γmax) (hγmax1 : γmax ≤ 1) (hεg14 : εg ≤ 1 / 4) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      hMainGamma q εg γmax scheduleL N (k + 1) ≤ 1 / 4 →
      ¬ bootstrapStop q ε η γmax γmax N s0 →
      GoodGraph N (hMainGamma q εg γmax scheduleL N k)
        (hMainGamma q εg γmax scheduleL N k) s0 →
      scheduleT ε η N +
          schedDeltaD q ε η (hMainGamma q εg γmax scheduleL N (k + 1))
            (hMainGamma q εg γmax scheduleL N (k + 1)) (scheduleL N) N
            (schedTMuC q ε η scheduleL N) (schedTW q (1 / 4) N) ≤
        hMainGamma q εg γmax scheduleL N k * edgeDensity N s0 * (N : ℝ) *
          ((scheduleL N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
  have h0pos : 0 < hMainGamma0 q εg γmax := by unfold hMainGamma0; positivity
  have h0le : ∀ N k : ℕ,
      hMainGamma0 q εg γmax ≤ hMainGamma q εg γmax scheduleL N k := by
    intro N k
    by_cases hN : 2 ≤ N
    · exact hMainGamma_ge_gamma0 hq1 hεg0 hγmax hγmax1 (le_trans hεg14 (by norm_num)) hN
    · exact hMainGamma_ge_gamma0_small hq1 hεg0 hγmax hγmax1 (le_trans hεg14 (by norm_num)) (by omega)
  have hα2 : ∀ᶠ N : ℕ in Filter.atTop,
      (1 + hMainAlpha εg scheduleL N) ^ 2 ≤ 2 := by
    filter_upwards [eventually_hMainAlpha_le_half hεg0] with N hN
    have hα0 := hMainAlpha_nonneg (L := scheduleL) hεg0 N
    have hsq : (1 + hMainAlpha εg scheduleL N) ^ 2 =
        1 + 2 * hMainAlpha εg scheduleL N + (hMainAlpha εg scheduleL N) ^ 2 := by ring
    rw [hsq]
    nlinarith [hN, hα0, sq_nonneg (hMainAlpha εg scheduleL N)]
  have h := eventually_deltaD_le_budget (q := q) (ε := ε) (η := η) (εg := εg)
    (γ0 := hMainGamma0 q εg γmax)
    (γs := hMainGamma q εg γmax scheduleL)
    (γts := hMainGamma q εg γmax scheduleL)
    (L := scheduleL) (γmaxE := γmax) (γtmaxE := γmax)
    hq0 hq1 hε0 hε1 hη0 hη1 hεg0 hεgle h0pos h0le
    (fun N k => hMainGamma_nonneg hεg0 hγmax) (fun N k => rfl)
    (Filter.Eventually.of_forall scheduleL_le) eventually_scheduleL_ge
  filter_upwards [h, hα2] with N hN hα2N
  intro k s0 hE14 hstop hgood
  have hk := hMainGamma_lt_K_of_le_quarter hεg0 hεg14 hE14
  exact hN k s0 hE14 hα2N (hMainGamma_step hk) hstop hgood

/-- Eventually `L N ≤ (ε−εg)·C(N,2)`. -/
theorem eventually_scheduleL_le_mul_choose {ε εg : ℝ} (hεg : εg < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (scheduleL N : ℝ) ≤ (ε - εg) * (Nat.choose N 2 : ℝ) := by
  have hpos : 0 < ε - εg := by linarith
  have hNge : ∀ᶠ N : ℕ in Filter.atTop, 4 / (ε - εg) ≤ Real.sqrt (N : ℝ) := by
    have h := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact h.eventually (Filter.eventually_ge_atTop (4 / (ε - εg)))
  filter_upwards [hNge, Filter.eventually_ge_atTop 8] with N hN hN8
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hCeq : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hCge : (N : ℝ) ^ 2 / 4 ≤ (Nat.choose N 2 : ℝ) := by
    rw [hCeq]; nlinarith
  have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    unfold scheduleL
    exact Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ)) (by positivity)
  have h3 : 4 ≤ (ε - εg) * Real.sqrt (N : ℝ) := by
    rw [div_le_iff₀ hpos] at hN
    linarith
  have h5 := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
  have hsq2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := by
    rw [← sq]; exact Real.sq_sqrt hN0.le
  have h1 : (N : ℝ) * Real.sqrt (N : ℝ) ≤ (ε - εg) * ((N : ℝ) ^ 2 / 4) := by
    nlinarith [h5, hsq2, hN0, Real.sqrt_nonneg (N : ℝ)]
  have h2 : (ε - εg) * ((N : ℝ) ^ 2 / 4) ≤ (ε - εg) * (Nat.choose N 2 : ℝ) := by
    have : 0 ≤ ε - εg := hpos.le
    nlinarith [hCge]
  linarith [hLle, h1, h2]

/-- The endpoint density floor. -/
theorem hEpsP_hMain {ε εg : ℝ} (hεg : εg < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ s0 s' : State N,
      EpochReachable (scheduleL N) s0 s' → ε ≤ edgeDensity N s0 →
        εg ≤ edgeDensity N s' := by
  filter_upwards [eventually_scheduleL_le_mul_choose hεg, Filter.eventually_ge_atTop 2]
    with N hL hN2
  intro s0 s' hreach hp0
  have hCpos : 0 < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ N)
  have hreach' : (s'.edges.card : ℝ) + (scheduleL N : ℝ) ≥ (s0.edges.card : ℝ) := by
    exact_mod_cast hreach
  have h0 : (s0.edges.card : ℝ) ≥ ε * (Nat.choose N 2 : ℝ) := by
    have h := hp0
    rw [edgeDensity, le_div_iff₀ hCpos] at h
    exact h
  rw [edgeDensity, le_div_iff₀ hCpos]
  nlinarith [hreach', hL, h0, hCpos]

/-- The drift good-`N` predicate gives a positive epoch length. -/
theorem scheduleL_pos_of_good {ε η : ℝ} {N : ℕ}
    (hg : scheduleGoodDrift ε η scheduleL N) : 0 < scheduleL N := by
  have hN8 : 8 ≤ N := hg.1
  have hx : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  unfold scheduleL
  have hlt := Nat.sub_one_lt_floor (a := (N : ℝ) * Real.sqrt (N : ℝ))
  have h1 : (0 : ℝ) < ((⌊(N : ℝ) * Real.sqrt (N : ℝ)⌋₊ : ℕ) : ℝ) := by
    linarith
  exact_mod_cast h1

/-- The schedule is monotone for every `N`. -/
theorem hMainGamma_mono_all {q εg γmax : ℝ} (hq1 : q < 1) (hεg0 : 0 < εg)
    (hγmax : 0 ≤ γmax) (hγmax1 : γmax ≤ 1) (hεg1 : εg ≤ 1) :
    ∀ N, Monotone (hMainGamma q εg γmax scheduleL N) := by
  intro N
  by_cases hN : 2 ≤ N
  · exact hMainGamma_mono (L := scheduleL) hq1 hεg0 hγmax hγmax1 hN hεg1
  · have hC0 : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hα0 : hMainAlpha εg scheduleL N = 0 := by
      unfold hMainAlpha; rw [hC0, Nat.cast_zero, mul_zero, div_zero]
    have hK0 : hMainK q scheduleL N = 0 := by
      unfold hMainK; rw [hC0, Nat.cast_zero, mul_zero, zero_div]; simp
    have hγ0le : hMainGamma0 q εg γmax ≤ 1 / εg := by
      unfold hMainGamma0
      have hγmax_le : γmax ≤ 1 / εg := by
        rw [le_div_iff₀ hεg0]; nlinarith [hγmax, hγmax1, hεg1]
      have h1mq : 0 < 1 - q := by linarith
      have hpos : 0 < (1 - q) * εg := mul_pos h1mq hεg0
      have h4 : 0 ≤ 4 / ((1 - q) * εg) := div_nonneg (by norm_num) hpos.le
      have he : Real.exp (-(4 / ((1 - q) * εg) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_pos (-(4 / ((1 - q) * εg) + 1)), hγmax_le]
    intro a b hab
    by_cases ha : a ≤ 0
    · have ha0 : a = 0 := by omega
      subst ha0
      by_cases hb : b ≤ 0
      · have hb0 : b = 0 := by omega
        subst hb0; rfl
      · have hbpos : 0 < b := by omega
        rw [hMainGamma_zero,
          hMainGamma_of_K_lt (k := b) (by omega : hMainK q scheduleL N < b)]
        exact hγ0le
    · have hapos : 0 < a := by omega
      rw [hMainGamma_of_K_lt (k := a) (by omega : hMainK q scheduleL N < a),
        hMainGamma_of_K_lt (k := b) (by omega : hMainK q scheduleL N < b)]

end OffendedVoterModel.Proof
