module

public import OffendedVoterModel.Proof.EpochScheduleHMain

open scoped BigOperators

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 8000000

public section

namespace OffendedVoterModel.Proof

/-- All-`N` smallness of the indicator error (for the final package). -/
theorem err_indicator_nonneg (α : ℕ → ℝ) (β : ℕ → ℝ) (N0 : ℕ)
    (hα : ∀ N, N0 ≤ N → 0 ≤ α N) (hβ : ∀ N, 0 ≤ β N) (N : ℕ) :
    0 ≤ (if N < N0 then 1 else α N) + β N := by
  by_cases h : N < N0
  · rw [ite_eq_left h]; linarith [hβ N]
  · rw [ite_eq_right h]; exact add_nonneg (hα N (by omega)) (hβ N)

/-- **Final `hMain` package.** All parameters are constructive from `ε, δ`; the only
external input is the Matrix Freedman `Prop`. -/
theorem hMain_of_freedman (hF : External.DiscreteMatrixFreedmanStatement)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ →
      ∃ (η γmax γtmax C : ℝ) (γs γts : ℕ → ℕ → ℝ) (K L : ℕ → ℕ) (err : ℕ → ℝ),
        γmax + γtmax ≤ 1 / 4 ∧ 0 ≤ C ∧
        (∀ᶠ N : ℕ in Filter.atTop,
          8 ≤ N ∧ 2 ≤ N ∧
          GoodGraph N (γs N 0) (γts N 0) (State.balancedInit N) ∧
          ¬ bootstrapStop q ε η γmax γtmax N (State.balancedInit N) ∧
          GoodGraphSchedule γs γts ∧
          GoodGraphEnvelope γmax γtmax γs γts N (K N) ∧
          OneEpochBootstrapProp q hq0.le hq1.le ε η γmax γtmax γs γts L err ∧
          NearBoundaryExitProp q hq0.le hq1.le ε η γmax γtmax C err ∧
          0 ≤ err N ∧
          (K N : ℝ) * err N +
            (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
              OffendedVoterModel.Foundations.Probability.binomProb (K N * L N) (1 - q) k) +
            (C * Real.sqrt η + err N) < δ) := by
  intro ε hε0 hε1 δ hδ
  obtain ⟨η, hη0, hηe, hη16, hηε, hCη⟩ := exists_eta_schedule q ε δ hq0 hε0 hδ
  have hηsmall : η ≤ 3 / 4 := by linarith
  have hηhalf : η < 1 / 2 := by linarith
  have hηlt1 : η < 1 := by linarith
  have h1η : 0 < 1 - η := by linarith
  let εg : ℝ := ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024
  let γmax : ℝ := η / 64
  have hεg0 : 0 < εg := by dsimp [εg]; positivity
  have hεg14 : εg ≤ 1 / 4 := by
    dsimp [εg]
    have hε52 : ε ^ (5 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hε0.le (le_of_lt hε1) (by norm_num)
    have h1η' : 0 ≤ 1 - η := h1η.le
    have hη1η : η * (1 - η) ≤ 1 / 4 := by nlinarith [sq_nonneg (η - 1 / 2)]
    have h2 := mul_le_mul hε52 hη1η (mul_nonneg hη0.le h1η') (by norm_num : (0:ℝ) ≤ 1)
    nlinarith [h2]
  have hεg1 : εg ≤ 1 := by linarith
  have hεge : εg ≤ ε := by
    dsimp [εg]
    have hε52 : ε ^ (5 / 2 : ℝ) ≤ ε := by
      calc ε ^ (5 / 2 : ℝ) ≤ ε ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hε0 (le_of_lt hε1) (by norm_num)
        _ = ε := Real.rpow_one ε
    have h1η' : 0 ≤ 1 - η := h1η.le
    have hηle1 : η ≤ 1 := hηlt1.le
    have hη1η : η * (1 - η) ≤ 1 / 4 := by nlinarith [sq_nonneg (η - 1 / 2)]
    have h2 := mul_le_mul hε52 hη1η (mul_nonneg hη0.le h1η') hε0.le
    nlinarith [h2, hε0.le]
  have hεgle : εg ≤ ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024 := le_rfl
  have hεglt : εg < ε := by
    have hε32 : ε ^ (3 / 2 : ℝ) < 1 :=
      Real.rpow_lt_one hε0.le hε1 (by norm_num)
    have hε52' : ε ^ (5 / 2 : ℝ) = ε * ε ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_one]
    have hε52lt : ε ^ (5 / 2 : ℝ) < ε := by
      rw [hε52']
      nlinarith [hε32, hε0.le]
    have hprod : η * (1 - η) ≤ 1 := by nlinarith [hη0.le, hηlt1.le, h1η.le]
    have h1 : ε ^ (5 / 2 : ℝ) * η * (1 - η) ≤ ε ^ (5 / 2 : ℝ) * 1 := by
      have h2 : ε ^ (5 / 2 : ℝ) * (η * (1 - η)) ≤ ε ^ (5 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hε0.le _)
      nlinarith [h2]
    have h2 : εg ≤ ε ^ (5 / 2 : ℝ) := by
      dsimp [εg]
      nlinarith [h1, Real.rpow_nonneg hε0.le (5 / 2 : ℝ)]
    linarith [h2, hε52lt]
  have hγmax : 0 ≤ γmax := by dsimp [γmax]; positivity
  have hγmaxpos : 0 < γmax := by dsimp [γmax]; positivity
  have hγmax1 : γmax ≤ 1 := by dsimp [γmax]; linarith
  have hγmax_le : γmax + γmax ≤ 1 / 4 := by dsimp [γmax]; linarith
  have h0pos : 0 < hMainGamma0 q εg γmax := by unfold hMainGamma0; positivity
  -- (1+α)² ≤ 2
  have hα2 : ∀ᶠ N : ℕ in Filter.atTop,
      (1 + hMainAlpha εg scheduleL N) ^ 2 ≤ 2 := by
    filter_upwards [eventually_hMainAlpha_le_half hεg0] with N hN
    have hα0 := hMainAlpha_nonneg (L := scheduleL) hεg0 N
    have hsq : (1 + hMainAlpha εg scheduleL N) ^ 2 =
        1 + 2 * hMainAlpha εg scheduleL N + (hMainAlpha εg scheduleL N) ^ 2 := by ring
    rw [hsq]
    nlinarith [hN, hα0, sq_nonneg (hMainAlpha εg scheduleL N)]
  -- one-epoch bootstrap
  have hprop := oneEpochBootstrapProp_hMain (hF := hF)
    (q := q) (ε := ε) (η := η) (εg := εg) (γmax := γmax) (γtmax := γmax)
    (L := scheduleL)
    hq0 hq1.le hq1 hε0 (le_of_lt hε1) hη0 hηlt1 hηsmall hη16 rfl rfl
    hεg0 hεgle hεg1 hεge hγmax hγmax1
    (Filter.Eventually.of_forall scheduleL_le) eventually_scheduleL_ge
    (fun N hg => scheduleL_pos_of_good hg) hα2
    (hEpsP_hMain hεglt)
    (hdeltaAe_hMain hq0 hq1 hε0 (le_of_lt hε1) hη0 hηlt1 hεg0 hεgle
      hγmax hγmaxpos hγmax1 hεg14)
    (hdeltade_hMain hq0 hq1 hε0 (le_of_lt hε1) hη0 hηlt1 hεg0 hεgle
      hγmax hγmaxpos hγmax1 hεg14)
  obtain ⟨N0b, hboundary⟩ := nearBoundaryExitProp_of_eventually
    hq0 hq1 hε0 hη0 hηe hη16 (by linarith) hγmax_le
  -- eventual package for the numerical conjuncts
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      (8 ≤ N ∧ 1 ≤ hMainGamma0 q εg γmax * (N : ℝ) ∧
        η * (N : ℝ) < ((N : ℝ) - 1) / 2 ∧
        (∀ (k : ℕ) (s0 : State N),
          GoodGraph N (hMainGamma q εg γmax scheduleL N k)
            (hMainGamma q εg γmax scheduleL N k) s0 →
          ¬ bootstrapStop q ε η γmax γmax N s0 →
          OffendedVoterModel.Foundations.Probability.massOf
            (OffendedVoterModel.Foundations.Probability.iterateKernel
              (stoppedStep q hq0.le hq1.le (bootstrapStop q ε η γmax γmax N))
              (scheduleL N) s0)
            (Finset.univ.filter (fun t : State N =>
              ¬ GoodGraph N (hMainGamma q εg γmax scheduleL N (k + 1))
                (hMainGamma q εg γmax scheduleL N (k + 1)) t)) ≤
            scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
              scheduleErrDriftAll q ε η (1 / 4) scheduleL N) ∧
        (hMainK q scheduleL N : ℝ) *
          (scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
            scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
            3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32))) < δ / 4 ∧
        (scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
          scheduleErrDriftAll q ε η (1 / 4) scheduleL N +
          3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32))) < δ / 4 ∧
        (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
          OffendedVoterModel.Foundations.Probability.binomProb (hMainK q scheduleL N * scheduleL N) (1 - q) k) < δ / 4) := by
    filter_upwards [Filter.eventually_ge_atTop 8,
      eventually_hMainGamma0_mul_ge_one h0pos,
      eventually_eta_mul_lt_half hηhalf,
      hprop,
      eventually_K_mul_err_lt hq0 hq1 hε0 (le_of_lt hε1) hη0 hηlt1 hηsmall hδ,
      eventually_err_lt hq0 hq1 hε0 (le_of_lt hε1) hη0 hηlt1 hηsmall hδ,
      eventually_binom_tail_le hq0 hq1 hε0 hε1 hδ]
      with N h8 hinit hηN hpropN hKerr herrsmall hbinom
    exact ⟨h8, hinit, hηN, hpropN, hKerr, herrsmall, hbinom⟩
  obtain ⟨N0a, hN0a⟩ := Filter.eventually_atTop.mp hall
  let N0 : ℕ := max N0a N0b
  let err : ℕ → ℝ := fun N =>
    (if N < N0 then 1 else
      scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
        scheduleErrDriftAll q ε η (1 / 4) scheduleL N) +
      (3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) + if N < N0 then 1 else 0)
  refine ⟨η, γmax, γmax, scheduleC q ε,
    (fun N k => hMainGamma q εg γmax scheduleL N k),
    (fun N k => hMainGamma q εg γmax scheduleL N k),
    (fun N => hMainK q scheduleL N), scheduleL, err, ?_, ?_, ?_⟩
  · dsimp [γmax]; linarith
  · exact (scheduleC_pos hq0 hε0).le
  · filter_upwards [Filter.eventually_ge_atTop N0] with N hN
    have hNa : N0a ≤ N := le_trans (le_max_left _ _) hN
    have hNb : N0b ≤ N := le_trans (le_max_right _ _) hN
    obtain ⟨h8, hinit, hηN, hpropN, hKerr, herrsmall, hbinom⟩ := hN0a N hNa
    have hN2 : 2 ≤ N := by omega
    refine ⟨h8, hN2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact goodGraph_balancedInit hN2 (hMainGamma_nonneg hεg0 hγmax) (by
        rw [hMainGamma_zero]; exact hinit)
    · have hγ0le : hMainGamma0 q εg γmax ≤ γmax := hMainGamma0_le_gammaMax hq1 hεg0 hγmax
      have hγmaxN : 1 ≤ γmax * (N : ℝ) := by
        nlinarith [hinit, hγ0le, hγmax, (by positivity : (0:ℝ) ≤ (N:ℝ))]
      exact not_bootstrapStop_balancedInit hN2 hε1 hηN (le_of_lt hγmaxpos) hγmaxN
    · intro N' k
      exact ⟨hMainGamma_mono_all hq1 hεg0 hγmax hγmax1 hεg1 N' (Nat.le_succ k),
        hMainGamma_mono_all hq1 hεg0 hγmax hγmax1 hεg1 N' (Nat.le_succ k)⟩
    · exact ⟨fun k hk => hMainGamma_le_gammaMax hq1 hεg0 hγmax hN2 hk,
             fun k hk => hMainGamma_le_gammaMax hq1 hεg0 hγmax hN2 hk⟩
    · intro k N' s0 hgood hstop
      by_cases hN' : N' < N0
      · have herr1 : 1 ≤ err N' := by
          dsimp [err]
          rw [ite_eq_left hN']
          have h1 : (0 : ℝ) ≤ 3 * (N' : ℝ) * Real.exp (-(ε * (N' : ℝ) / 32)) := by positivity
          have h2 : (0 : ℝ) ≤ (if N' < N0 then (1 : ℝ) else 0) := by split_ifs; norm_num
          linarith
        exact le_trans (OffendedVoterModel.Foundations.Probability.massOf_le_one _ _) herr1
      · have hN'a : N0a ≤ N' := by
          have h : N0 ≤ N' := by omega
          exact le_trans (le_max_left _ _) h
        obtain ⟨_, _, _, hpropN', _, _, _⟩ := hN0a N' hN'a
        have hb := hpropN' k s0 hgood hstop
        have herr : err N' = (scheduleErrA ε η scheduleL N' + scheduleErrD ε η scheduleL N' +
            scheduleErrDriftAll q ε η (1 / 4) scheduleL N') +
            3 * (N' : ℝ) * Real.exp (-(ε * (N' : ℝ) / 32)) := by
          dsimp [err]
          rw [ite_eq_right hN', ite_eq_right hN']
          ring
        rw [herr]
        have h3 : (0 : ℝ) ≤ 3 * (N' : ℝ) * Real.exp (-(ε * (N' : ℝ) / 32)) := by positivity
        linarith [hb, h3]
    · intro N' s hgood hεs hnear
      have hb := hboundary N' s hgood hεs hnear
      have hge : 3 * (N' : ℝ) * Real.exp (-(ε * (N' : ℝ) / 32)) +
          (if N' < N0b then 1 else 0) ≤ err N' := by
        dsimp [err]
        by_cases h : N' < N0
        · rw [ite_eq_left h]
          have h2 : (if N' < N0 then (1 : ℝ) else 0) = 1 := ite_eq_left h
          rw [h2]
          have h1 : (if N' < N0b then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          linarith
        · have h2 : ¬ N' < N0b := by
            intro hc
            exact h (lt_of_lt_of_le hc (le_max_right _ _))
          rw [ite_eq_right h, ite_eq_right h, ite_eq_right h2]
          linarith [scheduleErrA_nonneg ε η scheduleL N',
            scheduleErrD_nonneg ε η scheduleL N',
            scheduleErrDriftAll_nonneg q ε η (1 / 4) scheduleL N']
      have hsum : scheduleC q ε * Real.sqrt η +
          (3 * (N' : ℝ) * Real.exp (-(ε * (N' : ℝ) / 32)) + if N' < N0b then 1 else 0) ≤
          scheduleC q ε * Real.sqrt η + err N' :=
        add_le_add_right hge _
      simpa [scheduleC, add_comm, add_left_comm, add_assoc] using hb.trans hsum
    · dsimp [err]
      by_cases h : N < N0
      · rw [ite_eq_left h]
        have h1 : (0 : ℝ) ≤ 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by positivity
        linarith
      · rw [ite_eq_right h, ite_eq_right h]
        linarith [scheduleErrA_nonneg ε η scheduleL N,
          scheduleErrD_nonneg ε η scheduleL N,
          scheduleErrDriftAll_nonneg q ε η (1 / 4) scheduleL N,
          (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)))]
    · have herr : err N = (scheduleErrA ε η scheduleL N + scheduleErrD ε η scheduleL N +
          scheduleErrDriftAll q ε η (1 / 4) scheduleL N) +
          3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
        dsimp [err]
        rw [ite_eq_right (by omega : ¬ N < N0), ite_eq_right (by omega : ¬ N < N0)]
        ring
      have hK : (hMainK q scheduleL N : ℝ) * err N < δ / 4 := by rw [herr]; exact hKerr
      have hE : err N < δ / 4 := by rw [herr]; exact herrsmall
      linarith [hK, hE, hCη, hbinom]

/-- No dense disconnection, conditional on the external Matrix Freedman statement. -/
theorem noDenseDisconnection_of_freedman (hF : External.DiscreteMatrixFreedmanStatement)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    NoDenseDisconnection q :=
  noDenseDisconnection_of_epoch_and_boundary hq0 hq1 (hMain_of_freedman hF q hq0 hq1)

/-- Conjectures 4.1 and corrected 4.2, conditional on the external Matrix Freedman
statement. -/
theorem conj_4_1_and_4_2_of_freedman (hF : External.DiscreteMatrixFreedmanStatement)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Conjecture_4_1 q ∧ Conjecture_4_2_corrected q :=
  conj_4_1_and_4_2_of_noDenseDisconnection q hq0 hq1
    (noDenseDisconnection_of_freedman hF q hq0 hq1)

end OffendedVoterModel.Proof
