module

public import OffendedVoterModel.Proof.EpochScheduleMain
public import OffendedVoterModel.Proof.EpochSchedule

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace OffendedVoterModel.Proof

/-!
# The `hMain` epoch schedule

`γs(k) = γ0 (1+α)^{2k}` while `k ≤ K`, then jumps to `1/εg`. The growth phase keeps the
schedule inside `γmax`, and the jump phase makes `GoodGraph` automatic because every
reachable endpoint has edge density at least `εg`.
-/

/-- The schedule increment `α = L/(εg C(N,2))`. -/
@[expose] noncomputable def hMainAlpha (εg : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))

/-- The number of growing epochs. -/
@[expose] noncomputable def hMainK (q : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℕ :=
  ⌊2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (L N : ℝ))⌋₊

/-- The initial envelope `γ0 = γmax exp(-(4/((1-q)εg)+1))`. -/
@[expose] noncomputable def hMainGamma0 (q εg γmax : ℝ) : ℝ :=
  γmax * Real.exp (-(4 / ((1 - q) * εg) + 1))

/-- The epoch schedule: exponential growth up to `K`, then the automatic-goodness jump. -/
@[expose] noncomputable def hMainGamma (q εg γmax : ℝ) (L : ℕ → ℕ) (N k : ℕ) : ℝ :=
  if k ≤ hMainK q L N then hMainGamma0 q εg γmax * (1 + hMainAlpha εg L N) ^ (2 * k)
  else 1 / εg

/-- `α ≥ 0`. -/
theorem hMainAlpha_nonneg {εg : ℝ} {L : ℕ → ℕ} (hεg : 0 < εg) (N : ℕ) :
    0 ≤ hMainAlpha εg L N := by
  unfold hMainAlpha
  positivity

/-- `1 + α ≥ 1`. -/
theorem one_le_hMainAlpha {εg : ℝ} {L : ℕ → ℕ} (hεg : 0 < εg) (N : ℕ) :
    (1 : ℝ) ≤ 1 + hMainAlpha εg L N := by
  have := hMainAlpha_nonneg (L := L) hεg N
  linarith

/-- The schedule starts at `γ0`. -/
theorem hMainGamma_zero (q εg γmax : ℝ) (L : ℕ → ℕ) (N : ℕ) :
    hMainGamma q εg γmax L N 0 = hMainGamma0 q εg γmax := by
  unfold hMainGamma
  rw [ite_eq_left (Nat.zero_le _)]
  ring

/-- `K = 0` unless `L N > 0`. -/
theorem hMainK_eq_zero_of_L_eq_zero {q : ℝ} {L : ℕ → ℕ} {N : ℕ} (hL : L N = 0) :
    hMainK q L N = 0 := by
  unfold hMainK
  rw [hL, Nat.cast_zero]
  simp

/-- The floor bound on `K`. -/
theorem hMainK_le {q : ℝ} {L : ℕ → ℕ} {N : ℕ} (hq1 : q < 1) (hL : 0 < L N) :
    (hMainK q L N : ℝ) ≤ 2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (L N : ℝ)) := by
  unfold hMainK
  exact Nat.floor_le (by positivity)

/-- The growth-phase envelope: `γs(k) ≤ γmax` for `k ≤ K`. -/
theorem hMainGamma_le_gammaMax {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hq1 : q < 1) (hεg : 0 < εg) (hγmax : 0 ≤ γmax) (hN : 2 ≤ N)
    (hEk : k ≤ hMainK q L N) :
    hMainGamma q εg γmax L N k ≤ γmax := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
  unfold hMainGamma
  rw [ite_eq_left hEk]
  have hα := hMainAlpha_nonneg (L := L) hεg N
  have hexp : (1 + hMainAlpha εg L N) ^ (2 * k) ≤
      Real.exp (((2 * k : ℕ) : ℝ) * hMainAlpha εg L N) := by
    have h1 : (0 : ℝ) ≤ 1 + hMainAlpha εg L N := by linarith
    have h2 : 1 + hMainAlpha εg L N ≤ Real.exp (hMainAlpha εg L N) := by
      simpa [add_comm] using Real.add_one_le_exp (hMainAlpha εg L N)
    have h3 := pow_le_pow_left₀ h1 h2 (2 * k)
    rw [← Real.exp_nat_mul] at h3
    exact h3
  have hkK : (k : ℝ) ≤ (hMainK q L N : ℝ) := by exact_mod_cast hEk
  have hkey : ((2 * k : ℕ) : ℝ) * hMainAlpha εg L N ≤ 4 / ((1 - q) * εg) := by
    have hαdef : hMainAlpha εg L N = (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)) := rfl
    rw [hαdef]
    have hr : 0 ≤ (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)) := by positivity
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hcast]
    by_cases hL : L N = 0
    · rw [hL, Nat.cast_zero]
      simp only [zero_div, mul_zero]
      positivity
    · have hKb : (hMainK q L N : ℝ) ≤
          2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (L N : ℝ)) :=
        hMainK_le hq1 (Nat.pos_of_ne_zero hL)
      have h1 : 2 * (k : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))
          ≤ 2 * (hMainK q L N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hr
      have h2 : 2 * (hMainK q L N : ℝ) * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))
          ≤ 2 * (2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (L N : ℝ))) *
              ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith [hKb]) hr
      have h3 : 2 * (2 * (Nat.choose N 2 : ℝ) / ((1 - q) * (L N : ℝ))) *
              ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) = 4 / ((1 - q) * εg) := by
        field_simp
        ring
      linarith [h1, h2, h3.le]
  have hexpmono : Real.exp (((2 * k : ℕ) : ℝ) * hMainAlpha εg L N) ≤
      Real.exp (4 / ((1 - q) * εg)) := Real.exp_le_exp.mpr hkey
  have hcoef : 0 ≤ hMainGamma0 q εg γmax := by unfold hMainGamma0; positivity
  calc hMainGamma0 q εg γmax * (1 + hMainAlpha εg L N) ^ (2 * k)
      ≤ hMainGamma0 q εg γmax * Real.exp (((2 * k : ℕ) : ℝ) * hMainAlpha εg L N) :=
        mul_le_mul_of_nonneg_left hexp hcoef
    _ ≤ hMainGamma0 q εg γmax * Real.exp (4 / ((1 - q) * εg)) :=
        mul_le_mul_of_nonneg_left hexpmono hcoef
    _ = γmax * Real.exp (-1) := by
        unfold hMainGamma0
        rw [mul_assoc, ← Real.exp_add]
        have harg : -(4 / ((1 - q) * εg) + 1) + 4 / ((1 - q) * εg) = -1 := by ring
        rw [harg]
    _ ≤ γmax := by
        have h1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith [Real.exp_pos (-1 : ℝ)]

/-- The growing step: for `k < K`, the schedule follows the exact recurrence. -/
theorem hMainGamma_step {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hk : k < hMainK q L N) :
    hMainGamma q εg γmax L N (k + 1) =
      hMainGamma q εg γmax L N k * (1 + hMainAlpha εg L N) ^ 2 := by
  unfold hMainGamma
  rw [ite_eq_left (show k + 1 ≤ hMainK q L N by omega),
    ite_eq_left (show k ≤ hMainK q L N by omega)]
  ring

/-- After `K` the schedule is the constant `1/εg`. -/
theorem hMainGamma_of_K_lt {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hk : hMainK q L N < k) :
    hMainGamma q εg γmax L N k = 1 / εg := by
  unfold hMainGamma
  rw [ite_eq_right (show ¬ k ≤ hMainK q L N by omega)]

/-- The schedule is nondecreasing. -/
theorem hMainGamma_mono {q εg γmax : ℝ} {L : ℕ → ℕ} {N : ℕ}
    (hq1 : q < 1) (hεg : 0 < εg) (hγmax : 0 ≤ γmax) (hγmax1 : γmax ≤ 1)
    (hN : 2 ≤ N) (hεg1 : εg ≤ 1) :
    Monotone (hMainGamma q εg γmax L N) := by
  intro a b hab
  by_cases hbK : b ≤ hMainK q L N
  · have haK : a ≤ hMainK q L N := le_trans hab hbK
    unfold hMainGamma
    rw [ite_eq_left haK, ite_eq_left hbK]
    have hα := hMainAlpha_nonneg (L := L) hεg N
    have h1α : (1 : ℝ) ≤ 1 + hMainAlpha εg L N := by linarith
    have hexp : (1 + hMainAlpha εg L N) ^ (2 * a) ≤
        (1 + hMainAlpha εg L N) ^ (2 * b) :=
      pow_le_pow_right₀ h1α (by omega)
    have hγ0 : 0 ≤ hMainGamma0 q εg γmax := by unfold hMainGamma0; positivity
    exact mul_le_mul_of_nonneg_left hexp hγ0
  · by_cases haK : a ≤ hMainK q L N
    · -- a in the growth phase, b after the jump
      unfold hMainGamma
      rw [ite_eq_left haK, ite_eq_right hbK]
      have hb1 : hMainK q L N + 1 ≤ b := by omega
      have haK' : a ≤ hMainK q L N := haK
      have hgrow : hMainGamma0 q εg γmax * (1 + hMainAlpha εg L N) ^ (2 * a) ≤ γmax := by
        have := hMainGamma_le_gammaMax (q := q) (εg := εg) (γmax := γmax)
          (L := L) (N := N) (k := a) hq1 hεg hγmax hN haK'
        simpa [hMainGamma, ite_eq_left haK'] using this
      have hle1 : hMainGamma0 q εg γmax * (1 + hMainAlpha εg L N) ^ (2 * a) ≤ 1 / εg := by
        refine hgrow.trans ?_
        rw [le_div_iff₀ hεg]
        nlinarith [hγmax, hγmax1, hεg1, hεg]
      exact hle1
    · -- both after the jump
      unfold hMainGamma
      rw [ite_eq_right haK, ite_eq_right hbK]

/-- If `γinf ≥ 1/εg`, then from any start with density at least `ε` the `L`-step stopped
chain is in `GoodGraph(γinf)` except on unreachable endpoints. -/
theorem massOf_iterateKernel_bad_eq_zero_of_large {N L : ℕ} {q ε η γmax γtmax γinf εg : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    (hN : 0 < N) (hεg : 0 < εg) (hγ : 1 ≤ γinf * εg)
    (hεp : ∀ s0 s' : State N, EpochReachable L s0 s' →
      ε ≤ edgeDensity N s0 → εg ≤ edgeDensity N s')
    {s0 : State N} (hp0 : ε ≤ edgeDensity N s0) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) L s0)
      (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γinf γinf t)) = 0 := by
  let K : State N → PMF (State N) :=
    stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)
  let p : PMF (Fin (L + 1) → State N) := OffendedVoterModel.Foundations.Probability.pathPMF K L s0
  have hmap : p.map (fun ω => ω (Fin.last L)) =
      OffendedVoterModel.Foundations.Probability.iterateKernel K L s0 :=
    OffendedVoterModel.Foundations.Probability.pathPMF_map_last _ _ _
  have hγpos : 0 < γinf := by
    by_contra h
    have hle : γinf ≤ 0 := le_of_not_gt h
    nlinarith [hγ, hεg, mul_nonpos_of_nonpos_of_nonneg hle hεg.le]
  rw [← hmap, OffendedVoterModel.Proof.massOf_map_eq]
  have hzero := massOf_pathPMF_not_reachable_eq_zero q hq0 hq1
    (stop := bootstrapStop q ε η γmax γtmax N) L s0
  have hsub : (Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
        (fun ω => ω (Fin.last L)) ω ∈
          Finset.univ.filter (fun t : State N => ¬ GoodGraph N γinf γinf t))) ⊆
      (Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
        ¬ EpochReachable L s0 (ω (Fin.last L)))) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    intro hreach
    apply hω
    have hp' : εg ≤ edgeDensity N (ω (Fin.last L)) := hεp s0 (ω (Fin.last L)) hreach hp0
    have hγp : 1 ≤ γinf * edgeDensity N (ω (Fin.last L)) := by
      have h1 : γinf * εg ≤ γinf * edgeDensity N (ω (Fin.last L)) :=
        mul_le_mul_of_nonneg_left hp' hγpos.le
      linarith
    exact goodGraph_of_one_le_mul_density _ hN hγp hγp
  have h1 := OffendedVoterModel.Foundations.Probability.massOf_le_massOf p hsub
  have h2 : OffendedVoterModel.Foundations.Probability.massOf p
      (Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
        ¬ EpochReachable L s0 (ω (Fin.last L)))) = 0 := hzero
  have h3 : 0 ≤ OffendedVoterModel.Foundations.Probability.massOf p
      (Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
        (fun ω => ω (Fin.last L)) ω ∈
          Finset.univ.filter (fun t : State N => ¬ GoodGraph N γinf γinf t))) :=
    OffendedVoterModel.Foundations.Probability.massOf_nonneg _ _
  linarith

/-- If the next schedule value is at most `1/4`, the index is still in the growth phase. -/
theorem hMainGamma_lt_K_of_le_quarter {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hεg0 : 0 < εg) (hεg1 : εg ≤ 1 / 4)
    (hk : hMainGamma q εg γmax L N (k + 1) ≤ 1 / 4) :
    k < hMainK q L N := by
  by_contra h
  have hKle : hMainK q L N ≤ k := by omega
  have hKlt : hMainK q L N < k + 1 := by omega
  rw [hMainGamma_of_K_lt hKlt] at hk
  have hgt : (1 / 4 : ℝ) < 1 / εg := by
    rw [lt_div_iff₀ hεg0]
    nlinarith [hεg1]
  linarith

/-- The schedule length is eventually at least `N√N/2`. -/
theorem eventually_scheduleL_ge :
    ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (scheduleL N : ℝ) := by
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

/-- The initial envelope satisfies `1 ≤ γ0·N` eventually. -/
theorem eventually_hMainGamma0_mul_ge_one {q εg γmax : ℝ} (hγ0 : 0 < hMainGamma0 q εg γmax) :
    ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ hMainGamma0 q εg γmax * (N : ℝ) := by
  have hN : ∀ᶠ N : ℕ in Filter.atTop, 1 / hMainGamma0 q εg γmax ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_ge_atTop (1 / hMainGamma0 q εg γmax))
  filter_upwards [hN] with N hN
  rw [div_le_iff₀ hγ0] at hN
  linarith [hN]

/-- Eventually `η·N < (N−1)/2`. -/
theorem eventually_eta_mul_lt_half {η : ℝ} (hη : η < 1 / 2) :
    ∀ᶠ N : ℕ in Filter.atTop, η * (N : ℝ) < ((N : ℝ) - 1) / 2 := by
  have hpos : 0 < 1 - 2 * η := by linarith
  have hN : ∀ᶠ N : ℕ in Filter.atTop,
      1 / (1 - 2 * η) < (N : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Filter.eventually_gt_atTop (1 / (1 - 2 * η)))
    simpa using h
  filter_upwards [hN] with N hN
  rw [div_lt_iff₀ hpos] at hN
  linarith

/-- The schedule increment is eventually at most `1/2`. -/
theorem eventually_hMainAlpha_le_half {εg : ℝ} (hεg0 : 0 < εg) :
    ∀ᶠ N : ℕ in Filter.atTop, hMainAlpha εg scheduleL N ≤ 1 / 4 := by
  have hsqrt : ∀ᶠ N : ℕ in Filter.atTop, 16 / εg ≤ Real.sqrt (N : ℝ) := by
    have h := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact h.eventually (Filter.eventually_ge_atTop (16 / εg))
  filter_upwards [hsqrt, Filter.eventually_ge_atTop 2] with N hN hN2
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hCeq : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hCge : (N : ℝ) ^ 2 / 4 ≤ (Nat.choose N 2 : ℝ) := by
    rw [hCeq]
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith
  have hLle : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    unfold scheduleL
    exact Nat.floor_le (a := (N : ℝ) * Real.sqrt (N : ℝ)) (by positivity)
  have hCpos : 0 < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ N)
  unfold hMainAlpha
  rw [div_le_iff₀ (by positivity)]
  -- L ≤ N√N and C ≥ N²/4, so L/(εg C) ≤ 4/(εg√N) ≤ 1/2
  have h1 : (scheduleL N : ℝ) ≤ 1 / 4 * (εg * (Nat.choose N 2 : ℝ)) := by
    have h2 : (N : ℝ) * Real.sqrt (N : ℝ) ≤ 1 / 4 * (εg * ((N : ℝ) ^ 2 / 4)) := by
      have h3 : 16 ≤ εg * Real.sqrt (N : ℝ) := by
        rw [div_le_iff₀ hεg0] at hN
        linarith
      have h5 := mul_le_mul_of_nonneg_right h3
        (show 0 ≤ (N : ℝ) * Real.sqrt (N : ℝ) by positivity)
      have hsq2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := by
        rw [← sq]; exact Real.sq_sqrt hN0.le
      nlinarith [h5, hsq2, hN0, Real.sqrt_nonneg (N : ℝ)]
    have h4 : 1 / 4 * (εg * ((N : ℝ) ^ 2 / 4)) ≤ 1 / 4 * (εg * (Nat.choose N 2 : ℝ)) := by
      have : 0 ≤ 1 / 4 * εg := by positivity
      nlinarith [hCge]
    linarith [hLle, h2, h4]
  exact h1

/-- The schedule is nonnegative. -/
theorem hMainGamma_nonneg {q εg γmax : ℝ} {L : ℕ → ℕ} {N k : ℕ}
    (hεg : 0 < εg) (hγmax : 0 ≤ γmax) :
    0 ≤ hMainGamma q εg γmax L N k := by
  unfold hMainGamma
  split_ifs
  · have hγ0 : 0 ≤ hMainGamma0 q εg γmax := by
      unfold hMainGamma0
      positivity
    have hα := hMainAlpha_nonneg (L := L) hεg N
    exact mul_nonneg hγ0 (pow_nonneg (by linarith) _)
  · positivity

/-- The `A`-event error is nonnegative. -/
theorem scheduleErrA_nonneg (ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) :
    0 ≤ scheduleErrA ε η L N := by
  unfold scheduleErrA
  split_ifs <;> positivity

/-- The `D`-event error is nonnegative. -/
theorem scheduleErrD_nonneg (ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) :
    0 ≤ scheduleErrD ε η L N := by
  unfold scheduleErrD
  split_ifs <;> positivity

/-- The drift error is nonnegative. -/
theorem scheduleErrDriftAll_nonneg (q ε η γtmax : ℝ) (L : ℕ → ℕ) (N : ℕ) :
    0 ≤ scheduleErrDriftAll q ε η γtmax L N := by
  unfold scheduleErrDriftAll
  split_ifs
  · unfold schedErrDrift
    unfold errPhi errMuMatrix errMuCoord errMuStab errDuhamel
    positivity
  · norm_num

set_option maxHeartbeats 2000000 in
/-- **One-epoch bootstrap for the `hMain` schedule.** For every large `N` the scheduled
one-epoch property holds with the `hMain` envelope and jump schedule. -/
theorem oneEpochBootstrapProp_hMain
    (hF : External.DiscreteMatrixFreedmanStatement)
    {q ε η εg γmax γtmax : ℝ} {L : ℕ → ℕ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hq1' : q < 1) (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hηsmall : η ≤ 3 / 4) (hη16 : η ≤ 1 / 16)
    (hγmax_eq : γmax = η / 64) (hγtmax_eq : γtmax = η / 64)
    (hεg0 : 0 < εg) (_hεgle : εg ≤ ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024)
    (hεg1 : εg ≤ 1) (hεge : εg ≤ ε)
    (hγmax_nonneg : 0 ≤ γmax) (hγmax1 : γmax ≤ 1)
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ))
    (hL_ge : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (L N : ℝ))
    (hLpos : ∀ N, scheduleGoodDrift ε η L N → 0 < L N)
    (hα2 : ∀ᶠ N : ℕ in Filter.atTop,
      (1 + hMainAlpha εg L N) ^ 2 ≤ 2)
    (hεp : ∀ᶠ N : ℕ in Filter.atTop, ∀ s0 s' : State N,
      EpochReachable (L N) s0 s' → ε ≤ edgeDensity N s0 → εg ≤ edgeDensity N s')
    (hδAe : ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      hMainGamma q εg γmax L N (k + 1) ≤ 1 / 4 →
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (hMainGamma q εg γmax L N k) (hMainGamma q εg γmax L N k) s0 →
      scheduleT ε η N +
          schedDeltaA q ε η (hMainGamma q εg γmax L N (k + 1))
            (hMainGamma q εg γmax L N (k + 1)) (L N) N
            (schedTPhi q L N) (schedTMu q ε η L N) +
          edgeDensity N s0 * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
        hMainGamma q εg γmax L N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))))
    (hδde : ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      hMainGamma q εg γmax L N (k + 1) ≤ 1 / 4 →
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      GoodGraph N (hMainGamma q εg γmax L N k) (hMainGamma q εg γmax L N k) s0 →
      scheduleT ε η N +
          schedDeltaD q ε η (hMainGamma q εg γmax L N (k + 1))
            (hMainGamma q εg γmax L N (k + 1)) (L N) N
            (schedTMuC q ε η L N) (schedTW q (1 / 4) N) ≤
        hMainGamma q εg γmax L N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      GoodGraph N (hMainGamma q εg γmax L N k) (hMainGamma q εg γmax L N k) s0 →
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel
          (stoppedStep q hq.le hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun t : State N =>
          ¬ GoodGraph N (hMainGamma q εg γmax L N (k + 1))
            (hMainGamma q εg γmax L N (k + 1)) t)) ≤
        scheduleErrA ε η L N + scheduleErrD ε η L N +
          scheduleErrDriftAll q ε η (1 / 4) L N := by
  filter_upwards [hL_le, hL_ge, hα2, hεp, hδAe, hδde,
    Filter.eventually_ge_atTop 2] with N hL hLge hα2N hεpN hδAN hδdN hN2
  intro k s0 hgood hnotstop
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN2
  have hε_le : ε ≤ edgeDensity N s0 := by
    have hns : ¬ Sparse N ε s0 := fun hs => hnotstop (bootstrapStop_of_sparse hs)
    have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s0.edges.card : ℝ) := le_of_not_gt hns
    rw [edgeDensity, le_div_iff₀ hCpos]
    linarith
  by_cases hk : k < hMainK q L N
  · -- growth phase
    have hstep := hMainGamma_step (q := q) (εg := εg) (γmax := γmax)
      (L := L) (N := N) (k := k) hk
    have hEk_le : hMainGamma q εg γmax L N (k + 1) ≤ γmax :=
      hMainGamma_le_gammaMax (q := q) (εg := εg) (γmax := γmax)
        (L := L) (N := N) (k := k + 1) hq1' hεg0 hγmax_nonneg hN2 (by omega)
    have hEk64 : hMainGamma q εg γmax L N (k + 1) ≤ η / 64 := by
      rw [← hγmax_eq]; exact hEk_le
    have hEk14 : hMainGamma q εg γmax L N (k + 1) ≤ 1 / 4 := by
      have h64 : η / 64 ≤ 1 / 4 := by nlinarith [hη16]
      linarith
    have hmono := hMainGamma_mono (q := q) (εg := εg) (γmax := γmax)
      (L := L) (N := N) hq1' hεg0 hγmax_nonneg hγmax1 hN2 hεg1
    have hγle : hMainGamma q εg γmax L N k ≤ hMainGamma q εg γmax L N (k + 1) :=
      hmono (Nat.le_succ k)
    have hnotstopInner : ¬ bootstrapStop q ε η
        (hMainGamma q εg γmax L N (k + 1)) (hMainGamma q εg γmax L N (k + 1)) N s0 := by
      intro h
      apply hnotstop
      rcases h with h | h | h | h
      · exact bootstrapStop_of_absorbed h
      · exact bootstrapStop_of_sparse h
      · exact bootstrapStop_of_nearBoundary h
      · exact bootstrapStop_of_not_good (fun _ => h (GoodGraph_mono hgood hγle hγle))
    have hγs_nonneg : ∀ N k : ℕ, 0 ≤ hMainGamma q εg γmax L N k :=
      fun N k => hMainGamma_nonneg hεg0 hγmax_nonneg
    have hA := mass_bA_sched (hF := hF) (hq0 := hq.le) (hq1 := hq1)
      (ε := ε) (η := η) (γs := hMainGamma q εg γmax L)
      (γts := hMainGamma q εg γmax L) hε0 hη0 hη1 hηsmall hγs_nonneg L k N s0 hEk64
    have hD := mass_bD_sched (hF := hF) (hq0 := hq.le) (hq1 := hq1)
      (ε := ε) (η := η) (γs := hMainGamma q εg γmax L)
      (γts := hMainGamma q εg γmax L) hε0 hη0 hη1 hηsmall hγs_nonneg L k N s0 hEk64
    have hEkt : hMainGamma q εg γmax L N (k + 1) ≤ γtmax := by
      rw [hγtmax_eq, ← hγmax_eq]; exact hEk_le
    have hDrift := mass_bDrift_sched_all (hF := hF) (hq0 := hq.le) (hq1 := hq1)
      (ε := ε) (η := η) (γtmax := 1 / 4) (γs := hMainGamma q εg γmax L)
      (γts := hMainGamma q εg γmax L) hq hq1' hε0 hη0 hη1 hηsmall
      (by norm_num) hγs_nonneg hγs_nonneg L
      hLpos k N s0 hEk64 hEk14 hnotstopInner
    have hConc := epochConcSched_at (q := q) (hq0 := hq.le) (hq1 := hq1)
      (ε := ε) (η := η) (γs := hMainGamma q εg γmax L)
      (γts := hMainGamma q εg γmax L) (δA := fun N k =>
        scheduleT ε η N +
          schedDeltaA q ε η (hMainGamma q εg γmax L N (k + 1))
            (hMainGamma q εg γmax L N (k + 1)) (L N) N
            (schedTPhi q L N) (schedTMu q ε η L N))
      (δd := fun N k => scheduleT ε η N +
        schedDeltaD q ε η (hMainGamma q εg γmax L N (k + 1))
          (hMainGamma q εg γmax L N (k + 1)) (L N) N
          (schedTMuC q ε η L N) (schedTW q (1 / 4) N))
      (tA := fun N => scheduleT ε η N)
      (tD := fun N => scheduleT ε η N)
      (ΔA := fun N k => schedDeltaA q ε η (hMainGamma q εg γmax L N (k + 1))
        (hMainGamma q εg γmax L N (k + 1)) (L N) N
        (schedTPhi q L N) (schedTMu q ε η L N))
      (Δd := fun N k => schedDeltaD q ε η (hMainGamma q εg γmax L N (k + 1))
        (hMainGamma q εg γmax L N (k + 1)) (L N) N
        (schedTMuC q ε η L N) (schedTW q (1 / 4) N))
      (N := N) (k := k) (s0 := s0) le_rfl le_rfl hA hD hDrift
    have hinner := epochStepSched_at (q := q) (hq0 := hq.le) (hq1 := hq1)
      (ε := ε) (η := η) (γs := hMainGamma q εg γmax L)
      (γts := hMainGamma q εg γmax L)
      (δA := fun N k => scheduleT ε η N +
        schedDeltaA q ε η (hMainGamma q εg γmax L N (k + 1))
          (hMainGamma q εg γmax L N (k + 1)) (L N) N
          (schedTPhi q L N) (schedTMu q ε η L N))
      (δd := fun N k => scheduleT ε η N +
        schedDeltaD q ε η (hMainGamma q εg γmax L N (k + 1))
          (hMainGamma q εg γmax L N (k + 1)) (L N) N
          (schedTMuC q ε η L N) (schedTW q (1 / 4) N))
      (tA := fun N => scheduleT ε η N)
      (tD := fun N => scheduleT ε η N)
      (ΔA := fun N k => schedDeltaA q ε η (hMainGamma q εg γmax L N (k + 1))
        (hMainGamma q εg γmax L N (k + 1)) (L N) N
        (schedTPhi q L N) (schedTMu q ε η L N))
      (Δd := fun N k => schedDeltaD q ε η (hMainGamma q εg γmax L N (k + 1))
        (hMainGamma q εg γmax L N (k + 1)) (L N) N
        (schedTMuC q ε η L N) (schedTW q (1 / 4) N))
      hεg0 (N := N) (k := k) (s0 := s0) hConc hstep hstep
      (hMainGamma_nonneg hεg0 hγmax_nonneg) (hMainGamma_nonneg hεg0 hγmax_nonneg)
      le_rfl le_rfl
      (hδAN k s0 hEk14 hnotstop hgood) (hδdN k s0 hEk14 hnotstop hgood)
      (le_trans hεge hε_le) hε_le (fun s' hreach _ => hεpN s0 s' hreach hε_le) hgood
    -- transfer the inner-kernel bound to the outer-kernel one
    let Bad : Finset (State N) := Finset.univ.filter
      (fun t : State N => ¬ GoodGraph N
        (hMainGamma q εg γmax L N (k + 1)) (hMainGamma q εg γmax L N (k + 1)) t)
    have hsub : ∀ s : State N,
        bootstrapStop q ε η γmax γtmax N s →
          bootstrapStop q ε η (hMainGamma q εg γmax L N (k + 1))
            (hMainGamma q εg γmax L N (k + 1)) N s := by
      intro s h
      rcases h with h | h | h | h
      · exact bootstrapStop_of_absorbed h
      · exact bootstrapStop_of_sparse h
      · exact bootstrapStop_of_nearBoundary h
      · exact bootstrapStop_of_not_good (fun hg => h (GoodGraph_mono hg hEk_le hEkt))
    have hbad : ∀ s : State N,
        bootstrapStop q ε η (hMainGamma q εg γmax L N (k + 1))
          (hMainGamma q εg γmax L N (k + 1)) N s →
        ¬ bootstrapStop q ε η γmax γtmax N s → s ∈ Bad := by
      intro s h1 h2
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h1 with h | h | h | h
      · exact absurd (bootstrapStop_of_absorbed h) h2
      · exact absurd (bootstrapStop_of_sparse h) h2
      · exact absurd (bootstrapStop_of_nearBoundary h) h2
      · exact h
    exact le_trans
      (OffendedVoterModel.Foundations.Probability.massOf_iterate_stopped_le_of_stop_subset
        (P := stepPMF q hq.le hq1)
        (stop₁ := bootstrapStop q ε η (hMainGamma q εg γmax L N (k + 1))
          (hMainGamma q εg γmax L N (k + 1)) N)
        (stop₂ := bootstrapStop q ε η γmax γtmax N) Bad hsub hbad (L N) s0)
      hinner
  · -- jump phase: the target envelope is `1/εg`, so `GoodGraph` is automatic
    have hkK : hMainK q L N < k + 1 := by omega
    have htarget : hMainGamma q εg γmax L N (k + 1) = 1 / εg :=
      hMainGamma_of_K_lt hkK
    rw [htarget]
    have hγone : (1 : ℝ) ≤ (1 / εg) * εg := by
      rw [one_div, inv_mul_cancel₀ (ne_of_gt hεg0)]
    have hzero := massOf_iterateKernel_bad_eq_zero_of_large
      (q := q) (ε := ε) (η := η) (γmax := γmax) (γtmax := γtmax)
      (γinf := 1 / εg) (εg := εg) (L := L N) (hq0 := hq.le) (hq1 := hq1)
      (by omega) hεg0 hγone (fun s0' s' hreach hs0' => hεpN s0' s' hreach hs0') hε_le
    have herr : 0 ≤ scheduleErrA ε η L N + scheduleErrD ε η L N +
        scheduleErrDriftAll q ε η (1 / 4) L N := by
      have h1 := scheduleErrA_nonneg ε η L N
      have h2 := scheduleErrD_nonneg ε η L N
      have h3 := scheduleErrDriftAll_nonneg q ε η (1 / 4) L N
      linarith
    linarith

end OffendedVoterModel.Proof
