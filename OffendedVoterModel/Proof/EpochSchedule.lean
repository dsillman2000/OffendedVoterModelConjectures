module

public import OffendedVoterModel.Proof.NearBoundaryExit
public import OffendedVoterModel.Proof.EpochVariation
public import OffendedVoterModel.Proof.EpochFreedman

open scoped BigOperators Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# Numerical schedule for the near-boundary exit and the epoch bootstrap

This module isolates the pure arithmetic of the `hMain` schedule: the choice of `η` that
makes the Part C bound smaller than `δ/4`, and the choice of the epoch length `L` that keeps
the endpoint density above the floor `ε/2`.
-/

/-- The Part C error constant `C = 2 + 1536/(qε)`. -/
@[expose] noncomputable def scheduleC (q ε : ℝ) : ℝ := 2 + 1536 / (q * ε)

theorem scheduleC_pos {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) : 0 < scheduleC q ε := by
  unfold scheduleC
  positivity

/-- **The `η` choice.** For every `δ > 0` there is `η > 0` with `η ≤ e⁻²`, `η ≤ 1/16`,
`√η ≤ ε/64`, and `C√η ≤ δ/4`, where `C = 2 + 1536/(qε)`. -/
theorem exists_eta_schedule (q ε δ : ℝ) (hq : 0 < q) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ Real.exp (-2) ∧ η ≤ 1 / 16 ∧
      Real.sqrt η ≤ ε / 64 ∧ scheduleC q ε * Real.sqrt η ≤ δ / 4 := by
  set C : ℝ := scheduleC q ε with hC
  have hCpos : 0 < C := scheduleC_pos hq hε
  set a : ℝ := min (min (Real.exp (-2)) (1 / 16)) (min ((ε / 64) ^ 2) ((δ / (4 * C)) ^ 2))
    with ha
  have ha0 : 0 < a := by
    rw [ha]
    apply lt_min
    · exact lt_min (Real.exp_pos _) (by norm_num)
    · exact lt_min (by positivity) (by positivity)
  have hae : a ≤ Real.exp (-2) := (min_le_left _ _).trans (min_le_left _ _)
  have ha16 : a ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have haε : a ≤ (ε / 64) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have haδ : a ≤ (δ / (4 * C)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε64 : (0 : ℝ) ≤ ε / 64 := by positivity
  have hδ4 : (0 : ℝ) ≤ δ / (4 * C) := by positivity
  refine ⟨a, ha0, hae, ha16, ?_, ?_⟩
  · calc Real.sqrt a ≤ Real.sqrt ((ε / 64) ^ 2) := Real.sqrt_le_sqrt haε
      _ = ε / 64 := Real.sqrt_sq hε64
  · calc C * Real.sqrt a ≤ C * Real.sqrt ((δ / (4 * C)) ^ 2) := by
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt haδ) (le_of_lt hCpos)
      _ = C * (δ / (4 * C)) := by rw [Real.sqrt_sq hδ4]
      _ = δ / 4 := by field_simp

/-- The epoch length `L N = ⌊N√N⌋`. -/
@[expose] noncomputable def scheduleL (N : ℕ) : ℕ := ⌊(N : ℝ) * Real.sqrt (N : ℝ)⌋₊

/-- **The endpoint density floor.** For every `ε > 0`, eventually
`L N / C(N,2) ≤ ε/2`, with `L N = ⌊N√N⌋`. -/
theorem eventually_scheduleL_div_choose_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (scheduleL N : ℝ) / (Nat.choose N 2 : ℝ) ≤ ε / 2 := by
  have hbig : ∀ᶠ N : ℕ in Filter.atTop, (64 : ℝ) / ε ^ 2 ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (64 / ε ^ 2))
  filter_upwards [hbig, Filter.eventually_ge_atTop 4] with N hN hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  have hMpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hchoose : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two ℝ N
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hMge : (N : ℝ) ^ 2 / 4 ≤ (Nat.choose N 2 : ℝ) := by
    rw [hchoose]; nlinarith
  have hfloor : (scheduleL N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [scheduleL]
    exact Nat.floor_le (by positivity)
  have hsqrt_ge : 8 / ε ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 / ε)]
    apply Real.sqrt_le_sqrt
    rw [div_pow]
    have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
    rw [div_le_iff₀ hε2]
    have h64 : (64 : ℝ) ≤ (N : ℝ) * ε ^ 2 := by
      rw [div_le_iff₀ hε2] at hN
      linarith
    linarith
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrtpos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  calc (scheduleL N : ℝ) / (Nat.choose N 2 : ℝ)
      ≤ ((N : ℝ) * Real.sqrt (N : ℝ)) / (Nat.choose N 2 : ℝ) :=
        div_le_div_of_nonneg_right hfloor hMpos.le
    _ ≤ ((N : ℝ) * Real.sqrt (N : ℝ)) / ((N : ℝ) ^ 2 / 4) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hMge
    _ = 4 / Real.sqrt (N : ℝ) := by
        field_simp
        rw [hsq]
    _ ≤ ε / 2 := by
        rw [div_le_iff₀ hsqrtpos]
        have h1 : (8 : ℝ) ≤ ε * Real.sqrt (N : ℝ) := by
          have h2 := hsqrt_ge
          rw [div_le_iff₀ hε] at h2
          linarith
        nlinarith [h1]

/-- **Freedman application A with the sharp predictable variation.** The tail uses the
sharp variance `V` instead of the crude `L R²`, which is what makes the A threshold
`N^{1/4}√log N` fit inside the Gronwall budget `γ p₀ N α = O(√N)`. -/
theorem mass_eventA_le_var {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (L : ℕ) (s0 : State N) {RA V t : ℝ}
    (hRA : 0 ≤ RA)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incA q s t'‖ ≤ RA)
    (hV : 0 ≤ V) (ht : 0 < t)
    (hvar : ∀ ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
        (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
            (ω (Fin.castSucc n)) t' *
          stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
            (ω (Fin.castSucc n)) t')‖ ≤ V) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) / (2 * (V + RA * t / 3))) := by
  exact mass_freedman_stopped_tail_le_var hF (witnessA RA hRA hjump) L s0 hV ht hvar

end OffendedVoterModel.Proof
