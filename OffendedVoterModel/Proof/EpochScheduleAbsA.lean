module

public import OffendedVoterModel.Proof.EpochScheduleDeltaD

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace OffendedVoterModel.Proof

/-!
# The `ΔA` split and its threshold estimates

The `ΔA` drift tolerance splits into a `γ`-proportional part and an absolute part
when `γt = γ`. The absolute threshold `tφ + tμ` and the remaining absolute terms are
all `O(N^{3/8})`.
-/

/-- The `γ`-proportional part of `schedDeltaA` at `γt = γ`. -/
@[expose] noncomputable def schedPropA (q ε η γ : ℝ) (L N : ℕ) : ℝ :=
  32 * (1 - q) * γ * (L : ℝ) / ((N : ℝ) * η * (1 - η))
    + 16 * (1 - q) * γ * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ))

/-- The absolute part of `schedDeltaA` at `γt`. -/
@[expose] noncomputable def schedAbsA (q ε η γt : ℝ) (L N : ℕ) (tφ tμ : ℝ) : ℝ :=
  12 * (1 - q) / q + tφ + 2 * tμ
    + 16 * (1 - q) * (L : ℝ) / ((N : ℝ) ^ 2 * η * (1 - η))
    + 16 * (1 - q) * (1 + γt) * (L : ℝ) / ((N : ℝ) ^ 2 * η * (1 - η))
    + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
    + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
    + 16 * (1 - q) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)

/-- `schedDeltaA` at `γt = γ` splits into its proportional and absolute parts. -/
theorem schedDeltaA_eq_prop_add_abs (q ε η γ : ℝ) (L N : ℕ) (tφ tμ : ℝ)
    (hq : q ≠ 0) (hη : η ≠ 0) (hη1 : 1 - η ≠ 0) (hε : ε ≠ 0) (hN : (N : ℝ) ≠ 0) :
    schedDeltaA q ε η γ γ L N tφ tμ =
      schedPropA q ε η γ L N + schedAbsA q ε η γ L N tφ tμ := by
  unfold schedDeltaA schedPropA schedAbsA
  field_simp [hq, hη, hη1, hε, hN]
  ring

/-- The `φφᵀ` Freedman threshold is `O(N^{3/8})`. -/
theorem schedTPhi_le_three_eighths {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {L : ℕ → ℕ}
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      schedTPhi q L N ≤ 512 * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [hL_le, eventually_log_le_quarter, Filter.eventually_ge_atTop 1]
    with N hL hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hbase : 0 ≤ 64 * (1 - q) / q := by positivity
  have hLlog : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hLL : (L N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hN0]; norm_num
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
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
    -- \(L \log N / N \le N^{3/4}\) via \(N^{7/4}/N^3 \cdot N^2\).
    rw [hpow] at hprod
    have hprod' : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤
        (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hprod (by positivity)
    rw [hdiv] at hprod'
    have hNN : (N : ℝ) ^ (-5 / 4 : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by
        exact (Real.rpow_natCast (N : ℝ) 2).symm]
      rw [← Real.rpow_add hN0]; norm_num
    calc (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ)
        = ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3) * (N : ℝ) ^ 2 := by
          field_simp
      _ ≤ (N : ℝ) ^ (-5 / 4 : ℝ) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod' (by positivity)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := hNN
  have hinner : phiVarBudget N (L N) q * Real.log (N : ℝ) ≤
      (64 * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hcoe : 0 ≤ 4096 * (1 - q) ^ 2 / q ^ 2 := by positivity
    calc phiVarBudget N (L N) q * Real.log (N : ℝ)
        = (4096 * (1 - q) ^ 2 / q ^ 2) *
            ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
          unfold phiVarBudget
          field_simp
          ring
      _ ≤ (4096 * (1 - q) ^ 2 / q ^ 2) * (N : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hLlog hcoe
      _ = (64 * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hsqrt := Real.sqrt_le_sqrt hinner
  calc schedTPhi q L N
      = 8 * Real.sqrt (phiVarBudget N (L N) q * Real.log (N : ℝ)) := rfl
    _ ≤ 8 * Real.sqrt ((64 * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
        gcongr
    _ = 512 * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg (64 * (1 - q) / q)), Real.sqrt_sq hbase]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
        norm_num
        ring

/-- The matrix-`μφ` Freedman threshold is `O(N^{3/8})`. -/
theorem schedTMu_le_three_eighths {q ε η : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) {L : ℕ → ℕ}
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      schedTMu q ε η L N ≤
        16 * muPhiJumpConst q ε η * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [hL_le, eventually_log_le_quarter, Filter.eventually_ge_atTop 1]
    with N hL hlog hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hJ : 0 < muPhiJumpConst q ε η := by unfold muPhiJumpConst; positivity
  have hbase : 0 ≤ 2 * muPhiJumpConst q ε η * (1 - q) / q := by positivity
  have hLlog : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hLL : (L N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (N : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hN0]; norm_num
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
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
    rw [hpow] at hprod
    have hprod' : (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3 ≤
        (N : ℝ) ^ (7 / 4 : ℝ) / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hprod (by positivity)
    rw [hdiv] at hprod'
    have hNN : (N : ℝ) ^ (-5 / 4 : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by
        exact (Real.rpow_natCast (N : ℝ) 2).symm]
      rw [← Real.rpow_add hN0]; norm_num
    calc (L N : ℝ) * Real.log (N : ℝ) / (N : ℝ)
        = ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ 3) * (N : ℝ) ^ 2 := by
          field_simp
      _ ≤ (N : ℝ) ^ (-5 / 4 : ℝ) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod' (by positivity)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := hNN
  have hinner : muPhiVarBudget N (L N) q ε η * Real.log (N : ℝ) ≤
      (2 * muPhiJumpConst q ε η * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hcoe : 0 ≤ 4 * muPhiJumpConst q ε η ^ 2 * (1 - q) ^ 2 / q ^ 2 := by positivity
    calc muPhiVarBudget N (L N) q ε η * Real.log (N : ℝ)
        = (4 * muPhiJumpConst q ε η ^ 2 * (1 - q) ^ 2 / q ^ 2) *
            ((L N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) := by
          unfold muPhiVarBudget
          field_simp
          rw [Real.sq_sqrt hN0.le]
          ring
      _ ≤ (4 * muPhiJumpConst q ε η ^ 2 * (1 - q) ^ 2 / q ^ 2) *
            (N : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hLlog hcoe
      _ = (2 * muPhiJumpConst q ε η * (1 - q) / q) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
          ring
  have hsqrt := Real.sqrt_le_sqrt hinner
  calc schedTMu q ε η L N
      = 8 * Real.sqrt (muPhiVarBudget N (L N) q ε η * Real.log (N : ℝ)) := rfl
    _ ≤ 8 * Real.sqrt ((2 * muPhiJumpConst q ε η * (1 - q) / q) ^ 2 *
          (N : ℝ) ^ (3 / 4 : ℝ)) := by
        gcongr
    _ = 16 * muPhiJumpConst q ε η * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg (2 * muPhiJumpConst q ε η * (1 - q) / q)),
          Real.sqrt_sq hbase]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
        norm_num
        ring

/-- The `L/N²` term of `schedAbsA` is bounded by its constant. -/
theorem schedAbsA_termL2_le {q η : ℝ} {N : ℕ} {L : ℝ} (_hq0 : 0 < q) (hq1 : q < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hN : 0 < N) (_hL0 : 0 ≤ L) (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * L / ((N : ℝ) ^ 2 * η * (1 - η)) ≤ 16 * (1 - q) / (η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) ^ 2 * η * (1 - η) := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have h1 : 16 * (1 - q) * L * (η * (1 - η)) ≤
      16 * (1 - q) * ((N : ℝ) ^ 2) * (η * (1 - η)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 16 * (1 - q)))
      (by positivity : (0 : ℝ) ≤ η * (1 - η))
  calc 16 * (1 - q) * L * (η * (1 - η))
      ≤ 16 * (1 - q) * ((N : ℝ) ^ 2) * (η * (1 - η)) := h1
    _ = 16 * (1 - q) * ((N : ℝ) ^ 2 * η * (1 - η)) := by ring

/-- The `(1+γt)L/N²` term of `schedAbsA` is bounded at `γt = 1/4`, `L = N²`. -/
theorem schedAbsA_termL2_one_add_le {q η Et : ℝ} {N : ℕ} {L : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) (hN : 0 < N)
    (hEt0 : 0 ≤ Et) (hEt : Et ≤ 1 / 4) (hL0 : 0 ≤ L) (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * (1 + Et) * L / ((N : ℝ) ^ 2 * η * (1 - η)) ≤
      16 * (1 - q) * (5 / 4) / (η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1Et : 1 + Et ≤ 5 / 4 := by linarith
  have hden : 0 < (N : ℝ) ^ 2 * η * (1 - η) := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have hprod : (1 + Et) * L ≤ (5 / 4) * (N : ℝ) ^ 2 := by
    have hLnonneg : 0 ≤ L := hL0
    nlinarith [h1Et, hL, hLnonneg]
  calc 16 * (1 - q) * (1 + Et) * L * (η * (1 - η))
      = (16 * (1 - q) * (η * (1 - η))) * ((1 + Et) * L) := by ring
    _ ≤ (16 * (1 - q) * (η * (1 - η))) * ((5 / 4) * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 16 * (1 - q) * (5 / 4) * ((N : ℝ) ^ 2 * η * (1 - η)) := by ring

/-- The `(1+γt)L/(εN²)` term of `schedAbsA` is bounded at `γt = 1/4`, `L = N²`. -/
theorem schedAbsA_termL2_eps_le {q ε η Et : ℝ} {N : ℕ} {L : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hN : 0 < N) (hEt0 : 0 ≤ Et) (hEt : Et ≤ 1 / 4) (hL0 : 0 ≤ L)
    (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * (1 + Et) * L / (ε * η * (1 - η) * (N : ℝ) ^ 2) ≤
      16 * (1 - q) * (5 / 4) / (ε * η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1Et : 1 + Et ≤ 5 / 4 := by linarith
  have hden : 0 < ε * η * (1 - η) * (N : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have hprod : (1 + Et) * L ≤ (5 / 4) * (N : ℝ) ^ 2 := by
    have hLnonneg : 0 ≤ L := hL0
    nlinarith [h1Et, hL, hLnonneg]
  calc 16 * (1 - q) * (1 + Et) * L * (ε * η * (1 - η))
      = (16 * (1 - q) * (ε * η * (1 - η))) * ((1 + Et) * L) := by ring
    _ ≤ (16 * (1 - q) * (ε * η * (1 - η))) * ((5 / 4) * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 16 * (1 - q) * (5 / 4) * (ε * η * (1 - η) * (N : ℝ) ^ 2) := by ring

/-- The `L/(εN²)` term of `schedAbsA` is bounded by its constant. -/
theorem schedAbsA_termL2_eps_const_le {q ε η : ℝ} {N : ℕ} {L : ℝ}
    (_hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hN : 0 < N) (_hL0 : 0 ≤ L) (hL : L ≤ (N : ℝ) ^ 2) :
    16 * (1 - q) * L / (ε * η * (1 - η) * (N : ℝ) ^ 2) ≤
      16 * (1 - q) / (ε * η * (1 - η)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < ε * η * (1 - η) * (N : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have h1 : 16 * (1 - q) * L * (ε * η * (1 - η)) ≤
      16 * (1 - q) * ((N : ℝ) ^ 2) * (ε * η * (1 - η)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 16 * (1 - q)))
      (by positivity : (0 : ℝ) ≤ ε * η * (1 - η))
  calc 16 * (1 - q) * L * (ε * η * (1 - η))
      ≤ 16 * (1 - q) * ((N : ℝ) ^ 2) * (ε * η * (1 - η)) := h1
    _ = 16 * (1 - q) * (ε * η * (1 - η) * (N : ℝ) ^ 2) := by ring

/-- The absolute part of `ΔA` together with `tφ + tμ` is `O(N^{3/8})`. -/
theorem eventually_schedAbsA_le_three_eighths {q ε η : ℝ} {L : ℕ → ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ Et : ℝ, 0 ≤ Et → Et ≤ 1 / 4 →
        scheduleT ε η N +
            schedAbsA q ε η Et (L N) N (schedTPhi q L N) (schedTMu q ε η L N) ≤
          C * (N : ℝ) ^ (3 / 8 : ℝ) := by
  let C : ℝ := 12 * (1 - q) / q
      + 512 * (1 - q) / q
      + 64 / Real.sqrt (ε * η)
      + 32 * muPhiJumpConst q ε η * (1 - q) / q
      + 16 * (1 - q) / (η * (1 - η))
      + 16 * (1 - q) * (5 / 4) / (η * (1 - η))
      + 16 * (1 - q) * (5 / 4) / (ε * η * (1 - η))
      + 8 * (1 - q)
      + 16 * (1 - q) / (ε * η * (1 - η))
  have hC0 : 0 ≤ C := by dsimp [C]; unfold muPhiJumpConst; positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [scheduleT_le_three_eighths hε0 hη0,
    schedTPhi_le_three_eighths hq0 hq1 hL_le,
    schedTMu_le_three_eighths hq0 hq1 hε0 hη0 hη1 hL_le,
    eventually_const_le_mul_three_eighths (c := 12 * (1 - q) / q) (by positivity),
    eventually_const_le_mul_three_eighths (c := 512 * (1 - q) / q) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 64 / Real.sqrt (ε * η)) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 32 * muPhiJumpConst q ε η * (1 - q) / q) (by unfold muPhiJumpConst; positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) / (η * (1 - η))) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) * (5 / 4) / (η * (1 - η))) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) * (5 / 4) / (ε * η * (1 - η))) (by positivity),
    eventually_const_le_mul_three_eighths (c := 8 * (1 - q)) (by positivity),
    eventually_const_le_mul_three_eighths
      (c := 16 * (1 - q) / (ε * η * (1 - η))) (by positivity),
    hL_le, Filter.eventually_ge_atTop 1]
    with N hT hPhi hMu hC1 hC2 hC2b hC3 hC4 hC5 hC6 hC7 hC8 hL hN
  intro Et hEt0 hEt
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLNN : (L N : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := hL
      _ ≤ (N : ℝ) * (N : ℝ) := by
          have hsqrtle : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
            rw [Real.sqrt_le_iff]; constructor <;> nlinarith [hN1]
          exact mul_le_mul_of_nonneg_left hsqrtle hN0.le
      _ = (N : ℝ) ^ 2 := by ring
  have ht1 := schedAbsA_termL2_le hq0 hq1 hη0 hη1 (by omega : 0 < N) (Nat.cast_nonneg _) hLNN
  have ht2 := schedAbsA_termL2_one_add_le hq0 hq1 hη0 hη1 (by omega : 0 < N) hEt0 hEt (Nat.cast_nonneg _) hLNN
  have ht3 := schedAbsA_termL2_eps_le hq0 hq1 hε0 hη0 hη1 (by omega : 0 < N) hEt0 hEt (Nat.cast_nonneg _) hLNN
  have ht4 : 8 * (1 - q) * (L N : ℝ) / (N : ℝ) ^ 2 ≤ 8 * (1 - q) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
    nlinarith [hLNN, hq0.le, hq1.le, (by positivity : (0 : ℝ) ≤ (L N : ℝ))]
  have ht5 := schedAbsA_termL2_eps_const_le hq0 hq1 hε0 hη0 hη1 (by omega : 0 < N) (Nat.cast_nonneg _) hLNN
  have h2Mu : 2 * schedTMu q ε η L N ≤
      (32 * muPhiJumpConst q ε η * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by
    calc 2 * schedTMu q ε η L N
        ≤ 2 * (16 * muPhiJumpConst q ε η * (1 - q) / q * (N : ℝ) ^ (3 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hMu (by norm_num)
      _ = (32 * muPhiJumpConst q ε η * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ) := by ring
  have hdist : C * (N : ℝ) ^ (3 / 8 : ℝ) =
      (12 * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (512 * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (64 / Real.sqrt (ε * η)) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (32 * muPhiJumpConst q ε η * (1 - q) / q) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) / (η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) * (5 / 4) / (η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) * (5 / 4) / (ε * η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (8 * (1 - q)) * (N : ℝ) ^ (3 / 8 : ℝ)
      + (16 * (1 - q) / (ε * η * (1 - η))) * (N : ℝ) ^ (3 / 8 : ℝ) := by
    dsimp [C]
    ring
  rw [hdist]
  unfold schedAbsA
  linarith [hT, hPhi, hMu, h2Mu, hC1, hC2, hC2b, hC3, hC4, hC5, hC6, hC7, hC8,
    ht1, ht2, ht3, ht4, ht5, hq0.le, hq1.le, hε0.le, hη0.le, hη1.le, hEt0]

/-- The `γ`-proportional part of `schedDeltaA`, together with `p0·α`, is at most a
quarter of the Gronwall budget. -/
theorem schedPropA_le_budget {q ε η εg E G α C p0 : ℝ} {L N : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hεg0 : 0 < εg)
    (hεgle : εg ≤ ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024)
    (hN0 : (0 : ℝ) < (N : ℝ))
    (hαdef : α = (L : ℝ) / (εg * C)) (hC0 : 0 < C) (hCle : C ≤ (N : ℝ) ^ 2 / 2)
    (hp0 : ε ≤ p0) (hG : 0 ≤ G) (hα0 : 0 ≤ α) (hα2 : (1 + α) ^ 2 ≤ 2)
    (hE : E = G * (1 + α) ^ 2) (hGN : 64 ≤ G * (N : ℝ)) :
    schedPropA q ε η E L N + p0 * α ≤ (1 / 4) * (G * p0 * (N : ℝ) * α) := by
  have hp0nn : 0 ≤ p0 := le_trans hε0.le hp0
  have hB0 : 0 ≤ G * p0 * (N : ℝ) * α := by positivity
  have hP1 := budget_term_linear (c := 32 * (1 - q)) (E := E) (G := G)
    (L := (L : ℝ)) (N := (N : ℝ)) (α := α) (εg := εg) (η := η) (ε := ε)
    (C := C) (p0 := p0)
    (by positivity) hG hE hα0 hα2 hε0 hη0 hη1 hεg0 hN0 hαdef hC0 hCle hp0
  have hP2a := budget_term_linear_eps (c := 16 * (1 - q)) (E := E) (G := G)
    (L := (L : ℝ)) (N := (N : ℝ)) (α := α) (εg := εg) (η := η) (ε := ε)
    (C := C) (p0 := p0)
    (by positivity) hG hE hα0 hα2 hε0 hη0 hη1 hεg0 hN0 hαdef hC0 hCle hp0
  have hP2 : 16 * (1 - q) * E * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)) ≤
      (2 * (16 * (1 - q)) * εg / (ε * η * (1 - η) * ε)) *
        (G * p0 * (N : ℝ) * α) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hP2a
  have hε51 : ε ^ (5 / 2 : ℝ) ≤ ε := by
    calc ε ^ (5 / 2 : ℝ) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
      _ = ε := Real.rpow_one ε
  have hε52 : ε ^ (5 / 2 : ℝ) ≤ ε * ε := by
    have h := Real.rpow_le_rpow_of_exponent_ge (x := ε) (y := (5 / 2 : ℝ)) (z := (2 : ℝ))
      hε0 hε1 (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    simpa [pow_two] using h
  have hc1 : 2 * (32 * (1 - q)) * εg / (η * (1 - η) * ε) ≤ (1 - q) / 16 := by
    have hden : 0 < η * (1 - η) * ε := by positivity
    rw [div_le_iff₀ hden]
    have hs1 : 64 * (1 - q) * εg ≤
        64 * (1 - q) * (ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024) :=
      mul_le_mul_of_nonneg_left hεgle (by positivity)
    have hs2 : 64 * (1 - q) * (ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024) ≤
        64 * (1 - q) * (ε * η * (1 - η) / 1024) := by
      have h52 : ε ^ (5 / 2 : ℝ) * η * (1 - η) ≤ ε * η * (1 - η) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hε51 (by positivity : (0 : ℝ) ≤ η))
          (by positivity : (0 : ℝ) ≤ 1 - η)
      calc 64 * (1 - q) * (ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024)
          = (64 * (1 - q) / 1024) * (ε ^ (5 / 2 : ℝ) * η * (1 - η)) := by ring
        _ ≤ (64 * (1 - q) / 1024) * (ε * η * (1 - η)) :=
            mul_le_mul_of_nonneg_left h52 (by positivity)
        _ = 64 * (1 - q) * (ε * η * (1 - η) / 1024) := by ring
    calc 2 * (32 * (1 - q)) * εg = 64 * (1 - q) * εg := by ring
      _ ≤ 64 * (1 - q) * (ε * η * (1 - η) / 1024) := hs1.trans hs2
      _ = (1 - q) / 16 * (η * (1 - η) * ε) := by ring
  have hc2 : 2 * (16 * (1 - q)) * εg / (ε * η * (1 - η) * ε) ≤ (1 - q) / 32 := by
    have hden : 0 < ε * η * (1 - η) * ε := by positivity
    rw [div_le_iff₀ hden]
    have hs1 : 32 * (1 - q) * εg ≤
        32 * (1 - q) * (ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024) :=
      mul_le_mul_of_nonneg_left hεgle (by positivity)
    have hs2 : 32 * (1 - q) * (ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024) ≤
        32 * (1 - q) * (ε * ε * η * (1 - η) / 1024) := by
      have h52 : ε ^ (5 / 2 : ℝ) * η * (1 - η) ≤ ε * ε * η * (1 - η) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hε52 (by positivity : (0 : ℝ) ≤ η))
          (by positivity : (0 : ℝ) ≤ 1 - η)
      calc 32 * (1 - q) * (ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024)
          = (32 * (1 - q) / 1024) * (ε ^ (5 / 2 : ℝ) * η * (1 - η)) := by ring
        _ ≤ (32 * (1 - q) / 1024) * (ε * ε * η * (1 - η)) :=
            mul_le_mul_of_nonneg_left h52 (by positivity)
        _ = 32 * (1 - q) * (ε * ε * η * (1 - η) / 1024) := by ring
    calc 2 * (16 * (1 - q)) * εg = 32 * (1 - q) * εg := by ring
      _ ≤ 32 * (1 - q) * (ε * ε * η * (1 - η) / 1024) := hs1.trans hs2
      _ = (1 - q) / 32 * (ε * η * (1 - η) * ε) := by ring
  have hP1' : 32 * (1 - q) * E * (L : ℝ) / ((N : ℝ) * η * (1 - η)) ≤
      ((1 - q) / 16) * (G * p0 * (N : ℝ) * α) :=
    hP1.trans (mul_le_mul_of_nonneg_right hc1 hB0)
  have hP2' : 16 * (1 - q) * E * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)) ≤
      ((1 - q) / 32) * (G * p0 * (N : ℝ) * α) :=
    hP2.trans (mul_le_mul_of_nonneg_right hc2 hB0)
  have hp : p0 * α ≤ (1 / 64) * (G * p0 * (N : ℝ) * α) := by
    have hpa : 0 ≤ p0 * α := by positivity
    calc p0 * α = (p0 * α) * 1 := by ring
      _ ≤ (p0 * α) * (G * (N : ℝ) / 64) := by
          have hgn : 1 ≤ G * (N : ℝ) / 64 := by linarith
          exact mul_le_mul_of_nonneg_left hgn hpa
      _ = (1 / 64) * (G * p0 * (N : ℝ) * α) := by ring
  unfold schedPropA
  have hsum : ((1 - q) / 16) * (G * p0 * (N : ℝ) * α) +
        ((1 - q) / 32) * (G * p0 * (N : ℝ) * α) +
        (1 / 64) * (G * p0 * (N : ℝ) * α) ≤
      (1 / 4) * (G * p0 * (N : ℝ) * α) := by
    nlinarith [hB0, hq0.le, hq1.le]
  linarith [hP1', hP2', hp, hsum]

/-- **`hδA` eventual lemma.** The `A` drift tolerance plus `tφ + tμ` and the
`p0·α` term is eventually inside the Gronwall budget `γs(k) p0 N α`. -/
theorem eventually_deltaA_le_budget {q ε η εg γ0 : ℝ} {γs γts : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ} {γmaxE γtmaxE : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hεg0 : 0 < εg) (hεgle : εg ≤ ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024)
    (hγ0 : 0 < γ0) (hγ0_le : ∀ N k : ℕ, γ0 ≤ γs N k)
    (hγs_nonneg : ∀ N k : ℕ, 0 ≤ γs N k)
    (hγts_eq : ∀ N k : ℕ, γts N k = γs N k)
    (hL_le : ∀ᶠ N : ℕ in Filter.atTop,
      (L N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ))
    (hL_ge : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * Real.sqrt (N : ℝ) / 2 ≤ (L N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (s0 : State N),
      γs N (k + 1) ≤ 1 / 4 →
      (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2 ≤ 2 →
      γs N (k + 1) = γs N k * (1 + (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ^ 2 →
      ¬ bootstrapStop q ε η γmaxE γtmaxE N s0 →
      GoodGraph N (γs N k) (γts N k) s0 →
      scheduleT ε η N +
          schedDeltaA q ε η (γs N (k + 1)) (γts N (k + 1)) (L N) N
            (schedTPhi q L N) (schedTMu q ε η L N) +
          edgeDensity N s0 * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) ≤
        γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
  obtain ⟨C, hC0, hAbs⟩ := eventually_schedAbsA_le_three_eighths hq0 hq1 hε0 hη0 hη1 hL_le
  have hSmall := eventually_three_eighths_le_sqrt (C := C)
    (c := (3 / 4) * (γ0 * ε / (2 * εg))) (by positivity)
  filter_upwards [hAbs, hSmall, hL_le, hL_ge,
    Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop (Nat.ceil (64 / γ0))]
    with N hAbsN hSmallN hL hLge hN hNbig
  intro k s0 hEk14 hα2N hγs_recN hnotstop hgood
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hCle : (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two (K := ℝ) N]; nlinarith
  have hεp : ε ≤ edgeDensity N s0 := by
    have hns : ¬ Sparse N ε s0 := fun hs => hnotstop (bootstrapStop_of_sparse hs)
    have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s0.edges.card : ℝ) := le_of_not_gt hns
    rw [edgeDensity, le_div_iff₀ hCpos]
    linarith
  have hGN : 64 ≤ γs N k * (N : ℝ) := by
    have hNR : 64 / γ0 ≤ (N : ℝ) := by
      calc 64 / γ0 ≤ (Nat.ceil (64 / γ0) : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast hNbig
    rw [div_le_iff₀ hγ0] at hNR
    have h1 : γ0 * (N : ℝ) ≤ γs N k * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (hγ0_le N k) (Nat.cast_nonneg N)
    linarith
  have hEtEq : γts N (k + 1) = γs N (k + 1) := hγts_eq N (k + 1)
  have hProp := schedPropA_le_budget (q := q) (ε := ε) (η := η) (εg := εg)
    (E := γs N (k + 1)) (G := γs N k)
    (α := (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))
    (C := (Nat.choose N 2 : ℝ)) (p0 := edgeDensity N s0) (L := L N) (N := N)
    hq0 hq1 hε0 hε1 hη0 hη1 hεg0 hεgle hN0 rfl hCpos hCle hεp
    (hγs_nonneg N k) (by positivity) hα2N hγs_recN hGN
  have habs := hAbsN (γs N (k + 1)) (hγs_nonneg N (k + 1)) hEk14
  have hbud := budget_ge_sqrt_pointwise (γ0 := γ0) (ε := ε) (εg := εg)
    (p0 := edgeDensity N s0) (γs := γs) (L := L) (N := N) (k := k)
    hγ0 hε0 hεg0 (hγ0_le N k) hεp hN hLge
  have hsmall : C * (N : ℝ) ^ (3 / 8 : ℝ) ≤
      (3 / 4) * (γs N k * edgeDensity N s0 * (N : ℝ) *
        ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by
    have h1 : C * (N : ℝ) ^ (3 / 8 : ℝ) ≤
        (3 / 4) * (γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg)) := by
      calc C * (N : ℝ) ^ (3 / 8 : ℝ)
          ≤ (3 / 4) * (γ0 * ε / (2 * εg)) * Real.sqrt (N : ℝ) := hSmallN
        _ = (3 / 4) * (γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg)) := by ring
    have h2 : (3 / 4) * (γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg)) ≤
        (3 / 4) * (γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by
      have := hbud
      linarith
    linarith
  have hsplit := schedDeltaA_eq_prop_add_abs q ε η (γs N (k + 1)) (L N) N
    (schedTPhi q L N) (schedTMu q ε η L N)
    (ne_of_gt hq0) (ne_of_gt hη0) (ne_of_gt (by linarith : 0 < 1 - η))
    (ne_of_gt hε0) (ne_of_gt hN0)
  rw [hEtEq]
  calc scheduleT ε η N +
        schedDeltaA q ε η (γs N (k + 1)) (γs N (k + 1)) (L N) N
          (schedTPhi q L N) (schedTMu q ε η L N) +
        edgeDensity N s0 * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))
      = (scheduleT ε η N +
          schedAbsA q ε η (γs N (k + 1)) (L N) N (schedTPhi q L N) (schedTMu q ε η L N)) +
        (schedPropA q ε η (γs N (k + 1)) (L N) N +
          edgeDensity N s0 * ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by
        rw [hsplit]; ring
    _ ≤ C * (N : ℝ) ^ (3 / 8 : ℝ) +
          (1 / 4) * (γs N k * edgeDensity N s0 * (N : ℝ) *
            ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by
        linarith [habs, hProp]
    _ ≤ (3 / 4) * (γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) +
        (1 / 4) * (γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by
        linarith [hsmall]
    _ = γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by ring

end OffendedVoterModel.Proof
