module

public import OffendedVoterModel.Proof.EpochInitial
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

namespace OffendedVoterModel.Proof

/-!
# Gated Gronwall step and geometric schedule for the multi-epoch bootstrap

This file proves the elementary algebraic and exponential bounds for the geometric
schedule `γ_k = γ₀ (1 + 1 / (4(K + 1)))^(2k)` used in the multi-epoch bootstrap.
-/

/-- **Gated Gronwall step.** If the per-epoch drift is at most a `1/(4n)` fraction of
`γ p N` and the density drops by at most a `1/(4n)` relative factor, then the geometric
schedule `γ ↦ γ (1 + 1/(4n))²` satisfies the epoch Gronwall inequality. -/
theorem gated_gronwall_step {K : ℕ} {p0 p' γ N : ℝ}
    (hγ : 0 ≤ γ) (hN : 0 < N)
    (hdrop : p0 ≤ p' * (1 + 1 / (4 * ((K : ℝ) + 1)))) :
    γ * p0 * N + γ * p0 * N / (4 * ((K : ℝ) + 1)) ≤
      (γ * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ 2) * p' * N := by
  set t : ℝ := 1 / (4 * ((K : ℝ) + 1))
  have ht : 0 ≤ t := by positivity
  have hfac : 0 ≤ γ * N * (1 + t) := by positivity
  have hmul : γ * N * (1 + t) * p0 ≤ γ * N * (1 + t) * (p' * (1 + t)) :=
    mul_le_mul_of_nonneg_left hdrop hfac
  have hlhs : γ * p0 * N + γ * p0 * N / (4 * ((K : ℝ) + 1)) = γ * N * (1 + t) * p0 := by
    dsimp [t]
    ring
  have hrhs : (γ * (1 + t) ^ 2) * p' * N = γ * N * (1 + t) * (p' * (1 + t)) := by
    ring
  linarith

/-- **Geometric schedule stays under twice its initial value.** -/
theorem geometric_schedule_envelope {K : ℕ} {γ0 : ℝ} (hγ0 : 0 ≤ γ0) :
    ∀ k ≤ K, γ0 * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * k) ≤ 2 * γ0 := by
  intro k hk
  set t : ℝ := 1 / (4 * ((K : ℝ) + 1))
  have ht : 0 ≤ t := by positivity
  have h1t : 1 ≤ 1 + t := by linarith
  have hpow_mono : (1 + t) ^ (2 * k) ≤ (1 + t) ^ (2 * (K + 1)) :=
    pow_le_pow_right₀ h1t (by omega)
  have h1t_exp : 1 + t ≤ Real.exp t := by
    linarith [Real.add_one_le_exp t]
  have hpow_exp : (1 + t) ^ (2 * (K + 1)) ≤ (Real.exp t) ^ (2 * (K + 1)) :=
    pow_le_pow_left₀ (by linarith) h1t_exp _
  have hexp_eq : (Real.exp t) ^ (2 * (K + 1)) = Real.exp (1 / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    dsimp [t]
    push_cast
    field_simp
    ring
  have hexp_le : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
    have he1 : Real.exp 1 < 3 := by
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have hbound : (1 + t) ^ (2 * k) ≤ 2 := by
    linarith [hpow_mono, hpow_exp, hexp_eq, hexp_le]
  nlinarith

/-- **Gated Gronwall along the epoch schedule.** -/
theorem geometric_schedule_gronwall {K : ℕ} {p0 p' γ0 N : ℝ}
    (hγ0 : 0 ≤ γ0) (hN : 0 < N)
    (hdrop : p0 ≤ p' * (1 + 1 / (4 * ((K : ℝ) + 1)))) :
    ∀ k ≤ K,
      (γ0 * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * k)) * p0 * N +
          (γ0 * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * k)) * p0 * N /
            (4 * ((K : ℝ) + 1)) ≤
        (γ0 * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * (k + 1))) * p' * N := by
  intro k _hk
  have hγk : 0 ≤ γ0 * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * k) := by positivity
  have hstep := gated_gronwall_step hγk hN hdrop
  have hpow :
      (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * k) * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ 2 =
        (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * (k + 1)) := by
    rw [← pow_add]
    congr 1
  have hrhs :
      (γ0 * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * k) * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ 2) *
          p' * N =
        (γ0 * (1 + 1 / (4 * ((K : ℝ) + 1))) ^ (2 * (k + 1))) * p' * N := by
    rw [mul_assoc γ0, hpow]
  linarith

end OffendedVoterModel.Proof
