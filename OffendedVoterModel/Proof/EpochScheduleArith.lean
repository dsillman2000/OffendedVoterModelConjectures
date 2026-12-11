module

public import OffendedVoterModel.Proof.EpochScheduleDrift

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1000000

public section

namespace OffendedVoterModel.Proof

/-!
# Budget arithmetic for the scheduled drift bounds

Reusable inequalities comparing a `γs(k+1)`-proportional drift term with the Gronwall
budget `γs k p0 N α`. The key input is `L = α εg C(N,2)` and `C(N,2) ≤ N²/2`, which makes
every such term a small multiple of the budget once `p0 ≥ ε` and `(1+α)² ≤ 2`.
-/

/-- A term `c·E·L/(N·η(1−η))` with `E = γs(k+1) = G(1+α)²` is at most
`2c εg/(η(1−η)ε)` times the budget `G p0 N α`. -/
theorem budget_term_linear {c E G L N α εg η ε C p0 : ℝ}
    (hc : 0 ≤ c) (hG : 0 ≤ G) (hE : E = G * (1 + α) ^ 2) (hα0 : 0 ≤ α)
    (hα2 : (1 + α) ^ 2 ≤ 2) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hεg0 : 0 < εg) (hN0 : 0 < N)
    (hαdef : α = L / (εg * C)) (hC0 : 0 < C) (hCle : C ≤ N ^ 2 / 2)
    (hp0 : ε ≤ p0) :
    c * E * L / (N * η * (1 - η)) ≤
      (2 * c * εg / (η * (1 - η) * ε)) * (G * p0 * N * α) := by
  have hη : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  have hGα : 0 ≤ G * α := mul_nonneg hG hα0
  have hLeq : L = α * (εg * C) := by
    rw [hαdef]
    field_simp
  rw [hE, hLeq]
  have hkey : c * (G * (1 + α) ^ 2) * (α * (εg * C)) / (N * η * (1 - η)) =
      (c * (1 + α) ^ 2 * εg * C / (N * η * (1 - η))) * (G * α) := by ring
  rw [hkey]
  have hcoef : 0 ≤ G * α := hGα
  have hred : (1 + α) ^ 2 * C * ε ≤ 2 * p0 * N ^ 2 := by
    have h1 : (1 + α) ^ 2 * C ≤ 2 * (N ^ 2 / 2) := by nlinarith [hα2, hCle]
    nlinarith [h1, hp0, hε0.le]
  have htarget : c * (1 + α) ^ 2 * εg * C / (N * η * (1 - η)) ≤
      2 * c * εg / (η * (1 - η) * ε) * (p0 * N) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hred
      (show 0 ≤ c * εg * (η * (1 - η)) by positivity)]
  calc (c * (1 + α) ^ 2 * εg * C / (N * η * (1 - η))) * (G * α)
      ≤ (2 * c * εg / (η * (1 - η) * ε) * (p0 * N)) * (G * α) :=
        mul_le_mul_of_nonneg_right htarget hcoef
    _ = (2 * c * εg / (η * (1 - η) * ε)) * (G * p0 * N * α) := by ring

/-- A term `c·E·L/(ε·N·η(1−η))` is at most `2c εg/(ε²η(1−η))` times the budget. -/
theorem budget_term_linear_eps {c E G L N α εg η ε C p0 : ℝ}
    (hc : 0 ≤ c) (hG : 0 ≤ G) (hE : E = G * (1 + α) ^ 2) (hα0 : 0 ≤ α)
    (hα2 : (1 + α) ^ 2 ≤ 2) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hεg0 : 0 < εg) (hN0 : 0 < N)
    (hαdef : α = L / (εg * C)) (hC0 : 0 < C) (hCle : C ≤ N ^ 2 / 2)
    (hp0 : ε ≤ p0) :
    c * E * L / (ε * N * η * (1 - η)) ≤
      (2 * c * εg / (ε * η * (1 - η) * ε)) * (G * p0 * N * α) := by
  have hη : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  have hGα : 0 ≤ G * α := mul_nonneg hG hα0
  have hLeq : L = α * (εg * C) := by
    rw [hαdef]
    field_simp
  rw [hE, hLeq]
  have hkey : c * (G * (1 + α) ^ 2) * (α * (εg * C)) / (ε * N * η * (1 - η)) =
      (c * (1 + α) ^ 2 * εg * C / (ε * N * η * (1 - η))) * (G * α) := by ring
  rw [hkey]
  have hred : (1 + α) ^ 2 * C * ε ≤ 2 * p0 * N ^ 2 := by
    have h1 : (1 + α) ^ 2 * C ≤ 2 * (N ^ 2 / 2) := by nlinarith [hα2, hCle]
    nlinarith [h1, hp0, hε0.le]
  have htarget : c * (1 + α) ^ 2 * εg * C / (ε * N * η * (1 - η)) ≤
      2 * c * εg / (ε * η * (1 - η) * ε) * (p0 * N) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hred
      (show 0 ≤ c * εg * (η * (1 - η)) by positivity)]
  calc (c * (1 + α) ^ 2 * εg * C / (ε * N * η * (1 - η))) * (G * α)
      ≤ (2 * c * εg / (ε * η * (1 - η) * ε) * (p0 * N)) * (G * α) :=
        mul_le_mul_of_nonneg_right htarget hGα
    _ = (2 * c * εg / (ε * η * (1 - η) * ε)) * (G * p0 * N * α) := by ring

/-- The `γ`-proportional part of `schedDeltaD` at `(E, Et)`. -/
@[expose] noncomputable def schedPropD (q ε η E Et : ℝ) (L N : ℕ) : ℝ :=
  8 * (1 - q) * Et * (L : ℝ) / ((N : ℝ) * η * (1 - η))
    + 32 * (1 - q) * (2 * Et * (2 + Et) + E * Real.sqrt (2 + Et) / Real.sqrt ε) *
        (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
    + 16 * (1 - q) * E * (L : ℝ) / ((N : ℝ) * η * (1 - η))

/-- The absolute part of `schedDeltaD` at `(E, Et)`. -/
@[expose] noncomputable def schedAbsD (q ε η _E Et : ℝ) (L N : ℕ) (tμc tW : ℝ) : ℝ :=
  4 * (1 - q) / q + (1 - q) / q * tμc
    + 32 * (1 - q) * (2 + Et) / (ε * q * η * (1 - η))
    + 512 * (1 - q) * (1 + Et) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
    + 8 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))
    + 8 * (1 - q) * (1 + Et) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
    + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
    + 16 * (1 - q) * (L : ℝ) / ((N : ℝ) ^ 2 * η * (1 - η))

/-- The `Δd` expression splits into its `γ`-proportional and absolute parts. -/
theorem schedDeltaD_eq_prop_add_abs (q ε η E Et : ℝ) (L N : ℕ) (tμc tW : ℝ)
    (hq : q ≠ 0) (hη : η ≠ 0) (hη1 : 1 - η ≠ 0) (hε : ε ≠ 0) (hN : (N : ℝ) ≠ 0) :
    schedDeltaD q ε η E Et L N tμc tW =
      schedPropD q ε η E Et L N + schedAbsD q ε η E Et L N tμc tW := by
  unfold schedDeltaD schedPropD schedAbsD
  field_simp [hq, hη, hη1, hε, hN]
  ring

/-- The `γ`-proportional part of `Δd` is at most `3/5` of the Gronwall budget. -/
theorem schedPropD_le_budget {q ε η εg E Et G α C p0 : ℝ} {L N : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hεg0 : 0 < εg) (hεgle : εg ≤ ε ^ (5 / 2 : ℝ) * η * (1 - η) / 1024)
    (hε1 : ε ≤ 1) (hN0 : (0 : ℝ) < (N : ℝ))
    (hαdef : α = (L : ℝ) / (εg * C)) (hC0 : 0 < C) (hCle : C ≤ (N : ℝ) ^ 2 / 2)
    (hp0 : ε ≤ p0) (hG : 0 ≤ G) (hα0 : 0 ≤ α) (hα2 : (1 + α) ^ 2 ≤ 2)
    (hE : E = G * (1 + α) ^ 2) (hEt : Et = E) (hE14 : E ≤ 1 / 4) :
    schedPropD q ε η E Et L N ≤
      (3 / 5) * (G * p0 * N * α) := by
  have h1mq : 0 ≤ 1 - q := by linarith
  have hη : 0 < η * (1 - η) := mul_pos hη0 (by linarith)
  have h8 : 0 ≤ 8 * (1 - q) := mul_nonneg (by norm_num) h1mq
  have h16 : 0 ≤ 16 * (1 - q) := mul_nonneg (by norm_num) h1mq
  have h32 : 0 ≤ 32 * (1 - q) := mul_nonneg (by norm_num) h1mq
  have h48 : 0 ≤ 48 * (1 - q) := mul_nonneg (by norm_num) h1mq
  have h144 : 0 ≤ 144 * (1 - q) := mul_nonneg (by norm_num) h1mq
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hp0pos : 0 ≤ p0 := le_trans hε0.le hp0
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hB : 0 ≤ G * p0 * (N : ℝ) * α :=
    mul_nonneg (mul_nonneg (mul_nonneg hG hp0pos) hNnonneg) hα0
  -- Term 3: the γt part of the determinant.
  have h3 : 8 * (1 - q) * Et * (L : ℝ) / ((N : ℝ) * η * (1 - η)) ≤
      (2 * (8 * (1 - q)) * εg / (η * (1 - η) * ε)) * (G * p0 * (N : ℝ) * α) := by
    rw [hEt]
    exact budget_term_linear (c := 8 * (1 - q)) h8 hG hE hα0 hα2
      hε0 hη0 hη1 hεg0 hN0 hαdef hC0 hCle hp0
  -- Term 10a: the γ part of the mixed term.
  have h10 : 16 * (1 - q) * E * (L : ℝ) / ((N : ℝ) * η * (1 - η)) ≤
      (2 * (16 * (1 - q)) * εg / (η * (1 - η) * ε)) * (G * p0 * (N : ℝ) * α) := by
    exact budget_term_linear (c := 16 * (1 - q)) h16 hG hE hα0 hα2
      hε0 hη0 hη1 hεg0 hN0 hαdef hC0 hCle hp0
  -- Term 4: the γt(2+γt) and γ√(2+γt)/√ε parts, combined.
  have hsqε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have h2E : 2 + E ≤ 9 / 4 := by linarith
  have hsqrtE : Real.sqrt (2 + E) ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h2E
  have hc4 : 0 ≤ 144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε := by
    exact add_nonneg h144 (div_nonneg h48 hsqε.le)
  have h4scalar :
      32 * (1 - q) * (2 * Et * (2 + Et) + E * Real.sqrt (2 + Et) / Real.sqrt ε) ≤
        (144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) * E := by
    rw [hEt]
    have hfac : 0 ≤ 1 - q := h1mq
    have hinner : 2 * E * (2 + E) + E * Real.sqrt (2 + E) / Real.sqrt ε ≤
        (9 / 2 + 3 / (2 * Real.sqrt ε)) * E := by
      have h1 : 2 * E * (2 + E) ≤ (9 / 2) * E := by nlinarith [hE0, hE14]
      have h2 : E * Real.sqrt (2 + E) / Real.sqrt ε ≤ (3 / (2 * Real.sqrt ε)) * E := by
        rw [div_le_iff₀ hsqε]
        have h3 : E * Real.sqrt (2 + E) ≤ E * (3 / 2) :=
          mul_le_mul_of_nonneg_left hsqrtE hE0
        have h4 : (3 / (2 * Real.sqrt ε)) * E * Real.sqrt ε = (3 / 2) * E := by
          field_simp
        linarith
      nlinarith [h1, h2]
    calc 32 * (1 - q) * (2 * E * (2 + E) + E * Real.sqrt (2 + E) / Real.sqrt ε)
        ≤ 32 * (1 - q) * ((9 / 2 + 3 / (2 * Real.sqrt ε)) * E) := by
          exact mul_le_mul_of_nonneg_left hinner h32
      _ = (144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) * E := by field_simp; ring
  have h4term :
      32 * (1 - q) * (2 * Et * (2 + Et) + E * Real.sqrt (2 + Et) / Real.sqrt ε) *
          (L : ℝ) / (ε * (N : ℝ) * η * (1 - η)) ≤
        (144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) * E * (L : ℝ) /
          (ε * (N : ℝ) * η * (1 - η)) := by
    have hcoef : 0 ≤ (L : ℝ) / (ε * (N : ℝ) * η * (1 - η)) := by positivity
    calc 32 * (1 - q) * (2 * Et * (2 + Et) + E * Real.sqrt (2 + Et) / Real.sqrt ε) *
            (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
        = (32 * (1 - q) * (2 * Et * (2 + Et) + E * Real.sqrt (2 + Et) / Real.sqrt ε)) *
            ((L : ℝ) / (ε * (N : ℝ) * η * (1 - η))) := by ring
      _ ≤ ((144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) * E) *
            ((L : ℝ) / (ε * (N : ℝ) * η * (1 - η))) :=
          mul_le_mul_of_nonneg_right h4scalar hcoef
      _ = (144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) * E * (L : ℝ) /
            (ε * (N : ℝ) * η * (1 - η)) := by ring
  have h4 : 32 * (1 - q) * (2 * Et * (2 + Et) + E * Real.sqrt (2 + Et) / Real.sqrt ε) *
        (L : ℝ) / (ε * (N : ℝ) * η * (1 - η)) ≤
      (2 * (144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) * εg /
        (ε * η * (1 - η) * ε)) * (G * p0 * (N : ℝ) * α) := by
    refine h4term.trans ?_
    exact budget_term_linear_eps (c := 144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) hc4
      hG hE hα0 hα2 hε0 hη0 hη1 hεg0 hN0 hαdef hC0 hCle hp0
  -- Coefficient bounds.
  have hε32 : 0 ≤ ε ^ (3 / 2 : ℝ) := Real.rpow_nonneg hε0.le _
  have hε32le : ε ^ (3 / 2 : ℝ) ≤ 1 := by
    rw [← Real.one_rpow (3 / 2 : ℝ)]
    exact Real.rpow_le_rpow hε0.le hε1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hsqle : Real.sqrt ε ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hε1
  have hε52 : ε ^ (5 / 2 : ℝ) = ε ^ (3 / 2 : ℝ) * ε := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hε0, Real.rpow_one]
  have hcoef3 : (2 * (8 * (1 - q)) * εg / (η * (1 - η) * ε)) ≤
      16 * (1 - q) / 1024 := by
    have h1 : εg / (η * (1 - η) * ε) ≤ ε ^ (3 / 2 : ℝ) / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [hε52] at hεgle
      nlinarith [hεgle, hε0.le, hη.le]
    have h2 : (2 * (8 * (1 - q)) * εg / (η * (1 - η) * ε)) =
        16 * (1 - q) * (εg / (η * (1 - η) * ε)) := by ring
    rw [h2]
    have h16 : 0 ≤ 16 * (1 - q) := by positivity
    nlinarith [h1, h16, hε32, hε32le]
  have hcoef10 : (2 * (16 * (1 - q)) * εg / (η * (1 - η) * ε)) ≤
      32 * (1 - q) / 1024 := by
    have h1 : εg / (η * (1 - η) * ε) ≤ ε ^ (3 / 2 : ℝ) / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [hε52] at hεgle
      nlinarith [hεgle, hε0.le, hη.le]
    have h2 : (2 * (16 * (1 - q)) * εg / (η * (1 - η) * ε)) =
        32 * (1 - q) * (εg / (η * (1 - η) * ε)) := by ring
    rw [h2]
    have h32 : 0 ≤ 32 * (1 - q) := by positivity
    nlinarith [h1, h32, hε32, hε32le]
  have hcoef4 : (2 * (144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) * εg /
        (ε * η * (1 - η) * ε)) ≤ (288 * (1 - q) + 96 * (1 - q)) / 1024 := by
    have hbase : εg / (ε * η * (1 - η) * ε) ≤ Real.sqrt ε / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [Real.sqrt_eq_rpow]
      have hε32eq : ε ^ (1 / 2 : ℝ) * (ε * η * (1 - η) * ε) =
          ε ^ (3 / 2 : ℝ) * ε * η * (1 - η) := by
        have h1 : ε ^ (1 / 2 : ℝ) * ε = ε ^ (3 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hε0, Real.rpow_one]
        calc ε ^ (1 / 2 : ℝ) * (ε * η * (1 - η) * ε)
            = (ε ^ (1 / 2 : ℝ) * ε) * (ε * η * (1 - η)) := by ring
          _ = ε ^ (3 / 2 : ℝ) * (ε * η * (1 - η)) := by rw [h1]
          _ = ε ^ (3 / 2 : ℝ) * ε * η * (1 - η) := by ring
      rw [hε32eq]
      rw [hε52] at hεgle
      nlinarith [hεgle, hε0.le, hη.le]
    have hsplit : (2 * (144 * (1 - q) + 48 * (1 - q) / Real.sqrt ε) * εg /
          (ε * η * (1 - η) * ε)) =
        (288 * (1 - q) + 96 * (1 - q) / Real.sqrt ε) * (εg / (ε * η * (1 - η) * ε)) := by
      ring
    rw [hsplit]
    have hma : 0 ≤ 288 * (1 - q) := by positivity
    have hmb : 0 ≤ 96 * (1 - q) / Real.sqrt ε := by positivity
    have hm1 : 288 * (1 - q) * (εg / (ε * η * (1 - η) * ε)) ≤
        288 * (1 - q) * (Real.sqrt ε / 1024) :=
      mul_le_mul_of_nonneg_left hbase hma
    have hm2 : 96 * (1 - q) / Real.sqrt ε * (εg / (ε * η * (1 - η) * ε)) ≤
        96 * (1 - q) * (1 / 1024) := by
      have := mul_le_mul_of_nonneg_left hbase hmb
      have heq : 96 * (1 - q) / Real.sqrt ε * (Real.sqrt ε / 1024) =
          96 * (1 - q) * (1 / 1024) := by field_simp
      linarith [heq ▸ this]
    have hsqle' : Real.sqrt ε ≤ 1 := hsqle
    have h288 : 288 * (1 - q) * (Real.sqrt ε / 1024) ≤ 288 * (1 - q) / 1024 := by
      nlinarith [hma, hsqle']
    linarith
  calc schedPropD q ε η E Et L N
      = 8 * (1 - q) * Et * (L : ℝ) / ((N : ℝ) * η * (1 - η))
        + 32 * (1 - q) * (2 * Et * (2 + Et) + E * Real.sqrt (2 + Et) / Real.sqrt ε) *
            (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * E * (L : ℝ) / ((N : ℝ) * η * (1 - η)) := rfl
    _ ≤ (16 * (1 - q) / 1024) * (G * p0 * (N : ℝ) * α)
          + (288 * (1 - q) + 96 * (1 - q)) / 1024 * (G * p0 * (N : ℝ) * α)
          + (32 * (1 - q) / 1024) * (G * p0 * (N : ℝ) * α) := by
        have h3' := h3.trans (mul_le_mul_of_nonneg_right hcoef3 hB)
        have h10' := h10.trans (mul_le_mul_of_nonneg_right hcoef10 hB)
        have h4' := h4.trans (mul_le_mul_of_nonneg_right hcoef4 hB)
        linarith
    _ = (432 * (1 - q) / 1024) * (G * p0 * (N : ℝ) * α) := by ring
    _ ≤ (3 / 5) * (G * p0 * (N : ℝ) * α) := by
        have hcoef : 432 * (1 - q) / 1024 ≤ 3 / 5 := by nlinarith [h1mq]
        exact mul_le_mul_of_nonneg_right hcoef hB

end OffendedVoterModel.Proof
