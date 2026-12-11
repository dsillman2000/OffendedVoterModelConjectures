module

public import OffendedVoterModel.Proof.EpochScheduleAbs
public import OffendedVoterModel.Proof.EpochScheduleEnvelope

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000

public section

namespace OffendedVoterModel.Proof

/-- **`hδd` eventual lemma.** The `D` drift tolerance is eventually inside the Gronwall
budget `γs(k) p0 N α`. -/
theorem eventually_deltaD_le_budget {q ε η εg γ0 : ℝ} {γs γts : ℕ → ℕ → ℝ}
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
      scheduleT ε η N + schedDeltaD q ε η (γs N (k + 1)) (γts N (k + 1)) (L N) N
          (schedTMuC q ε η L N) (schedTW q (1 / 4) N) ≤
        γts N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
  obtain ⟨C, hC0, hAbs⟩ := eventually_schedAbsD_le_three_eighths hq0 hq1 hε0 hη0 hη1 hL_le
  have hSmall := eventually_three_eighths_le_sqrt (C := C)
    (c := (2 / 5) * (γ0 * ε / (2 * εg))) (by positivity)
  filter_upwards [hAbs, hSmall, hL_le, hL_ge, Filter.eventually_ge_atTop 2]
    with N hAbsN hSmallN hL hLge hN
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
  have hα : (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)) =
      (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)) := rfl
  have hE14 : γs N (k + 1) ≤ 1 / 4 := hEk14
  have hEt14 : γts N (k + 1) ≤ 1 / 4 := by rw [hγts_eq]; exact hE14
  have hEt0 : 0 ≤ γts N (k + 1) := by rw [hγts_eq]; exact hγs_nonneg N (k + 1)
  have hEtE : γts N (k + 1) = γs N (k + 1) := hγts_eq N (k + 1)
  have hprop := schedPropD_le_budget (q := q) (ε := ε) (η := η) (εg := εg)
    (E := γs N (k + 1)) (Et := γts N (k + 1)) (G := γs N k)
    (α := (L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) (C := (Nat.choose N 2 : ℝ))
    (p0 := edgeDensity N s0) (L := L N) (N := N)
    hq0 hq1 hε0 hη0 hη1 hεg0 hεgle hε1 hN0 rfl hCpos hCle hεp
    (hγs_nonneg N k) (by positivity) hα2N hγs_recN hEtE hE14
  have habs := hAbsN (γts N (k + 1)) hEt0 hEt14
  have hbud := budget_ge_sqrt_pointwise (γ0 := γ0) (ε := ε) (εg := εg)
    (p0 := edgeDensity N s0) (γs := γs) (L := L) (N := N) (k := k)
    hγ0 hε0 hεg0 (hγ0_le N k) hεp hN hLge
  have hsplit := schedDeltaD_eq_prop_add_abs q ε η (γs N (k + 1)) (γts N (k + 1))
    (L N) N (schedTMuC q ε η L N) (schedTW q (1 / 4) N)
    (ne_of_gt hq0) (ne_of_gt hη0) (ne_of_gt (by linarith : 0 < 1 - η)) (ne_of_gt hε0)
    (ne_of_gt hN0)
  have hsmall : C * (N : ℝ) ^ (3 / 8 : ℝ) ≤
      (2 / 5) * (γts N k * edgeDensity N s0 * (N : ℝ) *
        ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by
    have h1 : C * (N : ℝ) ^ (3 / 8 : ℝ) ≤
        (2 / 5) * (γ0 * ε / (2 * εg)) * Real.sqrt (N : ℝ) := hSmallN
    have h2 : (2 / 5) * (γ0 * ε / (2 * εg)) * Real.sqrt (N : ℝ) ≤
        (2 / 5) * (γts N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by
      have heq : (2 / 5) * (γ0 * ε / (2 * εg)) * Real.sqrt (N : ℝ) =
          (2 / 5) * (γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg)) := by ring_nf
      rw [heq]
      have hb : γ0 * ε * Real.sqrt (N : ℝ) / (2 * εg) ≤
          γts N k * edgeDensity N s0 * (N : ℝ) *
            ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
        rw [hγts_eq N k]
        exact hbud
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
    linarith
  calc scheduleT ε η N + schedDeltaD q ε η (γs N (k + 1)) (γts N (k + 1)) (L N) N
        (schedTMuC q ε η L N) (schedTW q (1 / 4) N)
      = scheduleT ε η N + (schedPropD q ε η (γs N (k + 1)) (γts N (k + 1)) (L N) N
          + schedAbsD q ε η 0 (γts N (k + 1)) (L N) N (schedTMuC q ε η L N)
              (schedTW q (1 / 4) N)) := by
        rw [hsplit]
        rfl
    _ ≤ C * (N : ℝ) ^ (3 / 8 : ℝ) +
          (3 / 5) * (γs N k * edgeDensity N s0 * (N : ℝ) *
            ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by linarith [hprop, habs]
    _ ≤ (2 / 5) * (γts N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) +
        (3 / 5) * (γs N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ)))) := by linarith [hsmall]
    _ = γts N k * edgeDensity N s0 * (N : ℝ) *
          ((L N : ℝ) / (εg * (Nat.choose N 2 : ℝ))) := by
        rw [hγts_eq N k]; ring


end OffendedVoterModel.Proof
