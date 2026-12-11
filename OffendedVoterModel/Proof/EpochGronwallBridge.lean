module

public import OffendedVoterModel.Proof.EpochConcGoodDrift
public import OffendedVoterModel.Proof.EpochDeterministic

open scoped BigOperators Matrix Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# Operator Gronwall bridge

Turns `EpochConcGood`, `EpochReachable`, and the density floor `ε ≤ edgeDensity N s'`
into the Gronwall inequalities needed by `endpoint_goodGraph_of_epochConcGood`, using the
actual relative density drop `α = L / (ε C(N,2))`.
-/

/-- **Generalized gated Gronwall step.** For any relative density drop `t ≥ 0` and drift
budget `δ ≤ γ p0 N t`, the next good-graph constant `γ(1+t)^2` absorbs the drift. -/
theorem gated_gronwall_step_gen {p0 p' γ N t δ : ℝ}
    (hγ : 0 ≤ γ) (hN : 0 < N) (ht : 0 ≤ t)
    (hdrop : p0 ≤ p' * (1 + t))
    (hδ : δ ≤ γ * p0 * N * t) :
    γ * p0 * N + δ ≤ (γ * (1 + t) ^ 2) * p' * N := by
  have h1 : γ * p0 * N + δ ≤ γ * p0 * N * (1 + t) := by linarith
  have h2 : γ * p0 * N * (1 + t) ≤ γ * (p' * (1 + t)) * N * (1 + t) := by
    have hcoef : 0 ≤ γ * N * (1 + t) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdrop hcoef
    linarith
  have h3 : γ * (p' * (1 + t)) * N * (1 + t) = (γ * (1 + t) ^ 2) * p' * N := by ring
  linarith

/-- **Operator Gronwall bridge.** On an epoch from `s0` to `s'`, if `s'` stays above the
density floor `ε`, the density drop is at most `α = L/(ε C)`, and the drift budgets
`δA, δd` fit inside `γ p0 N α`, `γt p0 N α`, then the `EpochConcGood` endpoint
perturbation is absorbed by `γ(1+α)^2`, `γt(1+α)^2`. -/
theorem epochGronwallStep_gen {N L : ℕ} {γ γt ε δA δd : ℝ} {s0 s' : State N}
    (hN : 2 ≤ N) (hε : 0 < ε) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hgood : GoodGraph N γ γt s0)
    (hreach : EpochReachable L s0 s')
    (hεp : ε ≤ edgeDensity N s')
    (hconc : EpochConcGood δA δd s0 s')
    (hδA : δA + edgeDensity N s0 * ((L : ℝ) / (ε * (Nat.choose N 2 : ℝ))) ≤
      γ * edgeDensity N s0 * (N : ℝ) * ((L : ℝ) / (ε * (Nat.choose N 2 : ℝ))))
    (hδd : δd ≤
      γt * edgeDensity N s0 * (N : ℝ) * ((L : ℝ) / (ε * (Nat.choose N 2 : ℝ)))) :
    γ * edgeDensity N s0 * (N : ℝ) + δA ≤
        γ * (1 + (L : ℝ) / (ε * (Nat.choose N 2 : ℝ))) ^ 2 *
          edgeDensity N s' * (N : ℝ) ∧
      γt * edgeDensity N s0 * (N : ℝ) + δd ≤
        γt * (1 + (L : ℝ) / (ε * (Nat.choose N 2 : ℝ))) ^ 2 *
          edgeDensity N s' * (N : ℝ) := by
  have _ := hgood
  have _ := hconc
  set C : ℝ := (Nat.choose N 2 : ℝ)
  set α : ℝ := (L : ℝ) / (ε * C)
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
  have hα : 0 ≤ α := by
    dsimp [α]
    positivity
  have hdrop : edgeDensity N s0 ≤ edgeDensity N s' * (1 + α) := by
    have hcard : (s0.edges.card : ℝ) ≤ (s'.edges.card : ℝ) + (L : ℝ) := by
      exact_mod_cast hreach
    have hdiv : edgeDensity N s0 ≤ edgeDensity N s' + (L : ℝ) / C := by
      simp only [edgeDensity, C]
      rw [← add_div]
      exact div_le_div_of_nonneg_right hcard hCpos.le
    have hstep : (L : ℝ) / C ≤ edgeDensity N s' * α := by
      have h1 : (L : ℝ) / C = ε * α := by
        dsimp [α]
        field_simp [hε.ne', hCpos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right hεp hα
    linarith
  have hp0 : 0 ≤ edgeDensity N s0 := by
    simp only [edgeDensity]
    positivity
  have hδA' : δA ≤ γ * edgeDensity N s0 * (N : ℝ) * α := by
    have hnonneg : 0 ≤ edgeDensity N s0 * α := mul_nonneg hp0 hα
    linarith [hδA]
  exact ⟨gated_gronwall_step_gen hγ0 hNpos hα hdrop hδA',
    gated_gronwall_step_gen hγt0 hNpos hα hdrop hδd⟩

end OffendedVoterModel.Proof
