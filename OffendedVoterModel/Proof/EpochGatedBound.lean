module

public import OffendedVoterModel.Proof.EpochGatedDrift
public import OffendedVoterModel.Proof.EpochStopped

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# The gated edge-bias estimate (paper Lemma B.2)

The epoch Gronwall closes once the per-epoch drift is a small fraction of `N`
(`EpochGatedDrift.geometric_schedule_gronwall`). The estimate that supplies that fraction
is **probabilistic**, not path-uniform: the support of the stopped kernel contains every
adversarial sequence of outcomes, and such a sequence can keep the discordant adjacency
concentrated for `Ω(L)` steps, giving drift `Ω(L)`. The crude path-uniform estimate is
`O(L/(εN))`, which is too large by a constant factor at the scale
`γ p N/(4(K+1))` needed by the Gronwall. Lemma B.2 is therefore stated as a mass bound on
the exceptional event; a path-uniform version at the required scale is not established.
-/

/-- The gated edge-bias event: the epoch drift is at most `N/(C(K+1))` in operator norm. -/
@[expose] def GatedDriftEvent {N : ℕ} (q : ℝ) (ε η γ γt : ℝ) (L K : ℕ) (C : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  ‖∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (discAdjMatrix (ω n.castSucc) -
          (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
            onesMatrix N)‖ ≤ (N : ℝ) / (C * ((K : ℝ) + 1))

/-- **Probabilistic gated edge-bias estimate (paper Lemma B.2).** From a good, non-stopped
start, the stopped path distribution puts mass at most `errDrift N` on paths whose epoch
drift exceeds the gated scale. This is the form needed by the epoch assembly; the crude
path-uniform estimate is insufficient at this scale. -/
@[expose] def GatedEpochDriftMassBound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε η γ γt : ℝ) (γs γts : ℕ → ℕ → ℝ) (K L : ℕ → ℕ) (C : ℝ)
    (errDrift : ℕ → ℝ) : Prop :=
  ∀ (k N : ℕ) (s0 : State N),
    GoodGraph N (γs N k) (γts N k) s0 →
    ¬ bootstrapStop q ε η γ γt N s0 →
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ GatedDriftEvent (N := N) q ε η γ γt (L N) (K N) C ω)) ≤ errDrift N

end OffendedVoterModel.Proof
