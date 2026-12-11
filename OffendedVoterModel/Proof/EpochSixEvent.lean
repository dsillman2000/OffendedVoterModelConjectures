module

public import OffendedVoterModel.Proof.EpochMartingales
public import OffendedVoterModel.Proof.EpochGatedBound
public import OffendedVoterModel.Proof.EpochStopped

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-- **Six-event epoch concentration mass bound.** The five Freedman events together with
the gated edge-bias event: if failure of `EpochConcGood` forces one of the six events to
fail, and the six-fold failure has mass at most `errConc N` from every good, non-stopped
start, then `EpochConcGoodMassBound` holds with the same `errConc`. -/
theorem epochConcGoodMassBound_of_six {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γmax γtmax : ℝ} {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ}
    {L : ℕ → ℕ} {errConc : ℕ → ℝ}
    (bA bD bP bM bR bZ : ∀ N, (Fin (L N + 1) → State N) → Prop)
    (hTele : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))) →
        ¬ (bA N ω ∧ bD N ω ∧ bP N ω ∧ bM N ω ∧ bR N ω ∧ bZ N ω))
    (hMass : ∀ (k N : ℕ) (s0 : State N),
      GoodGraph N (γs N k) (γts N k) s0 →
      ¬ bootstrapStop q ε η γmax γtmax N s0 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ (bA N ω ∧ bD N ω ∧ bP N ω ∧ bM N ω ∧ bR N ω ∧ bZ N ω))) ≤ errConc N) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L errConc := by
  intro k N s0 hgood hstop
  have hsub : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N)))) ⊆
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ (bA N ω ∧ bD N ω ∧ bP N ω ∧ bM N ω ∧ bR N ω ∧ bZ N ω)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hTele k N s0 ω hω
  exact le_trans (OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub) (hMass k N s0 hgood hstop)

end OffendedVoterModel.Proof
