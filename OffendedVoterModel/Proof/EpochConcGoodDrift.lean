module

public import OffendedVoterModel.Proof.EpochDriftMassSharp
public import OffendedVoterModel.Proof.EpochSixEvent

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-- **Concentration mass bound from the A, D and drift events.** The five-event teleology
is replaced by the three events `(A, DegH, drift)`: the other slots are trivial. -/
theorem epochConcGoodMassBound_of_drift
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD : ℕ → ℝ} {ΔA Δd : ℕ → ℝ} {errA errD errDrift : ℕ → ℝ}
    (hA : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bAOf q ε η γmax γtmax L tA N ω)) ≤ errA N)
    (hD : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ bDOfAll q ε η γmax γtmax L tD N ω)) ≤ errD N)
    (hDrift : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ StoppedEpochDriftControl (ε := ε) (η := η) (γ := γmax) (γt := γtmax)
            q (L N) (ΔA N) (Δd N) ω)) ≤ errDrift N)
    (hδA : ∀ (N k : ℕ), tA N + ΔA N ≤ δA N k)
    (hδd : ∀ (N k : ℕ), tD N + Δd N ≤ δd N k) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errDrift N) := by
  intro k N s0 _hgood _hstop
  let p := OffendedVoterModel.Foundations.Probability.pathPMF
    (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0
  let bA : (Fin (L N + 1) → State N) → Prop := bAOf q ε η γmax γtmax L tA N
  let bD : (Fin (L N + 1) → State N) → Prop := bDOfAll q ε η γmax γtmax L tD N
  let bZ : (Fin (L N + 1) → State N) → Prop :=
    StoppedEpochDriftControl (ε := ε) (η := η) (γ := γmax) (γt := γtmax)
      q (L N) (ΔA N) (Δd N)
  have hmono :
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))))) ≤
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ (bA ω ∧ bD ω ∧ bZ ω))) := by
    apply OffendedVoterModel.Foundations.Probability.massOf_filter_mono_support
    intro ω hω hECG ⟨hAω, hDω, hZω⟩
    exact hECG (hTele_of_stopped_incA_incDegH q hq0 hq1 (L N) ω s0
      (OffendedVoterModel.Foundations.Probability.pathPMF_support_zero
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0 hω)
      hω hZω (hδA N k) (hδd N k)
      (fun _ => True) (fun _ => True) (fun _ => True)
      ⟨hAω, hDω, trivial, trivial, trivial⟩)
  have hsub :
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ (bA ω ∧ bD ω ∧ bZ ω)) ⊆
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω) ∪
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω)) ∪
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω) := by
    intro ω hω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    tauto
  have h1 := OffendedVoterModel.Foundations.Probability.massOf_le_massOf p hsub
  have h2 := OffendedVoterModel.Foundations.Probability.massOf_union_le p
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω) ∪
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω))
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bZ ω))
  have h3 := OffendedVoterModel.Foundations.Probability.massOf_union_le p
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bA ω))
    (Finset.univ.filter (fun ω : Fin (L N + 1) → State N => ¬ bD ω))
  linarith [hmono, h1, h2, h3, hA N s0, hD N s0, hDrift N s0]

end OffendedVoterModel.Proof
