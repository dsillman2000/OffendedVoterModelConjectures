module

public import OffendedVoterModel.Proof.EpochMuPhiCoordTail

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Uniform Duhamel tail bound over all coordinates and prefixes

Combines `mass_duhamel_tail_le` across all `(v, n) : Fin N × Fin (L + 1)` via a union bound.
-/

/-- **Uniform Duhamel bound over all coordinates and prefixes.** -/
theorem mass_duhamel_all_tail_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) {tW : ℝ} (htW : 0 < tW) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        ∃ (v : Fin N) (n : Fin (L + 1)),
          tW ≤ |∑ k : Fin n.1,
            (1 - lambdaRate0 q s0) ^ (n.1 - 1 - k.1) *
              (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
               else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|}
      ≤ (N : ℝ) * ((L : ℝ) + 1) *
          (2 * Real.exp (-(tW ^ 2) /
            (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt)) * tW / 3)))) := by
  let K := stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)
  let I : Finset (Fin N × Fin (L + 1)) := Finset.univ.product Finset.univ
  let S : Fin N → Fin (L + 1) → Finset (Fin (L + 1) → State N) := fun v n =>
    Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
      tW ≤ |∑ k : Fin n.1,
        (1 - lambdaRate0 q s0) ^ (n.1 - 1 - k.1) *
          (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
           else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|)
  have hsub :
      ({ω : Fin (L + 1) → State N |
        ∃ (v : Fin N) (n : Fin (L + 1)),
          tW ≤ |∑ k : Fin n.1,
            (1 - lambdaRate0 q s0) ^ (n.1 - 1 - k.1) *
              (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
               else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|} :
        Finset (Fin (L + 1) → State N))
      ⊆ I.biUnion (fun p => S p.1 p.2) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rcases hω with ⟨v, n, hvn⟩
    rw [Finset.mem_biUnion]
    refine ⟨(v, n), Finset.mem_product.mpr ⟨Finset.mem_univ v, Finset.mem_univ n⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hvn⟩
  have hterm : ∀ p ∈ I,
      OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0) (S p.1 p.2) ≤
        2 * Real.exp (-(tW ^ 2) /
          (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
            (64 * (1 + γt)) * tW / 3))) := by
    intro p _
    have hn : p.2.1 ≤ L := Nat.lt_succ_iff.mp p.2.2
    exact mass_duhamel_tail_le hF hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig
      s0 p.1 p.2.1 hn htW
  calc
    OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0)
        {ω : Fin (L + 1) → State N |
          ∃ (v : Fin N) (n : Fin (L + 1)),
            tW ≤ |∑ k : Fin n.1,
              (1 - lambdaRate0 q s0) ^ (n.1 - 1 - k.1) *
                (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
                 else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|}
      ≤ OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0)
          (I.biUnion (fun p => S p.1 p.2)) :=
        OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub
    _ ≤ ∑ p ∈ I,
          OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0) (S p.1 p.2) :=
        massOf_biUnion_le _ _ _
    _ ≤ ∑ _p ∈ I,
          (2 * Real.exp (-(tW ^ 2) /
            (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt)) * tW / 3)))) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) * ((L : ℝ) + 1) *
          (2 * Real.exp (-(tW ^ 2) /
            (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt)) * tW / 3)))) := by
        simp [I, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]

end OffendedVoterModel.Proof
