module

public import OffendedVoterModel.Proof.EpochStructure
public import OffendedVoterModel.Proof.EpochSharp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-- **Discordant adjacency as a spin conjugation.** With `S = diagonal (spinVec s)`,
`A_D = (A − S A S)/2`. -/
theorem discAdjMatrix_eq_half_sub_conj {N : ℕ} (s : State N) :
    discAdjMatrix s =
      (1 / 2 : ℝ) • (adjMatrix s -
        Matrix.diagonal (spinVec s) * adjMatrix s * Matrix.diagonal (spinVec s)) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul]
  unfold adjMatrix discAdjMatrix spinVec
  by_cases he : s(i, j) ∈ s.edges
  · have hdisc : s(i, j) ∈ s.discordantEdges ↔ s.isDiscordant s(i, j) := by
      simp [State.discordantEdges, he]
    simp only [he, ite_true, hdisc, State.isDiscordant_mk]
    by_cases hi : i ∈ s.ones <;> by_cases hj : j ∈ s.ones <;> simp [hi, hj] <;> norm_num
  · have hnd : s(i, j) ∉ s.discordantEdges := by
      simp [State.discordantEdges, he]
    simp [he, hnd]

/-- **Linear-response form of the discordant degree.** The discordant degree of `v` is
`p (N − 1)/2 − (p/2)(σᵥ μ N + μ σᵥ (N−1) ... )`-free statement: the row sum of the
discordant adjacency equals `(row sum of A − σ_v · (A σ)_v)/2`. -/
theorem discRowSum_eq_half {N : ℕ} (s : State N) (v : Fin N) :
    discRowSum s v =
      ((∑ j : Fin N, adjMatrix s v j) -
        spinVec s v * (∑ j : Fin N, spinVec s j * adjMatrix s v j)) / 2 := by
  unfold discRowSum
  rw [discAdjMatrix_eq_half_sub_conj]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum :
      (∑ j : Fin N, spinVec s v * adjMatrix s v j * spinVec s j) =
        spinVec s v * ∑ j : Fin N, spinVec s j * adjMatrix s v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  ring

end OffendedVoterModel.Proof
