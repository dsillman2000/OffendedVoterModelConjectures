module

public import OffendedVoterModel.Proof.SpinDrift

open scoped BigOperators Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

theorem l2_opNorm_le_frobenius {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖M‖ ≤ Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) (fun j => x j)

/-- The spectral (l2 operator) norm is at most the entrywise absolute sum. -/
theorem l2_opNorm_le_sum_abs {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖M‖ ≤ ∑ i, ∑ j, |M i j| := by
  refine (l2_opNorm_le_frobenius M).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have hle : ∀ i j : Fin N, |M i j| ≤ ∑ i', ∑ j', |M i' j'| := fun i j =>
    (Finset.single_le_sum (fun j' _ => abs_nonneg (M i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (M i' j'))
        (Finset.mem_univ i))
  calc
    ∑ i, ∑ j, (M i j) ^ 2 = ∑ i, ∑ j, |M i j| * |M i j| := by
      simp_rw [sq, abs_mul_abs_self]
    _ ≤ ∑ i, ∑ j, |M i j| * (∑ i', ∑ j', |M i' j'|) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (hle i j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |M i j|) ^ 2 := by
      simp_rw [← Finset.sum_mul, sq]

/-- The spectral norm of the 0/1 adjacency matrix is at most the vertex count. -/
theorem l2_opNorm_adjMatrix_le {N : ℕ} (s : State N) :
    ‖adjMatrix s‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius (adjMatrix s)).trans ?_
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  calc
    ∑ i : Fin N, ∑ j : Fin N, (adjMatrix s i j) ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          unfold adjMatrix
          split_ifs <;> norm_num
    _ = (N : ℝ) ^ 2 := by
          simp [sq]

/-- The spectral norm of the discordant-edge adjacency matrix is at most `2|D|`. -/
theorem l2_opNorm_discAdjMatrix_le {N : ℕ} (s : State N) :
    ‖discAdjMatrix s‖ ≤ 2 * (s.discordantEdges.card : ℝ) := by
  refine (l2_opNorm_le_sum_abs (discAdjMatrix s)).trans ?_
  have hentry : ∀ i j : Fin N,
      |discAdjMatrix s i j| = ∑ e ∈ s.discordantEdges, if s(i, j) = e then (1 : ℝ) else 0 := by
    intro i j
    unfold discAdjMatrix
    rw [Finset.sum_ite_eq]
    split_ifs <;> norm_num
  simp_rw [hentry]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hedge : ∀ e : Sym2 (Fin N),
      ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) ≤ 2 := by
    refine Sym2.ind fun a b => ?_
    calc
      ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = s(a, b) then (1 : ℝ) else 0)
          ≤ ∑ i : Fin N, ∑ j : Fin N,
              ((if i = a ∧ j = b then (1 : ℝ) else 0) +
               (if i = b ∧ j = a then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            by_cases h1 : i = a ∧ j = b <;> by_cases h2 : i = b ∧ j = a <;>
              simp [h1, h2] <;> positivity
      _ = (∑ i : Fin N, ∑ j : Fin N, if i = a ∧ j = b then (1 : ℝ) else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if i = b ∧ j = a then (1 : ℝ) else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 2 := by
            simp [ite_and]
            norm_num
  calc
    ∑ e ∈ s.discordantEdges, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)
        ≤ ∑ _e ∈ s.discordantEdges, (2 : ℝ) :=
          Finset.sum_le_sum fun e _ => hedge e
    _ = 2 * (s.discordantEdges.card : ℝ) := by
          simp [mul_comm]

end OffendedVoterModel.Proof
