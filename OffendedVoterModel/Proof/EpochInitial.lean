module

public import OffendedVoterModel.Proof.EpochInduction

open scoped BigOperators Matrix Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# Initial-state verification for the multi-epoch bootstrap

This file verifies that the balanced complete-graph initial state `State.balancedInit N`
satisfies the good-graph invariant `GoodGraph N γ γt`.
-/

private theorem edgeDensity_balancedInit {N : ℕ} (hN : 2 ≤ N) :
    edgeDensity N (State.balancedInit N) = 1 := by
  unfold edgeDensity State.balancedInit
  rw [State.completeEdges_card]
  have hpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  exact div_self (ne_of_gt hpos)

private theorem adjMatrix_balancedInit_sub_ones (N : ℕ) :
    adjMatrix (State.balancedInit N) - (1 : ℝ) • (Matrix.of fun _ _ => (1 : ℝ)) =
      -(1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [adjMatrix, State.balancedInit, State.completeEdges]
  · simp [adjMatrix, State.balancedInit, State.completeEdges, h]

/-- The balanced complete-graph start is a good graph, provided `γt ≥ 0` and `γ ≥ 1/N`. -/
theorem goodGraph_balancedInit {N : ℕ} {γ γt : ℝ} (hN : 2 ≤ N)
    (hγt : 0 ≤ γt) (hγ : 1 ≤ γ * (N : ℝ)) :
    GoodGraph N γ γt (State.balancedInit N) := by
  have hp : edgeDensity N (State.balancedInit N) = 1 := edgeDensity_balancedInit hN
  unfold GoodGraph
  rw [hp]
  constructor
  · intro v
    have hnf : (State.balancedInit N).toSimpleGraph.neighborFinset v = Finset.univ.erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp [State.toSimpleGraph, State.balancedInit, State.completeEdges, ne_comm]
    have hdeg : (State.balancedInit N).toSimpleGraph.degree v = N - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    rw [hdeg, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, one_mul, sub_self, abs_zero]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  · rw [adjMatrix_balancedInit_sub_ones]
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    rw [norm_neg, norm_one]
    linarith

/-- The balanced complete-graph start is outside the bootstrap stopping region. The
near-boundary hypothesis is `η * N < (N - 1)/2`, which is exactly what `zMin ≥ (N-1)/2`
supports for both parities of `N`. -/
theorem not_bootstrapStop_balancedInit {N : ℕ} {q ε η γ γt : ℝ} (hN : 2 ≤ N)
    (hε : ε < 1) (hη : η * (N : ℝ) < ((N : ℝ) - 1) / 2)
    (hγt : 0 ≤ γt) (hγ : 1 ≤ γ * (N : ℝ)) :
    ¬ bootstrapStop q ε η γ γt N (State.balancedInit N) := by
  unfold bootstrapStop
  push Not
  refine ⟨?_, ?_, ?_, goodGraph_balancedInit hN hγt hγ⟩
  · -- ¬ IsAbsorbed
    intro habs
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨N - 1, by omega⟩
    have hij : i ≠ j := by
      intro h
      have := congrArg Fin.val h
      dsimp [i, j] at this
      omega
    have he : s(i, j) ∈ (State.balancedInit N).edges := by
      simp [State.balancedInit, State.completeEdges, hij]
    have hdisc : (State.balancedInit N).isDiscordant s(i, j) = true := by
      rw [State.isDiscordant_mk]
      have hi : i ∈ (State.balancedInit N).ones := by
        simp [State.balancedInit, i]
        omega
      have hj : j ∉ (State.balancedInit N).ones := by
        simp [State.balancedInit, j]
        omega
      simp [hi, hj]
    have hmem : s(i, j) ∈ (State.balancedInit N).discordantEdges := by
      simp [State.discordantEdges, he, hdisc]
    rw [State.IsAbsorbed] at habs
    rw [habs] at hmem
    exact Finset.notMem_empty _ hmem
  · -- ¬ Sparse
    unfold Sparse
    push Not
    have hcard : ((State.balancedInit N).edges.card : ℝ) = (Nat.choose N 2 : ℝ) := by
      simp [State.balancedInit, State.completeEdges_card]
    have hpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hN
    rw [hcard]
    nlinarith
  · -- ¬ NearBoundary
    unfold NearBoundary
    push Not
    have hz : (State.balancedInit N).zMin = N / 2 := by
      have hc : (State.balancedInit N).zCount = N / 2 := State.balancedInit_zCount N
      unfold State.zMin
      unfold State.zCount at hc
      rw [hc]
      exact Nat.min_eq_left (by omega)
    rw [hz]
    have hdiv : ((N : ℝ) - 1) / 2 ≤ ((N / 2 : ℕ) : ℝ) := by
      have hnat : N - 1 ≤ 2 * (N / 2) := by omega
      have hreal : ((N - 1 : ℕ) : ℝ) ≤ (2 * (N / 2) : ℕ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hreal
      linarith
    linarith

end OffendedVoterModel.Proof
