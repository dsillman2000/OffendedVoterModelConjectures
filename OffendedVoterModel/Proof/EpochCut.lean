module

public import OffendedVoterModel.Proof.EpochBootstrap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open OffendedVoterModel.Foundations.FinGraph

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Cut lower bounds for good graphs (Part B, deterministic core)

This file proves the deterministic graph-theoretic input consumed by the epoch
bootstrap: a graph satisfying the `GoodGraph` invariant at density at least `ε` is
connected, and every cut with small side `S` has at least `(ε/8) N |S|` surviving
edges.

The proof uses two inputs from `GoodGraph`:

* the degree-regularity bound, which lower-bounds `∑_{v ∈ S} deg(v)`;
* the spectral bound `‖A - pJ‖ ≤ γ p N`, which upper-bounds the internal-edge
  quadratic form `1_Sᵀ (A - pJ) 1_S`.

The cut count is bridged to the matrix expression by
`OffendedVoterModel.Foundations.FinGraph.card_cutEdges_eq_sum_neighborFinset`.
-/

/-- The `0/1` indicator vector of a finite set. -/
noncomputable def ind {N : ℕ} (S : Finset (Fin N)) : Fin N → ℝ :=
  fun i => if i ∈ S then 1 else 0

theorem ind_compl {N : ℕ} (S : Finset (Fin N)) :
    ind Sᶜ = ind (Finset.univ : Finset (Fin N)) - ind S := by
  ext i
  by_cases hi : i ∈ S <;> simp [ind, hi]

theorem ind_univ {N : ℕ} :
    ind (Finset.univ : Finset (Fin N)) = fun _ => (1 : ℝ) := by
  ext i
  simp [ind]

theorem ind_sq_sum {N : ℕ} (S : Finset (Fin N)) :
    ∑ i, ind S i ^ 2 = (S.card : ℝ) := by
  have h : ∀ i, ind S i ^ 2 = ind S i := by
    intro i
    by_cases hi : i ∈ S <;> simp [ind, hi]
  simp_rw [h]
  simp only [ind]
  rw [Finset.sum_boole]
  simp

/-- The `0/1` adjacency matrix of `adjMatrix` is mathlib's `SimpleGraph.adjMatrix`. -/
theorem adjMatrix_eq_toSimpleGraph_adjMatrix {N : ℕ} (s : State N) :
    adjMatrix s = s.toSimpleGraph.adjMatrix ℝ := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  rfl

/-- The cut edges of a state, counted by the neighbours of `S` outside `S`. -/
theorem State.card_cutEdges_eq_sum_neighborFinset {N : ℕ} (s : State N) (S : Finset (Fin N)) :
    (s.cutEdges S).card =
      ∑ v ∈ S, (s.toSimpleGraph.neighborFinset v \ S).card :=
  OffendedVoterModel.Foundations.FinGraph.card_cutEdges_eq_sum_neighborFinset s.toSimpleGraph S

/-- Weighted sum against an indicator: `∑ i, 1_S(i) f(i) = ∑ i ∈ S, f i`. -/
theorem sum_ind_mul {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ i, ind S i * f i = ∑ i ∈ S, f i := by
  have h : ∀ i, ind S i * f i = if i ∈ S then f i else 0 := by
    intro i
    by_cases hi : i ∈ S <;> simp [ind, hi]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp

/-- The cut count as a matrix expression: `1_Sᵀ A 1_{Sᶜ}`. -/
theorem cut_card_eq_dotProduct {N : ℕ} (s : State N) (S : Finset (Fin N)) :
    ((s.cutEdges S).card : ℝ) = ind S ⬝ᵥ (adjMatrix s *ᵥ ind Sᶜ) := by
  classical
  rw [adjMatrix_eq_toSimpleGraph_adjMatrix, SimpleGraph.dotProduct_mulVec_adjMatrix]
  rw [show ((s.cutEdges S).card : ℝ) =
      ∑ v ∈ S, ((s.toSimpleGraph.neighborFinset v \ S).card : ℝ) by
    rw [State.card_cutEdges_eq_sum_neighborFinset]
    push_cast
    rfl]
  have hinner : ∀ i, (∑ j, if s.toSimpleGraph.Adj i j then ind S i * ind Sᶜ j else 0) =
      ind S i * ∑ j ∈ Sᶜ, (if s.toSimpleGraph.Adj i j then (1 : ℝ) else 0) := by
    intro i
    calc ∑ j, (if s.toSimpleGraph.Adj i j then ind S i * ind Sᶜ j else 0)
        = ∑ j, (if j ∈ Sᶜ then
            (if s.toSimpleGraph.Adj i j then ind S i * 1 else 0) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ Sᶜ <;>
            by_cases hadj : s.toSimpleGraph.Adj i j <;> simp [ind, hj, hadj]
      _ = ∑ j ∈ Sᶜ, (if s.toSimpleGraph.Adj i j then ind S i * 1 else 0) := by
          rw [← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ j ∈ Sᶜ, ind S i * (if s.toSimpleGraph.Adj i j then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hadj : s.toSimpleGraph.Adj i j <;> simp [hadj]
      _ = ind S i * ∑ j ∈ Sᶜ, (if s.toSimpleGraph.Adj i j then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
  simp_rw [hinner]
  rw [sum_ind_mul]
  apply Finset.sum_congr rfl
  intro v _
  have hset : s.toSimpleGraph.neighborFinset v \ S =
      Sᶜ.filter (fun j => s.toSimpleGraph.Adj v j) := by
    ext j
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [Finset.sum_boole, hset]

/-- The adjacency matrix applied to the all-ones vector gives the degree vector. -/
theorem adjMatrix_mulVec_ind_univ {N : ℕ} (s : State N) :
    adjMatrix s *ᵥ ind (Finset.univ : Finset (Fin N)) =
      fun i => (s.toSimpleGraph.degree i : ℝ) := by
  rw [ind_univ, adjMatrix_eq_toSimpleGraph_adjMatrix]
  ext i
  simp

/-- The all-ones matrix applied to the indicator of `S` is the constant `|S|`. -/
theorem J_mulVec_ind {N : ℕ} (S : Finset (Fin N)) :
    (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin N) (Fin N) ℝ) *ᵥ ind S =
      fun _ => (S.card : ℝ) := by
  ext i
  simp only [mulVec, dotProduct, ind, Matrix.of_apply, one_mul]
  rw [Finset.sum_boole]
  simp

/-- The dot product of `1_S` with the degree vector is the degree sum over `S`. -/
theorem dotProduct_ind_adjMatrix_ind_univ {N : ℕ} (s : State N) (S : Finset (Fin N)) :
    ind S ⬝ᵥ (adjMatrix s *ᵥ ind (Finset.univ : Finset (Fin N))) =
      ∑ i ∈ S, (s.toSimpleGraph.degree i : ℝ) := by
  rw [adjMatrix_mulVec_ind_univ]
  simp only [dotProduct]
  rw [sum_ind_mul]

/-- The quadratic form bound for the spectral-norm error matrix. -/
theorem abs_dotProduct_mulVec_self_le {N : ℕ} (E : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖ * ∑ i, x i ^ 2 := by
  let ex : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm x
  have hex : ex.ofLp = x := rfl
  have hxnorm : ‖ex‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [hex, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))]
  have hmv : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (E *ᵥ x)‖ ≤ ‖E‖ * ‖ex‖ := by
    have h := E.l2_opNorm_mulVec ex
    simpa [hex] using h
  have hinner : x ⬝ᵥ (E *ᵥ x) =
      inner ℝ ex ((EuclideanSpace.equiv (Fin N) ℝ).symm (E *ᵥ x)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [hex]
    exact (dotProduct_comm _ _).symm
  calc |x ⬝ᵥ (E *ᵥ x)|
      = ‖inner ℝ ex ((EuclideanSpace.equiv (Fin N) ℝ).symm (E *ᵥ x))‖ := by
        rw [hinner, Real.norm_eq_abs]
    _ ≤ ‖ex‖ * ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (E *ᵥ x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖ex‖ * (‖E‖ * ‖ex‖) := by gcongr
    _ = ‖E‖ * ‖ex‖ ^ 2 := by ring
    _ = ‖E‖ * ∑ i, x i ^ 2 := by rw [hxnorm]

/-- **Good-graph cut bound.** If `s` is good at density at least `ε`, then every set
`S` with `|S| ≤ N/2` has at least `(ε/8) N |S|` cut edges. -/
theorem cut_card_ge_of_goodGraph {N : ℕ} {γ γt ε : ℝ} {s : State N} {S : Finset (Fin N)}
    (hgood : GoodGraph N γ γt s) (hε : ε ≤ edgeDensity N s)
    (hγ : γ + γt ≤ 1 / 4) (hN : 8 ≤ N) (hS : 2 * (S.card : ℝ) ≤ N) :
    ε / 8 * N * S.card ≤ ((s.cutEdges S).card : ℝ) := by
  classical
  set p : ℝ := edgeDensity N s with hp
  set A : Matrix (Fin N) (Fin N) ℝ := adjMatrix s with hA
  set J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => (1 : ℝ) with hJ
  set E : Matrix (Fin N) (Fin N) ℝ := A - p • J with hE
  have hgood' : (∀ v : Fin N,
      |(s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)| ≤
        γt * edgeDensity N s * N) ∧
      ‖adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))‖ ≤
        γ * edgeDensity N s * N := hgood
  have hgood_deg : ∀ i, |(s.toSimpleGraph.degree i : ℝ) - p * ((N : ℝ) - 1)| ≤ γt * p * N := by
    intro i
    simpa [← hp] using hgood'.1 i
  have hgood_op : ‖E‖ ≤ γ * p * N := by
    simpa [hE, hA, hJ, ← hp] using hgood'.2
  have hcut : ((s.cutEdges S).card : ℝ) = ind S ⬝ᵥ (A *ᵥ ind Sᶜ) := by
    simpa [hA] using cut_card_eq_dotProduct s S
  have hsplit : ind S ⬝ᵥ (A *ᵥ ind Sᶜ) =
      ind S ⬝ᵥ (A *ᵥ ind (Finset.univ : Finset (Fin N))) -
        ind S ⬝ᵥ (A *ᵥ ind S) := by
    rw [ind_compl, mulVec_sub, dotProduct_sub]
  have hdeg : ind S ⬝ᵥ (A *ᵥ ind (Finset.univ : Finset (Fin N))) =
      ∑ i ∈ S, (s.toSimpleGraph.degree i : ℝ) := by
    simpa [hA] using dotProduct_ind_adjMatrix_ind_univ s S
  have hA_split : A = E + p • J := by
    rw [hE]
    abel
  have hconst : ind S ⬝ᵥ (fun _ => (S.card : ℝ)) = (S.card : ℝ) ^ 2 := by
    simp only [dotProduct]
    rw [sum_ind_mul]
    simp [pow_two]
  have hquad : ind S ⬝ᵥ (A *ᵥ ind S) =
      p * (S.card : ℝ) ^ 2 + ind S ⬝ᵥ (E *ᵥ ind S) := by
    rw [hA_split, Matrix.add_mulVec, Matrix.smul_mulVec, J_mulVec_ind]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hconst]
    ring
  have hdeg_lower : (S.card : ℝ) * (p * ((N : ℝ) - 1) - γt * p * N) ≤
      ∑ i ∈ S, (s.toSimpleGraph.degree i : ℝ) := by
    have hconst' : (S.card : ℝ) * (p * ((N : ℝ) - 1) - γt * p * N) =
        ∑ _i ∈ S, (p * ((N : ℝ) - 1) - γt * p * N) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst']
    apply Finset.sum_le_sum
    intro i _
    have h := hgood_deg i
    rw [abs_le] at h
    linarith [h.1]
  have hquad_upper : ind S ⬝ᵥ (E *ᵥ ind S) ≤ γ * p * N * S.card := by
    have h := abs_dotProduct_mulVec_self_le E (ind S)
    have hsq := ind_sq_sum S
    have hle : |ind S ⬝ᵥ (E *ᵥ ind S)| ≤ γ * p * N * S.card := by
      calc |ind S ⬝ᵥ (E *ᵥ ind S)| ≤ ‖E‖ * ∑ i, ind S i ^ 2 := h
        _ = ‖E‖ * S.card := by rw [hsq]
        _ ≤ γ * p * N * S.card := by
            exact mul_le_mul_of_nonneg_right hgood_op (Nat.cast_nonneg _)
    exact (abs_le.mp hle).2
  have hmain : (S.card : ℝ) * p * ((N : ℝ) - 1 - S.card - (γt + γ) * N) ≤
      ((s.cutEdges S).card : ℝ) := by
    have h1 : (S.card : ℝ) * p * ((N : ℝ) - 1 - S.card - (γt + γ) * N) =
        (S.card : ℝ) * (p * ((N : ℝ) - 1) - γt * p * N) -
          p * (S.card : ℝ) ^ 2 - γ * p * N * S.card := by ring
    rw [hcut, hsplit, hdeg, hquad, h1]
    linarith [hdeg_lower, hquad_upper]
  by_cases hε0 : 0 < ε
  · have hSN : (S.card : ℝ) ≤ (N : ℝ) / 2 := by linarith
    have hp0 : 0 ≤ p := le_trans hε0.le hε
    have hScard0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
    have htarget : ε / 8 * N * S.card ≤
        (S.card : ℝ) * p * ((N : ℝ) - 1 - S.card - (γt + γ) * N) := by
      have hγ' : γt + γ ≤ 1 / 4 := by linarith
      have hc : (N : ℝ) / 8 ≤ (N : ℝ) - 1 - S.card - (γt + γ) * N := by
        have hγN : (γt + γ) * (N : ℝ) ≤ (1 / 4) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hγ' (Nat.cast_nonneg N)
        nlinarith
      have h3 : ε / 8 * N * S.card = (S.card : ℝ) * ε * ((N : ℝ) / 8) := by ring
      rw [h3]
      have h1 : (S.card : ℝ) * ε ≤ (S.card : ℝ) * p :=
        mul_le_mul_of_nonneg_left hε hScard0
      have h2 : (S.card : ℝ) * ε * ((N : ℝ) / 8) ≤
          (S.card : ℝ) * p * ((N : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4 : (S.card : ℝ) * p * ((N : ℝ) / 8) ≤
          (S.card : ℝ) * p * ((N : ℝ) - 1 - S.card - (γt + γ) * N) :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg hScard0 hp0)
      exact le_trans h2 h4
    exact le_trans htarget hmain
  · have hεle : ε ≤ 0 := le_of_not_gt hε0
    have hnonpos : ε / 8 * N * S.card ≤ 0 := by
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have hSc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have h1 : ε / 8 ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 hN0) hSc
    exact le_trans hnonpos (Nat.cast_nonneg _)

/-- The connected component of `u` has no cut edges. -/
theorem reachableSet_cutEdges_empty {N : ℕ} (s : State N) (u : Fin N) :
    s.cutEdges (Finset.univ.filter (fun w => s.toSimpleGraph.Reachable u w)) = ∅ := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun w => s.toSimpleGraph.Reachable u w)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  change e ∈ OffendedVoterModel.Foundations.FinGraph.cutEdges s.toSimpleGraph S at he
  rw [OffendedVoterModel.Foundations.FinGraph.mem_cutEdges] at he
  obtain ⟨heEdge, hcross⟩ := he
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : s.toSimpleGraph.Adj x y := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heEdge
      exact heEdge
    have hxS : x ∈ S ↔ s.toSimpleGraph.Reachable u x := by simp [S]
    have hyS : y ∈ S ↔ s.toSimpleGraph.Reachable u y := by simp [S]
    have hne : (x ∈ S) ≠ (y ∈ S) := by
      have h := hcross
      rw [cutSet_mk] at h
      simpa using h
    by_cases hx : x ∈ S
    · have hy : y ∈ S := hyS.mpr ((hxS.mp hx).trans hadj.reachable)
      exact hne (by simp [hx, hy])
    · have hy : y ∈ S := by
        by_contra hy
        exact hne (by simp [hx, hy])
      have hxu : s.toSimpleGraph.Reachable u x :=
        (hyS.mp hy).trans hadj.symm.reachable
      exact hx (hxS.mpr hxu)

/-- **A good dense graph is connected.** If it were disconnected, a component cut
would have a smaller side `T` with `|T| <= N/2` and no cut edges; the cut bound gives
`(ε/8) N |T| <= 0`, which is impossible for nonempty `T`. -/
theorem connected_of_goodGraph_dense {N : ℕ} {γ γt ε : ℝ} {s : State N}
    (hgood : GoodGraph N γ γt s) (hε0 : 0 < ε) (hε : ε ≤ edgeDensity N s)
    (hγ : γ + γt ≤ 1 / 4) (hN : 8 ≤ N) :
    s.toSimpleGraph.Connected := by
  classical
  by_contra hconn
  rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn
  simp only [not_exists, not_forall] at hconn
  have hnonempty : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u⟩ := hnonempty
  obtain ⟨v, huv⟩ := hconn u
  let S : Finset (Fin N) := Finset.univ.filter (fun w => s.toSimpleGraph.Reachable u w)
  have huS : u ∈ S := by simp [S]
  have hvS : v ∉ S := by simp [S, huv]
  have hcutS : s.cutEdges S = ∅ := reachableSet_cutEdges_empty s u
  have hchoose : ∃ T : Finset (Fin N), T.Nonempty ∧ T ≠ Finset.univ ∧
      2 * T.card ≤ N ∧ s.cutEdges T = ∅ := by
    by_cases hsmall : 2 * S.card ≤ N
    · exact ⟨S, ⟨u, huS⟩, (by
        intro h
        exact hvS (by rw [h]; simp)), hsmall, hcutS⟩
    · refine ⟨Sᶜ, ⟨v, by simp [hvS]⟩, ?_, ?_, ?_⟩
      · intro h
        have : u ∈ Sᶜ := by rw [h]; simp
        exact (Finset.mem_compl.mp this) huS
      · have hcard : Sᶜ.card = N - S.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        have hle : S.card ≤ N := by
          simpa using Finset.card_le_univ S
        omega
      · change OffendedVoterModel.Foundations.FinGraph.cutEdges s.toSimpleGraph Sᶜ = ∅
        rw [OffendedVoterModel.Foundations.FinGraph.cutEdges_compl]
        exact hcutS
  obtain ⟨T, hTrest⟩ := hchoose
  obtain ⟨hTne, hTproper, hTsmall, hTcut⟩ := hTrest
  have hTcard_pos : 0 < T.card := Finset.card_pos.mpr hTne
  have hcut := cut_card_ge_of_goodGraph (s := s) (S := T) hgood hε hγ hN
    (by exact_mod_cast hTsmall)
  rw [hTcut] at hcut
  simp only [Finset.card_empty, Nat.cast_zero] at hcut
  have hpos : 0 < ε / 8 * N * T.card := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hT0 : (0 : ℝ) < T.card := by exact_mod_cast hTcard_pos
    positivity
  linarith
