module

public import OffendedVoterModel.Proof.SpinDrift
public import OffendedVoterModel.Proof.EpochNorms

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# The five drift-subtracted epoch increments

Each increment is the one-step change of an epoch observable minus its conditional
mean. They are the `Y` families consumed by `External.DiscreteMatrixFreedmanStatement`:
zero mean under `stepPMF`, symmetric, with a support-restricted jump bound and a
predictable quadratic-variation bound.
-/

/-- The all-ones matrix, written locally to keep the statements short. -/
@[expose] noncomputable def onesMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ)

/-- A scalar viewed as a `1 × 1` matrix. -/
@[expose] noncomputable def scalarMatrix (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => x

/-- Edge density differences are edge-count differences divided by `C(N,2)`. -/
theorem edgeDensity_sub {N : ℕ} (s t : State N) :
    edgeDensity N t - edgeDensity N s =
      ((t.edges.card : ℝ) - (s.edges.card : ℝ)) / (Nat.choose N 2 : ℝ) := by
  unfold edgeDensity
  ring

/-- Entrywise, the adjacency matrix is the indicator of the graph adjacency. -/
theorem adjMatrix_apply_eq_ite {N : ℕ} (s : State N) (v j : Fin N) :
    adjMatrix s v j = if s.toSimpleGraph.Adj v j then 1 else 0 := rfl

/-- The degree is the row sum of the adjacency matrix. -/
theorem degree_eq_sum_adjMatrix {N : ℕ} (s : State N) (v : Fin N) :
    (s.toSimpleGraph.degree v : ℝ) = ∑ j : Fin N, adjMatrix s v j := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [adjMatrix_apply_eq_ite]

/-- Scalar multiples of a fixed matrix pass through the entrywise expectation. -/
theorem expectMatrix_smul_fun {α : Type*} [Fintype α] {N : ℕ} (μ : PMF α)
    (r : α → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun a => r a • M) =
      OffendedVoterModel.Foundations.Probability.expect μ r • M := by
  ext i j
  simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, Matrix.smul_apply,
    OffendedVoterModel.Foundations.Probability.expect, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Expected one-step change of the edge density. -/
theorem expect_stepPMF_edgeDensity {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => edgeDensity N t - edgeDensity N s) =
      -((1 - q) / (Nat.choose N 2 : ℝ)) := by
  have hfun : (fun t : State N => edgeDensity N t - edgeDensity N s) =
      (fun t : State N =>
        ((Nat.choose N 2 : ℝ))⁻¹ * ((t.edges.card : ℝ) - (s.edges.card : ℝ))) := by
    funext t
    rw [edgeDensity_sub]
    field_simp
  rw [hfun, OffendedVoterModel.Foundations.Probability.expect_const_mul, expect_stepPMF_edges_card q hq0 hq1 s hne]
  field_simp

/-- The centered-adjacency martingale increment. -/
@[expose] noncomputable def incA {N : ℕ} (q : ℝ) (s t : State N) :
    Matrix (Fin N) (Fin N) ℝ :=
  (adjMatrix t - adjMatrix s) -
    (edgeDensity N t - edgeDensity N s) • onesMatrix N +
  ((1 - q) / (s.discordantEdges.card : ℝ)) •
    (discAdjMatrix s -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)

/-- The centered-adjacency increment has zero conditional mean. -/
theorem expectMatrix_incA {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s) (incA q s) = 0 := by
  ext i j
  change OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
    (fun t => incA q s t i j) = 0
  have hne' : (s.discordantEdges.card : ℝ) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  have hfun : (fun t : State N => incA q s t i j) =
      fun t => (adjMatrix t i j - adjMatrix s i j) -
        (edgeDensity N t - edgeDensity N s) +
        ((1 - q) / (s.discordantEdges.card : ℝ)) *
          (discAdjMatrix s i j -
            (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) := by
    funext t
    simp only [incA, onesMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply]
    ring
  rw [hfun]
  simp only [OffendedVoterModel.Foundations.Probability.expect_add, OffendedVoterModel.Foundations.Probability.expect_sub,
    OffendedVoterModel.Foundations.Probability.expect_const]
  have hA := congrFun (congrFun (expect_stepPMF_adjMatrix q hq0 hq1 s hne) i) j
  have hr := expect_stepPMF_edgeDensity q hq0 hq1 s hne
  simp only [Matrix.smul_apply, smul_eq_mul] at hA
  rw [OffendedVoterModel.Foundations.Probability.expect_sub, OffendedVoterModel.Foundations.Probability.expect_const] at hA
  rw [OffendedVoterModel.Foundations.Probability.expect_sub, OffendedVoterModel.Foundations.Probability.expect_const] at hr
  rw [hA, hr, mul_sub]
  have hcoef : ((1 - q) / (s.discordantEdges.card : ℝ)) *
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) =
      (1 - q) / (Nat.choose N 2 : ℝ) := by
    field_simp
  rw [hcoef]
  ring


/-! ## The degree increment -/

/-- The row sum of the discordant adjacency matrix: the discordant degree of `v`. -/
@[expose] noncomputable def discRowSum {N : ℕ} (s : State N) (v : Fin N) : ℝ :=
  ∑ j : Fin N, discAdjMatrix s v j

/-- Expected one-step change of the degree of a fixed vertex. -/
theorem expect_stepPMF_degree {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (v : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => (t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)) =
      -((1 - q) / (s.discordantEdges.card : ℝ)) * discRowSum s v := by
  have hfun : (fun t : State N =>
        (t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)) =
      fun t => ∑ j : Fin N, (adjMatrix t v j - adjMatrix s v j) := by
    funext t
    rw [degree_eq_sum_adjMatrix t v, degree_eq_sum_adjMatrix s v,
      ← Finset.sum_sub_distrib]
  rw [hfun, OffendedVoterModel.Foundations.Probability.expect_sum]
  simp only [expect_stepPMF_adjMatrix_apply q hq0 hq1 s hne]
  rw [← Finset.mul_sum]
  simp [discRowSum]

/-- The drift-subtracted degree increment (a `1 × 1` matrix). -/
@[expose] noncomputable def incDegH {N : ℕ} (q : ℝ) (v : Fin N) (s t : State N) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  scalarMatrix
    ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
      - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)
      + ((1 - q) / (s.discordantEdges.card : ℝ)) *
        (discRowSum s v -
          (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)))

/-- The degree increment has zero conditional mean. -/
theorem expectMatrix_incDegH {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (v : Fin N) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s) (incDegH q v s) = 0 := by
  ext i j
  change OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
    (fun t => incDegH q v s t i j) = 0
  have hne' : (s.discordantEdges.card : ℝ) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  have hfun : (fun t : State N => incDegH q v s t i j) =
      fun t => ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)) -
        ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s) +
        ((1 - q) / (s.discordantEdges.card : ℝ)) *
          (discRowSum s v -
            (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)) := by
    funext t
    simp only [incDegH, scalarMatrix]
  rw [hfun]
  have hdeg := expect_stepPMF_degree q hq0 hq1 s hne v
  rw [OffendedVoterModel.Foundations.Probability.expect_sub, OffendedVoterModel.Foundations.Probability.expect_const] at hdeg
  have hr := expect_stepPMF_edgeDensity q hq0 hq1 s hne
  rw [OffendedVoterModel.Foundations.Probability.expect_sub, OffendedVoterModel.Foundations.Probability.expect_const] at hr
  simp only [OffendedVoterModel.Foundations.Probability.expect_add, OffendedVoterModel.Foundations.Probability.expect_sub,
    OffendedVoterModel.Foundations.Probability.expect_const, OffendedVoterModel.Foundations.Probability.expect_const_mul]
  rw [hdeg, hr]
  field_simp
  ring

/-! ## The centered spin-product increment -/

/-- The drift-subtracted centered spin-product increment. -/
@[expose] noncomputable def incPhiPhi {N : ℕ} (q : ℝ) (s t : State N) :
    Matrix (Fin N) (Fin N) ℝ :=
  (phiMatrix t - phiMatrix s) +
    (q / (2 * (s.discordantEdges.card : ℝ))) •
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
        phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) -
    ((2 * q) / (s.discordantEdges.card : ℝ)) •
      (piPerp N * Matrix.diagonal (discDeg s) * piPerp N)

/-- The centered spin-product increment has zero conditional mean. -/
theorem expectMatrix_incPhiPhi {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 0 < N) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s) (incPhiPhi q s) = 0 := by
  ext i j
  change OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
    (fun t => incPhiPhi q s t i j) = 0
  have hfun : (fun t : State N => incPhiPhi q s t i j) =
      fun t => (phiMatrix t - phiMatrix s) i j +
        (q / (2 * (s.discordantEdges.card : ℝ))) *
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
            phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) i j -
        ((2 * q) / (s.discordantEdges.card : ℝ)) *
          (piPerp N * Matrix.diagonal (discDeg s) * piPerp N) i j := by
    funext t
    simp [incPhiPhi, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mul_add]
  rw [hfun]
  simp only [OffendedVoterModel.Foundations.Probability.expect_add, OffendedVoterModel.Foundations.Probability.expect_sub,
    OffendedVoterModel.Foundations.Probability.expect_const]
  have hphi := congrFun (congrFun (expect_stepPMF_phiMatrix q hq0 hq1 s hne hN) i) j
  simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] at hphi
  rw [hphi]
  simp only [Matrix.add_apply]
  ring

/-! ## The mean-phi increment -/

/-- The drift-subtracted mean-phi increment at coordinate `i`. -/
@[expose] noncomputable def incMuPhi {N : ℕ} (q : ℝ) (i : Fin N) (s t : State N) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  scalarMatrix
    (stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
      + (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
      - ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
        (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)))

/-- The mean-phi increment has zero conditional mean. -/
theorem expectMatrix_incMuPhi {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 0 < N) (i : Fin N) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s) (incMuPhi q i s) = 0 := by
  ext a b
  change OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
    (fun t => incMuPhi q i s t a b) = 0
  have hfun : (fun t : State N => incMuPhi q i s t a b) =
      fun t => (stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i)
        + (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
        - ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
          (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)) := by
    funext t
    simp only [incMuPhi, scalarMatrix]
  rw [hfun]
  simp only [OffendedVoterModel.Foundations.Probability.expect_add, OffendedVoterModel.Foundations.Probability.expect_sub,
    OffendedVoterModel.Foundations.Probability.expect_const]
  have hmu := expect_stepPMF_muPhi q hq0 hq1 s hne hN i
  rw [OffendedVoterModel.Foundations.Probability.expect_sub, OffendedVoterModel.Foundations.Probability.expect_const] at hmu
  rw [hmu]
  ring

/-! ## The row-Z increment -/

/-- The drift-subtracted row-Z increment. -/
@[expose] noncomputable def incRowZ {N : ℕ} (q : ℝ) (a : Fin N → ℝ) (v : Fin N)
    (s t : State N) : Matrix (Fin 1) (Fin 1) ℝ :=
  scalarMatrix
    (rowZ a v t - rowZ a v s
      + (q / (2 * (s.discordantEdges.card : ℝ))) *
        (spinVec s v *
            (∑ i, a i *
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
            (∑ i, a i * statePhiVec s i))
      - ((2 * q) / (s.discordantEdges.card : ℝ)) *
        discDeg s v * (a v - (1 / (N : ℝ)) * ∑ i, a i))

/-- The row-Z increment has zero conditional mean. -/
theorem expectMatrix_incRowZ {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 0 < N)
    (a : Fin N → ℝ) (v : Fin N) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s) (incRowZ q a v s) = 0 := by
  ext x y
  change OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
    (fun t => incRowZ q a v s t x y) = 0
  have hfun : (fun t : State N => incRowZ q a v s t x y) =
      fun t => (rowZ a v t - rowZ a v s)
        + (q / (2 * (s.discordantEdges.card : ℝ))) *
          (spinVec s v *
              (∑ i, a i *
                (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
              (∑ i, a i * statePhiVec s i))
        - ((2 * q) / (s.discordantEdges.card : ℝ)) *
          discDeg s v * (a v - (1 / (N : ℝ)) * ∑ i, a i) := by
    funext t
    simp only [incRowZ, scalarMatrix]
  rw [hfun]
  simp only [OffendedVoterModel.Foundations.Probability.expect_add, OffendedVoterModel.Foundations.Probability.expect_sub,
    OffendedVoterModel.Foundations.Probability.expect_const]
  have hrz := expect_stepPMF_rowZ q hq0 hq1 s hne hN a v
  rw [OffendedVoterModel.Foundations.Probability.expect_sub, OffendedVoterModel.Foundations.Probability.expect_const] at hrz
  rw [hrz]
  ring


/-! ## Symmetry of the increments -/

/-- `onesMatrix` is symmetric. -/
theorem onesMatrix_isSymm {N : ℕ} : (onesMatrix N).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp [onesMatrix, Matrix.transpose_apply, Matrix.of_apply]

/-- `scalarMatrix` is symmetric. -/
theorem scalarMatrix_isSymm (x : ℝ) : (scalarMatrix x).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp [scalarMatrix, Matrix.transpose_apply]

/-- The adjacency matrix is symmetric. -/
theorem adjMatrix_isSymm {N : ℕ} (s : State N) : (adjMatrix s).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp [adjMatrix, Matrix.transpose_apply, Sym2.eq_swap]

/-- The discordant adjacency matrix is symmetric. -/
theorem discAdjMatrix_isSymm {N : ℕ} (s : State N) : (discAdjMatrix s).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp [discAdjMatrix, Matrix.transpose_apply, Sym2.eq_swap]

/-- Conjugating a symmetric matrix by a symmetric matrix preserves symmetry. -/
theorem isSymm_mul_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A * B * A).IsSymm := by
  rw [Matrix.IsSymm] at hA hB ⊢
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hA, hB, Matrix.mul_assoc]

/-- `A B + B A` is symmetric for symmetric `A` and `B`. -/
theorem isSymm_mul_add_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A * B + B * A).IsSymm := by
  rw [Matrix.IsSymm] at hA hB ⊢
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB, add_comm]

/-- Diagonal matrices are symmetric. -/
theorem diagonal_isSymm {N : ℕ} (v : Fin N → ℝ) : (Matrix.diagonal v).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.diagonal, Matrix.transpose_apply]
  · simp [Matrix.diagonal, Matrix.transpose_apply, h, eq_comm]

/-- The centering projector is symmetric. -/
theorem piPerp_isSymm {N : ℕ} : (piPerp N).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp [piPerp, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    eq_comm]

/-- The centered spin-product matrix is symmetric. -/
theorem phiMatrix_isSymm {N : ℕ} (s : State N) : (phiMatrix s).IsSymm := by
  rw [phiMatrix]
  refine isSymm_mul_mul piPerp_isSymm ?_
  rw [Matrix.IsSymm]
  ext i j
  simp [spinProd, Matrix.transpose_apply, Matrix.of_apply, mul_comm]

/-- The graph Laplacian of a symmetric matrix is symmetric. -/
theorem graphLaplacian_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (OffendedVoterModel.Proof.SpinProduct.graphLaplacian A).IsSymm := by
  have hsym : ∀ i j : Fin N, A j i = A i j := by
    intro i j
    have h := congrFun (congrFun (show Aᵀ = A from hA) i) j
    simpa [Matrix.transpose_apply] using h
  rw [Matrix.IsSymm]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [OffendedVoterModel.Proof.SpinProduct.graphLaplacian, Matrix.sub_apply, Matrix.diagonal,
      Matrix.transpose_apply]
  · simp [OffendedVoterModel.Proof.SpinProduct.graphLaplacian, Matrix.sub_apply, Matrix.diagonal,
      Matrix.transpose_apply, hij, hsym i j, eq_comm]

/-- `incA` is symmetric. -/
theorem incA_isSymm {N : ℕ} (q : ℝ) (s t : State N) : (incA q s t).IsSymm := by
  unfold incA
  exact (((adjMatrix_isSymm t).sub (adjMatrix_isSymm s)).sub
    (onesMatrix_isSymm.smul _)).add
    (((discAdjMatrix_isSymm s).sub (onesMatrix_isSymm.smul _)).smul _)

/-- `incDegH` is symmetric. -/
theorem incDegH_isSymm {N : ℕ} (q : ℝ) (v : Fin N) (s t : State N) :
    (incDegH q v s t).IsSymm :=
  scalarMatrix_isSymm _

/-- `incPhiPhi` is symmetric. -/
theorem incPhiPhi_isSymm {N : ℕ} (q : ℝ) (s t : State N) : (incPhiPhi q s t).IsSymm := by
  unfold incPhiPhi
  refine (((phiMatrix_isSymm t).sub (phiMatrix_isSymm s)).add
    ((isSymm_mul_add_mul (graphLaplacian_isSymm (adjMatrix_isSymm s))
      (phiMatrix_isSymm s)).smul _)).sub ?_
  exact (isSymm_mul_mul piPerp_isSymm (diagonal_isSymm (discDeg s))).smul _

/-- `incMuPhi` is symmetric. -/
theorem incMuPhi_isSymm {N : ℕ} (q : ℝ) (i : Fin N) (s t : State N) :
    (incMuPhi q i s t).IsSymm :=
  scalarMatrix_isSymm _

/-- `incRowZ` is symmetric. -/
theorem incRowZ_isSymm {N : ℕ} (q : ℝ) (a : Fin N → ℝ) (v : Fin N) (s t : State N) :
    (incRowZ q a v s t).IsSymm :=
  scalarMatrix_isSymm _


/-! ## Predictable quadratic variation from a jump bound -/

/-- **Variation from jump size.** If every increment is symmetric and bounded by `R` on
the support of the kernel, the predictable quadratic variation over `L` steps is at most
`L R²` in operator norm. -/
theorem norm_sum_expectMatrix_mul_self_le {α : Type*} [Fintype α] {d L : ℕ}
    (K : α → PMF α) (Y : Fin L → α → α → Matrix (Fin d) (Fin d) ℝ) (R : ℝ)
    (hR : 0 ≤ R)
    (hsym : ∀ n s t', (Y n s t').IsSymm)
    (hbound : ∀ n s t', t' ∈ (K s).support → ‖Y n s t'‖ ≤ R) :
    ∀ ω : Fin (L + 1) → α,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖
      ≤ (L : ℝ) * R ^ 2 := by
  intro ω
  have hstep : ∀ n : Fin L,
      ‖OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖ ≤ R ^ 2 := by
    intro n
    set s := ω (Fin.castSucc n) with hs
    rw [OffendedVoterModel.Foundations.Probability.expectMatrix_eq_sum]
    calc ‖∑ t', (K s t').toReal • (Y n s t' * Y n s t')‖
        ≤ ∑ t', ‖(K s t').toReal • (Y n s t' * Y n s t')‖ := norm_sum_le _ _
      _ ≤ ∑ t', R ^ 2 * (K s t').toReal := by
          refine Finset.sum_le_sum fun t' _ => ?_
          have hc : 0 ≤ (K s t').toReal := ENNReal.toReal_nonneg
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
          by_cases hmem : t' ∈ (K s).support
          · have hY : ‖Y n s t'‖ ≤ R := hbound n s t' hmem
            have hmul : ‖Y n s t' * Y n s t'‖ = ‖Y n s t'‖ * ‖Y n s t'‖ := by
              rw [← Matrix.l2_opNorm_conjTranspose_mul_self (Y n s t')]
              have h : (Y n s t')ᴴ = Y n s t' := by
                rw [Matrix.conjTranspose, hsym n s t']
                ext i j
                simp
              rw [h]
            rw [hmul]
            have hsq : ‖Y n s t'‖ * ‖Y n s t'‖ ≤ R ^ 2 := by nlinarith [norm_nonneg (Y n s t')]
            nlinarith [hc]
          · have hz : (K s t').toReal = 0 := by
              rw [ENNReal.toReal_eq_zero_iff]
              exact Or.inl ((PMF.apply_eq_zero_iff (K s) t').mpr hmem)
            have h0 : (K s t').toReal * ‖Y n s t' * Y n s t'‖ = 0 :=
              mul_eq_zero.mpr (Or.inl hz)
            rw [h0, hz, mul_zero]
      _ = R ^ 2 := by
          rw [← Finset.mul_sum]
          have hsum : ∑ t' : α, (K s t').toReal = 1 := by
            simpa [OffendedVoterModel.Foundations.Probability.massOf] using OffendedVoterModel.Foundations.Probability.massOf_univ (K s)
          rw [hsum, mul_one]
  calc ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖
      ≤ ∑ n : Fin L, ‖OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
          (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n : Fin L, R ^ 2 := Finset.sum_le_sum fun n _ => hstep n
    _ = (L : ℝ) * R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

end OffendedVoterModel.Proof
