module

public import OffendedVoterModel.Proof.EpochLaplacian
public import OffendedVoterModel.Proof.EpochIncrements

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Contraction form of the `φφᵀ` generator and quadratic-variation bound

Rewrites the one-step conditional drift of `phiMatrix` in contraction form by
splitting `L = T_0 + ΔL`, and bounds the operator norm of the quadratic-variation
drift term `Π_⊥ diag(discDeg s) Π_⊥` on a good graph.
-/

private theorem piPerp_mulVec_spinVec {N : ℕ} (s : State N) (i : Fin N) :
    (piPerp N *ᵥ spinVec s) i = statePhiVec s i := by
  rw [piPerp, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [statePhiVec, OffendedVoterModel.Proof.SpinProduct.phiVec,
    OffendedVoterModel.Proof.SpinProduct.meanSpin, OffendedVoterModel.Proof.SpinProduct.onesVec,
    Matrix.mulVec, dotProduct]

private theorem rankOne_apply {N : ℕ} (w s : Fin N → ℝ) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.rankOne w s i j = w i * s j := by
  have h := congrFun (congrFun
    (OffendedVoterModel.Proof.SpinProduct.hadamard_rankOne (Matrix.of fun _ _ : Fin N => (1 : ℝ)) w s) i) j
  simpa [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h

/-- `phiMatrix s` is the rank-one matrix `φ φᵀ`. -/
theorem phiMatrix_eq_rankOne {N : ℕ} (s : State N) :
    phiMatrix s = OffendedVoterModel.Proof.SpinProduct.rankOne (statePhiVec s) (statePhiVec s) := by
  ext i j
  rw [rankOne_apply, phiMatrix]
  have h1 : ∀ k : Fin N, (piPerp N * spinProd s) i k = statePhiVec s i * spinVec s k := by
    intro k
    calc
      (piPerp N * spinProd s) i k
          = ∑ l : Fin N, piPerp N i l * (spinVec s l * spinVec s k) := by
              simp [Matrix.mul_apply, spinProd]
      _ = (∑ l : Fin N, piPerp N i l * spinVec s l) * spinVec s k := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun l _ => by ring
      _ = statePhiVec s i * spinVec s k := by
              congr 1
              exact piPerp_mulVec_spinVec s i
  calc
    (piPerp N * spinProd s * piPerp N) i j
        = ∑ k : Fin N, (piPerp N * spinProd s) i k * piPerp N k j := by
            simp [Matrix.mul_apply]
    _ = ∑ k : Fin N, statePhiVec s i * spinVec s k * piPerp N k j := by
            exact Finset.sum_congr rfl fun k _ => by rw [h1 k]
    _ = statePhiVec s i * ∑ k : Fin N, piPerp N j k * spinVec s k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hsym : piPerp N k j = piPerp N j k := by
              have h := congrFun (congrFun (show (piPerp N)ᵀ = piPerp N from piPerp_isSymm) j) k
              simpa [Matrix.transpose_apply] using h
            rw [hsym]
            ring
    _ = statePhiVec s i * statePhiVec s j := by
            congr 1
            exact piPerp_mulVec_spinVec s j

/-- Left multiplication by the graph Laplacian: `L φφᵀ = pN φφᵀ + deltaL φφᵀ`. -/
theorem graphLaplacian_mul_phiMatrix {N : ℕ} (s : State N) (hN : 0 < N) :
    OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s =
      ((N : ℝ) * edgeDensity N s) • phiMatrix s +
        OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s := by
  rw [phiMatrix_eq_rankOne, OffendedVoterModel.Proof.SpinProduct.mul_rankOne,
    graphLaplacian_mulVec_statePhiVec s hN,
    OffendedVoterModel.Proof.SpinProduct.mul_rankOne]
  ext i j
  simp only [rankOne_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem deltaL_isSymm {N : ℕ} (s : State N) :
    (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)).IsSymm := by
  have hdef : OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) =
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) -
        OffendedVoterModel.Proof.SpinProduct.T0 (edgeDensity N s) N := by
    rw [OffendedVoterModel.Proof.SpinProduct.graphLaplacian_eq_T0_add_deltaL (edgeDensity N s) (adjMatrix s),
      add_sub_cancel_left]
  rw [hdef]
  exact (graphLaplacian_isSymm (adjMatrix_isSymm s)).sub
    (OffendedVoterModel.Proof.SpinProduct.T0_symmetric (edgeDensity N s))

/-- Right multiplication by the graph Laplacian: `φφᵀ L = pN φφᵀ + φφᵀ deltaL`. -/
theorem phiMatrix_mul_graphLaplacian {N : ℕ} (s : State N) (hN : 0 < N) :
    phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) =
      ((N : ℝ) * edgeDensity N s) • phiMatrix s +
        phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) := by
  have hL : (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s))ᵀ =
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) :=
    graphLaplacian_isSymm (adjMatrix_isSymm s)
  have hP : (phiMatrix s)ᵀ = phiMatrix s := phiMatrix_isSymm s
  have hD : (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s))ᵀ =
      OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) :=
    deltaL_isSymm s
  have ht := congrArg Matrix.transpose (graphLaplacian_mul_phiMatrix s hN)
  simpa only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul, hL, hP, hD] using ht

/-- **The `φφᵀ` generator identity in contraction form.** -/
theorem expect_stepPMF_phiMatrix_contraction {N : ℕ} (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : State N)
    (hne : s.discordantEdges.Nonempty) (hN : 0 < N) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => phiMatrix t - phiMatrix s) =
      -((q * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ)) • phiMatrix s)
      - (q / (2 * (s.discordantEdges.card : ℝ))) •
          (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
            phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s))
      + ((2 * q) / (s.discordantEdges.card : ℝ)) •
          (piPerp N * Matrix.diagonal (discDeg s) * piPerp N) := by
  rw [expect_stepPMF_phiMatrix q hq0 hq1 s hne hN,
    graphLaplacian_mul_phiMatrix s hN, phiMatrix_mul_graphLaplacian s hN]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem norm_piPerp_le_two {N : ℕ} (hN : 0 < N) : ‖piPerp N‖ ≤ 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hJ : ‖(1 / (N : ℝ)) • (Matrix.of fun _ _ : Fin N => (1 : ℝ))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hF : ‖(Matrix.of fun _ _ : Fin N => (1 : ℝ))‖ ≤ (N : ℝ) := by
      refine (l2_opNorm_le_frobenius _).trans ?_
      rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
      simp [sq]
    calc
      1 / (N : ℝ) * ‖(Matrix.of fun _ _ : Fin N => (1 : ℝ))‖
          ≤ 1 / (N : ℝ) * (N : ℝ) := by gcongr
      _ = 1 := by field_simp [hNpos.ne']
  calc
    ‖piPerp N‖ = ‖(1 : Matrix (Fin N) (Fin N) ℝ) -
        (1 / (N : ℝ)) • (Matrix.of fun _ _ : Fin N => (1 : ℝ))‖ := rfl
    _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ +
        ‖(1 / (N : ℝ)) • (Matrix.of fun _ _ : Fin N => (1 : ℝ))‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_one]
        gcongr
    _ = 2 := by norm_num

private theorem discDeg_le_degree {N : ℕ} (s : State N) (v : Fin N) :
    discDeg s v ≤ (s.toSimpleGraph.degree v : ℝ) := by
  unfold discDeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact_mod_cast (show (s.discordantEdges.filter (fun e => v ∈ e)).card ≤
      (s.toSimpleGraph.neighborFinset v).card by
    have hsub : s.discordantEdges.filter (fun e => v ∈ e) ⊆
        (s.toSimpleGraph.neighborFinset v).image (fun j => s(v, j)) := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heD, hv⟩
      have heE : e ∈ s.edges := (Finset.mem_filter.mp heD).1
      revert heE hv
      refine Sym2.ind (fun a b => ?_) e
      intro hv heE
      rw [Finset.mem_image]
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · refine ⟨b, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact heE
      · refine ⟨a, ?_, Sym2.eq_swap⟩
        rw [SimpleGraph.mem_neighborFinset]
        simpa [State.toSimpleGraph, Sym2.eq_swap] using heE
    exact (Finset.card_le_card hsub).trans Finset.card_image_le)

/-- **Operator-norm bound for the `φφᵀ` quadratic-variation drift.** -/
theorem norm_piPerp_diagonal_discDeg_piPerp_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (hN : 0 < N) (h : GoodGraph N γ γt s) (hp : 0 ≤ edgeDensity N s)
    (hγt : 0 ≤ γt) :
    ‖piPerp N * Matrix.diagonal (discDeg s) * piPerp N‖ ≤
      4 * (1 + γt) * edgeDensity N s * (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hpi : ‖piPerp N‖ ≤ 2 := norm_piPerp_le_two hN
  have hnonneg : 0 ≤ (1 + γt) * edgeDensity N s * (N : ℝ) := by positivity
  have hdiag : ‖Matrix.diagonal (discDeg s)‖ ≤ (1 + γt) * edgeDensity N s * (N : ℝ) := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hnonneg]
    intro v
    have h0 : 0 ≤ discDeg s v := by
      unfold discDeg
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have hdeg : (s.toSimpleGraph.degree v : ℝ) ≤
        edgeDensity N s * ((N : ℝ) - 1) + γt * edgeDensity N s * (N : ℝ) := by
      have hb := (abs_le.mp (h.degree_bound v)).2
      linarith
    calc
      discDeg s v ≤ (s.toSimpleGraph.degree v : ℝ) := discDeg_le_degree s v
      _ ≤ edgeDensity N s * ((N : ℝ) - 1) + γt * edgeDensity N s * (N : ℝ) := hdeg
      _ ≤ edgeDensity N s * (N : ℝ) + γt * edgeDensity N s * (N : ℝ) := by nlinarith
      _ = (1 + γt) * edgeDensity N s * (N : ℝ) := by ring
  calc
    ‖piPerp N * Matrix.diagonal (discDeg s) * piPerp N‖
        ≤ ‖piPerp N * Matrix.diagonal (discDeg s)‖ * ‖piPerp N‖ := norm_mul_le _ _
    _ ≤ (‖piPerp N‖ * ‖Matrix.diagonal (discDeg s)‖) * ‖piPerp N‖ := by
        gcongr
        exact norm_mul_le _ _
    _ ≤ (2 * ((1 + γt) * edgeDensity N s * (N : ℝ))) * 2 := by
        gcongr
    _ = 4 * (1 + γt) * edgeDensity N s * (N : ℝ) := by ring

end OffendedVoterModel.Proof
