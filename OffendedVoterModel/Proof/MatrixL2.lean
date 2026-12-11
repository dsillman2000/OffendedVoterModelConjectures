module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import OffendedVoterModel.Proof.SpinProduct

open scoped Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# The spectral `ℓ² → ℓ²` matrix seminorm

Mathlib provides the spectral operator norm on `Matrix (Fin N) (Fin N) ℝ` through the
scoped instance `Matrix.Norms.L2Operator`, identified with continuous linear maps
`EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)`.

This file instantiates `SpinProduct.MatrixSeminorm` with that norm. The proofs are the
generic normed-ring laws:
* `norm_nonneg`,
* `norm_add_le`,
* `norm_smul` (with `Real.norm_eq_abs`),
* `Matrix.l2_opNorm_mul`.
-/

/-- The spectral operator norm as a `MatrixSeminorm`. -/
@[expose] noncomputable def matrixL2Seminorm (N : ℕ) : SpinProduct.MatrixSeminorm N where
  toFun A := ‖A‖
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul_eq := by
    intro c A
    rw [norm_smul, Real.norm_eq_abs]
  mul_le := Matrix.l2_opNorm_mul

@[simp]
theorem matrixL2Seminorm_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (matrixL2Seminorm N).toFun A = ‖A‖ := rfl

/-- **Spectral-norm form of `Bphi_norm_bound`.** The conditional four-term estimate
for `B_phi`, with the abstract seminorm instantiated by the `ℓ² → ℓ²` operator norm. -/
theorem Bphi_norm_bound_l2 (p q : ℝ) (hL : 0 < L)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (s : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (diagTerm mart : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hstep : ∀ n < L, SpinProduct.phiMatrix (s (n + 1)) - SpinProduct.phiMatrix (s n) =
      SpinProduct.phiDriftExpanded p q A s d diagTerm n + mart n)
    {B M D G : ℝ}
    (hB : ‖SpinProduct.phiMatrix (s L) - SpinProduct.phiMatrix (s 0)‖ ≤ B)
    (hM : ‖∑ n ∈ Finset.range L, mart n‖ ≤ M)
    (hD : ‖∑ n ∈ Finset.range L, (d n)⁻¹ • diagTerm n‖ ≤ D)
    (hG : ‖∑ n ∈ Finset.range L, (d n)⁻¹ •
      (SpinProduct.deltaL (A n) p * SpinProduct.phiMatrix (s n) +
        SpinProduct.phiMatrix (s n) * SpinProduct.deltaL (A n) p)‖ ≤ G)
    (hq : q ≠ 0) (hp : p ≠ 0) (hN : 0 < N) :
    ‖SpinProduct.phiAverage L d s‖ ≤
      (B + M + 2 * |q| * D + |q| / 2 * G) / |q * p * N * L| := by
  simpa [matrixL2Seminorm] using
    SpinProduct.Bphi_norm_bound (matrixL2Seminorm N) p q hL A s d diagTerm mart
      hstep hB hM hD hG hq hp hN

/-- **Rank-one operator-norm Schur bound.** For the rank-one matrix `w sᵀ`,
`‖A ⊙ (w sᵀ)‖ ≤ ‖A‖ ‖w‖ ‖s‖`, where the vector norms are the sup norms.

This is the rank-one specialization of the general Schur multiplier bound
`Matrix.l2_opNorm_hadamard_le` in
`google-deepmind/formal-papers/PaperLib/Analysis/Matrix/HadamardProduct.lean`
(commit `e40841e...`), whose proof depends on TauCeti. The rank-one case is proved
here directly from `Matrix.l2_opNorm_diagonal` and `Matrix.l2_opNorm_mul`. -/
theorem l2_opNorm_hadamard_rankOne_le (A : Matrix (Fin N) (Fin N) ℝ)
    (w s : Fin N → ℝ) :
    ‖Matrix.hadamard A (SpinProduct.rankOne w s)‖ ≤ ‖A‖ * ‖w‖ * ‖s‖ := by
  rw [SpinProduct.hadamard_rankOne]
  calc
    ‖Matrix.diagonal w * A * Matrix.diagonal s‖
        ≤ ‖Matrix.diagonal w * A‖ * ‖Matrix.diagonal s‖ :=
          Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.diagonal w‖ * ‖A‖) * ‖Matrix.diagonal s‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
    _ = (‖w‖ * ‖A‖) * ‖s‖ := by rw [Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]
    _ = ‖A‖ * ‖w‖ * ‖s‖ := by ring

/-- **`C_H` operator-norm estimate, rank-one form.** The Hadamard product of `A` with
`ΔL A p * Q s` is `A ⊙ (w sᵀ)` with `w = ΔL A p *ᵥ s`, so its spectral norm is at
most `‖A‖ ‖w‖ ‖s‖`. -/
theorem l2_opNorm_hadamard_deltaL_Q_le (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    (hN : 0 < N) (s : Fin N → ℝ) :
    ‖Matrix.hadamard A (SpinProduct.deltaL A p * SpinProduct.Q s)‖ ≤
      ‖A‖ * ‖Matrix.mulVec (SpinProduct.deltaL A p) s‖ * ‖s‖ := by
  rw [SpinProduct.deltaL_mul_Q A p hN s]
  exact l2_opNorm_hadamard_rankOne_le A (Matrix.mulVec (SpinProduct.deltaL A p) s) s

end OffendedVoterModel.Proof
