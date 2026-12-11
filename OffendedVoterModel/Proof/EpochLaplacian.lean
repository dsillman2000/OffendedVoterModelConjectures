module

public import OffendedVoterModel.Proof.EpochDiscordantDecomp
public import OffendedVoterModel.Proof.EpochBootstrap

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-- **Quasi-random Laplacian contraction.** Since `T0 p N = pN (I - J/N)` and
`J φ = 0`, the graph Laplacian acts on the centered spin vector as `pN` times the
identity plus the error `deltaL`. -/
theorem graphLaplacian_mulVec_statePhiVec {N : ℕ} (s : State N) (hN : 0 < N) :
    OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s =
      ((N : ℝ) * edgeDensity N s) • statePhiVec s +
        OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) *ᵥ
          statePhiVec s := by
  rw [OffendedVoterModel.Proof.SpinProduct.graphLaplacian_eq_T0_add_deltaL (edgeDensity N s) (adjMatrix s),
    Matrix.add_mulVec]
  have hT0 :
      OffendedVoterModel.Proof.SpinProduct.T0 (edgeDensity N s) N *ᵥ statePhiVec s =
        (edgeDensity N s * (N : ℝ)) • statePhiVec s :=
    OffendedVoterModel.Proof.SpinProduct.T0_mulVec_phiVec (edgeDensity N s) hN (spinVec s)
  rw [hT0, mul_comm (edgeDensity N s) (N : ℝ)]

private theorem T0_eq_smul_sub {N : ℕ} (p : ℝ) (hN : 0 < N) :
    OffendedVoterModel.Proof.SpinProduct.T0 p N =
      (p * (N : ℝ)) • ((1 : Matrix (Fin N) (Fin N) ℝ) -
        (N : ℝ)⁻¹ • (Matrix.of fun _ _ => (1 : ℝ))) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hN
  have hmul : ∀ x : Fin N → ℝ,
      OffendedVoterModel.Proof.SpinProduct.T0 p N *ᵥ x =
        ((p * (N : ℝ)) • ((1 : Matrix (Fin N) (Fin N) ℝ) -
          (N : ℝ)⁻¹ • (Matrix.of fun _ _ => (1 : ℝ)))) *ᵥ x := by
    intro x
    have hx : x = OffendedVoterModel.Proof.SpinProduct.phiVec x +
        (OffendedVoterModel.Proof.SpinProduct.meanSpin x) • OffendedVoterModel.Proof.SpinProduct.onesVec N := by
      ext i
      simp [OffendedVoterModel.Proof.SpinProduct.phiVec]
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      OffendedVoterModel.Proof.SpinProduct.T0_mulVec_phiVec p hN x,
      OffendedVoterModel.Proof.SpinProduct.T0_mulVec_ones p N hN, smul_zero, add_zero]
    conv_rhs =>
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp [OffendedVoterModel.Proof.SpinProduct.phiVec, OffendedVoterModel.Proof.SpinProduct.meanSpin,
      OffendedVoterModel.Proof.SpinProduct.onesVec, Matrix.mulVec, dotProduct]
  ext i j
  have h := congrFun (hmul (Pi.single j (1 : ℝ))) i
  simpa [Matrix.mulVec_single_one, Function.swap] using h

private theorem rowSum_adjMatrix_eq_degree {N : ℕ} (s : State N) (v : Fin N) :
    (∑ j : Fin N, adjMatrix s v j) = (s.toSimpleGraph.degree v : ℝ) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold adjMatrix
  rw [Finset.sum_boole]
  exact_mod_cast congrArg Finset.card (show Finset.univ.filter (fun j : Fin N => s(v, j) ∈ s.edges) =
      s.toSimpleGraph.neighborFinset v by
    ext j
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    simp [State.toSimpleGraph])

private theorem deltaL_decomp {N : ℕ} (s : State N) (hN : 0 < N) :
    OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) =
      Matrix.diagonal (fun v : Fin N =>
        (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) -
        edgeDensity N s • (1 : Matrix (Fin N) (Fin N) ℝ) -
        (adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hN
  have hdef : OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) =
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) -
        OffendedVoterModel.Proof.SpinProduct.T0 (edgeDensity N s) N := by
    rw [OffendedVoterModel.Proof.SpinProduct.graphLaplacian_eq_T0_add_deltaL (edgeDensity N s) (adjMatrix s),
      add_sub_cancel_left]
  rw [hdef, T0_eq_smul_sub (edgeDensity N s) hN]
  ext i j
  simp only [OffendedVoterModel.Proof.SpinProduct.graphLaplacian, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    rowSum_adjMatrix_eq_degree]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    field_simp [hN0]
    ring
  · simp only [hij, ite_false]
    field_simp [hN0]
    ring

/-- **Operator-norm bound for the Laplacian error.** On a good graph,
`‖deltaL‖ ≤ (γ + γ_t + 1/N) p N`. -/
theorem norm_deltaL_le {N : ℕ} {γ γt : ℝ} {s : State N} (hN : 0 < N)
    (h : GoodGraph N γ γt s) (hp : 0 ≤ edgeDensity N s) :
    ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ ≤
      (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [deltaL_decomp s hN]
  have h1 :
      ‖Matrix.diagonal (fun v : Fin N =>
          (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1))‖ ≤
        γt * edgeDensity N s * (N : ℝ) := by
    rw [Matrix.l2_opNorm_diagonal]
    have hnonneg : 0 ≤ γt * edgeDensity N s * (N : ℝ) :=
      le_trans (abs_nonneg _) (h.degree_bound ⟨0, hN⟩)
    rw [pi_norm_le_iff_of_nonneg hnonneg]
    intro v
    simpa [Real.norm_eq_abs] using h.degree_bound v
  have h2 :
      ‖edgeDensity N s • (1 : Matrix (Fin N) (Fin N) ℝ)‖ = edgeDensity N s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, norm_one, mul_one]
  have h3 :
      ‖adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))‖ ≤
        γ * edgeDensity N s * (N : ℝ) :=
    h.opNorm_bound
  have htri :
      ‖Matrix.diagonal (fun v : Fin N =>
          (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) -
        edgeDensity N s • (1 : Matrix (Fin N) (Fin N) ℝ) -
        (adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ)))‖ ≤
        γt * edgeDensity N s * (N : ℝ) + edgeDensity N s + γ * edgeDensity N s * (N : ℝ) := by
    calc
      ‖Matrix.diagonal (fun v : Fin N =>
          (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) -
        edgeDensity N s • (1 : Matrix (Fin N) (Fin N) ℝ) -
        (adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ)))‖
          ≤ ‖Matrix.diagonal (fun v : Fin N =>
              (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) -
            edgeDensity N s • (1 : Matrix (Fin N) (Fin N) ℝ)‖ +
            ‖adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))‖ :=
            norm_sub_le _ _
      _ ≤ (‖Matrix.diagonal (fun v : Fin N =>
              (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1))‖ +
            ‖edgeDensity N s • (1 : Matrix (Fin N) (Fin N) ℝ)‖) +
            ‖adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))‖ := by
            gcongr
            exact norm_sub_le _ _
      _ ≤ (γt * edgeDensity N s * (N : ℝ) + edgeDensity N s) +
            γ * edgeDensity N s * (N : ℝ) := by
            rw [h2]
            gcongr
  refine htri.trans_eq ?_
  field_simp [hN0]
  ring

end OffendedVoterModel.Proof
