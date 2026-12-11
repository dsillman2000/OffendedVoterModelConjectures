module

public import OffendedVoterModel.Proof.EpochDegreeSharp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Exact one-step Duhamel decomposition of `W_v = (E_A φ)_v` and homogeneous residual bound

Establishes the exact constant-rate one-step decomposition of `W_v(n) = (E_A(n) φ_n)_v`
and bounds the homogeneous residual on good non-stopped graphs.
-/

/-- The `v`-th coordinate of `E_A φ`. -/
@[expose] noncomputable def Wcoord {N : ℕ} (s : State N) (v : Fin N) : ℝ :=
  ((adjPerturb s) *ᵥ statePhiVec s) v

/-- The contraction rate `λ = q p N/(2d)`. -/
@[expose] noncomputable def lambdaRate {N : ℕ} (q : ℝ) (s : State N) : ℝ :=
  q * edgeDensity N s * (N : ℝ) /
    (2 * ((s.discordantEdges.card : ℝ)))

/-- The residual in the `W_v` recursion. -/
@[expose] noncomputable def Rcoord {N : ℕ} (q : ℝ) (s : State N) (v : Fin N) : ℝ :=
  - (q / (2 * ((s.discordantEdges.card : ℝ)))) *
      ((((adjPerturb s) * Matrix.diagonal (fun u : Fin N =>
          (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1))) *ᵥ
        statePhiVec s) v)
    + (q / (2 * ((s.discordantEdges.card : ℝ)))) *
      ((((adjPerturb s) * (adjPerturb s)) *ᵥ statePhiVec s) v)
    + (((-((1 - q) / ((s.discordantEdges.card : ℝ)))) • discAdjMatrix s +
          (((1 - q) / (Nat.choose N 2 : ℝ))) • (onesMatrix N - 1)) *ᵥ
        statePhiVec s) v

private lemma adjPerturb_adoptOne {N : ℕ} (s : State N) (e : Sym2 (Fin N)) :
    adjPerturb (s.adoptOne e) = adjPerturb s := rfl

private lemma adjPerturb_adoptZero {N : ℕ} (s : State N) (e : Sym2 (Fin N)) :
    adjPerturb (s.adoptZero e) = adjPerturb s := rfl

private lemma statePhiVec_deleteEdge {N : ℕ} (s : State N) (e : Sym2 (Fin N)) :
    statePhiVec (s.deleteEdge e) = statePhiVec s := rfl

private lemma cross_term_zero_of_support {N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) (v : Fin N) :
    ((adjPerturb t - adjPerturb s) *ᵥ (statePhiVec t - statePhiVec s)) v = 0 := by
  rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, -, rfl | rfl | rfl⟩
  · simp
  · simp [adjPerturb_adoptOne]
  · simp [adjPerturb_adoptZero]
  · simp [statePhiVec_deleteEdge]

private lemma expect_stepPMF_statePhiVec {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (j : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => statePhiVec t j - statePhiVec s j) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) j := by
  have hsub : (fun t => statePhiVec t j - statePhiVec s j) =
      (fun t => (spinVec t j - spinVec s j) - (stateMeanSpin t - stateMeanSpin s)) := by
    funext t
    simp only [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
      OffendedVoterModel.Proof.SpinProduct.onesVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    ring
  rw [hsub, OffendedVoterModel.Foundations.Probability.expect_sub,
    expect_stepPMF_spinVec q hq0 hq1 s hne j,
    expect_stepPMF_meanSpin q hq0 hq1 s hne, sub_zero]
  have hL : (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) j =
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j := by
    simp only [Matrix.mulVec, dotProduct, statePhiVec,
      OffendedVoterModel.Proof.SpinProduct.phiVec, OffendedVoterModel.Proof.SpinProduct.onesVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, OffendedVoterModel.Proof.SpinProduct.graphLaplacian_row_sum, zero_mul, sub_zero]
  rw [hL]

/-- The exact one-step decomposition of `W_v`. -/
theorem expect_Wcoord_step {N : ℕ} {q γ γt ε η : ℝ} {s : State N}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (_hε0 : 0 < ε) (_hη0 : 0 < η) (_hη1 : η < 1)
    (_hγ0 : 0 ≤ γ) (_hγt0 : 0 ≤ γt) (_hγ : γ ≤ η * (1 - η))
    (_hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hs : ¬ bootstrapStop q ε η γ γt N s) (v : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => Wcoord t v - Wcoord s v) =
      - lambdaRate q s * Wcoord s v + Rcoord q s v := by
  have hNpos : 0 < N := by omega
  have hnotAbs : ¬ s.IsAbsorbed := fun h => hs (Or.inl h)
  have hne : s.discordantEdges.Nonempty := by
    by_contra h
    exact hnotAbs (Finset.not_nonempty_iff_eq_empty.mp h)
  -- Split `Wcoord t v - Wcoord s v` into ΔE_A φ_s + E_A Δφ + ΔE_A Δφ.
  have hsplit : OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => Wcoord t v - Wcoord s v) =
      OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
        (fun t => ((adjPerturb t - adjPerturb s) *ᵥ statePhiVec s) v +
          ((adjPerturb s) *ᵥ (statePhiVec t - statePhiVec s)) v) := by
    unfold OffendedVoterModel.Foundations.Probability.expect
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t ∈ (stepPMF q hq0 hq1 s).support
    · congr 1
      have hcross := cross_term_zero_of_support hq0 hq1 ht v
      have hid : ((adjPerturb t) *ᵥ statePhiVec t) v - ((adjPerturb s) *ᵥ statePhiVec s) v =
          ((adjPerturb t - adjPerturb s) *ᵥ statePhiVec s) v +
          ((adjPerturb s) *ᵥ (statePhiVec t - statePhiVec s)) v +
          ((adjPerturb t - adjPerturb s) *ᵥ (statePhiVec t - statePhiVec s)) v := by
        simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply]
        ring
      unfold Wcoord
      dsimp only
      rw [hid, hcross, add_zero]
    · have h0 : (stepPMF q hq0 hq1 s) t = 0 := by
        rwa [PMF.mem_support_iff, not_not] at ht
      simp [h0]
  rw [hsplit, OffendedVoterModel.Foundations.Probability.expect_add]
  -- Term 1: E[(ΔE_A φ_s)_v].
  have hterm1 : OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => ((adjPerturb t - adjPerturb s) *ᵥ statePhiVec s) v) =
      (((-((1 - q) / ((s.discordantEdges.card : ℝ)))) • discAdjMatrix s +
          (((1 - q) / (Nat.choose N 2 : ℝ))) • (onesMatrix N - 1)) *ᵥ
        statePhiVec s) v := by
    have hfn : (fun t => ((adjPerturb t - adjPerturb s) *ᵥ statePhiVec s) v) =
        (fun t => ∑ j : Fin N,
          statePhiVec s j *
            ((adjMatrix t v j - adjMatrix s v j) -
              (onesMatrix N - 1) v j * (edgeDensity N t - edgeDensity N s))) := by
      funext t
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, adjPerturb, Matrix.smul_apply,
        smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hfn, OffendedVoterModel.Foundations.Probability.expect_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [OffendedVoterModel.Foundations.Probability.expect_const_mul, OffendedVoterModel.Foundations.Probability.expect_sub,
      OffendedVoterModel.Foundations.Probability.expect_const_mul,
      expect_stepPMF_adjMatrix_apply q hq0 hq1 s hne v j,
      expect_stepPMF_edgeDensity q hq0 hq1 s hne]
    ring
  -- Term 2: E[(E_A Δφ)_v].
  have hterm2 : OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => ((adjPerturb s) *ᵥ (statePhiVec t - statePhiVec s)) v) =
      - lambdaRate q s * Wcoord s v
      - (q / (2 * ((s.discordantEdges.card : ℝ)))) *
          ((((adjPerturb s) * Matrix.diagonal (fun u : Fin N =>
              (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1))) *ᵥ
            statePhiVec s) v)
      + (q / (2 * ((s.discordantEdges.card : ℝ)))) *
          ((((adjPerturb s) * (adjPerturb s)) *ᵥ statePhiVec s) v) := by
    have hfn : (fun t => ((adjPerturb s) *ᵥ (statePhiVec t - statePhiVec s)) v) =
        (fun t => ∑ j : Fin N, adjPerturb s v j * (statePhiVec t j - statePhiVec s j)) := by
      funext t
      rfl
    rw [hfn, OffendedVoterModel.Foundations.Probability.expect_sum]
    have hsum : (∑ j : Fin N, OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
        (fun t => adjPerturb s v j * (statePhiVec t j - statePhiVec s j))) =
        -(q / (2 * (s.discordantEdges.card : ℝ))) *
          ((adjPerturb s) *ᵥ
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s)) v := by
      have h1 : ∀ j : Fin N, OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
          (fun t => adjPerturb s v j * (statePhiVec t j - statePhiVec s j)) =
          -(q / (2 * (s.discordantEdges.card : ℝ))) *
            (adjPerturb s v j *
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) j) := by
        intro j
        rw [OffendedVoterModel.Foundations.Probability.expect_const_mul,
          expect_stepPMF_statePhiVec q hq0 hq1 s hne j]
        ring
      simp_rw [h1, ← Finset.mul_sum]
      rfl
    rw [hsum]
    have hL : OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s =
        (edgeDensity N s * (N : ℝ)) • statePhiVec s +
        (Matrix.diagonal (fun u : Fin N =>
            (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) -
          adjPerturb s) *ᵥ statePhiVec s := by
      rw [OffendedVoterModel.Proof.SpinProduct.graphLaplacian_eq_T0_add_deltaL (edgeDensity N s) (adjMatrix s),
        Matrix.add_mulVec, deltaL_eq_diagonal_sub_adjPerturb s]
      have hT0 : OffendedVoterModel.Proof.SpinProduct.T0 (edgeDensity N s) N *ᵥ statePhiVec s =
          (edgeDensity N s * (N : ℝ)) • statePhiVec s := by
        unfold statePhiVec
        exact OffendedVoterModel.Proof.SpinProduct.T0_mulVec_phiVec (edgeDensity N s) hNpos (spinVec s)
      rw [hT0]
    rw [hL, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    unfold lambdaRate Wcoord
    ring
  rw [hterm1, hterm2]
  unfold Rcoord
  ring

private lemma eps_le_edgeDensity_of_not_sparse_duhamel {N : ℕ} {ε : ℝ} {s : State N}
    (hN : 2 ≤ N) (hns : ¬ Sparse N ε s) :
    ε ≤ edgeDensity N s := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hns
  unfold edgeDensity
  exact (le_div_iff₀ hCpos).mpr hge

private lemma edgeDensity_le_one_duhamel {N : ℕ} (s : State N) :
    edgeDensity N s ≤ 1 := by
  unfold edgeDensity
  by_cases hC : Nat.choose N 2 = 0
  · simp [hC]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC))]
    have hcard : s.edges.card ≤ Nat.choose N 2 := by
      have h1 : s.edges.card = s.toSimpleGraph.edgeFinset.card := by
        congr 1
        ext e
        refine Sym2.ind (fun u v => ?_) e
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rfl
      rw [h1]
      simpa using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := s.toSimpleGraph))
    exact_mod_cast hcard

private lemma row_l1_adjPerturb_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (hgood : GoodGraph N γ γt s) (v : Fin N) :
    (∑ j : Fin N, |adjPerturb s v j|) ≤ (2 + γt) * edgeDensity N s * (N : ℝ) := by
  let sgn : Fin N → ℝ := fun j => if 0 ≤ adjPerturb s v j then 1 else -1
  have hsgn_norm : ‖sgn‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro j
    dsimp only [sgn]
    split_ifs <;> simp
  have heq : ((adjPerturb s) *ᵥ sgn) v = ∑ j : Fin N, |adjPerturb s v j| := by
    simp only [Matrix.mulVec, dotProduct, sgn]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  have hsum_nn : 0 ≤ ∑ j : Fin N, |adjPerturb s v j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmul := abs_mulVec_adjPerturb_le hgood v sgn
  rw [heq, abs_of_nonneg hsum_nn] at hmul
  have hcoeff_nn : 0 ≤ (2 + γt) * edgeDensity N s * (N : ℝ) := by
    have hp0 : 0 ≤ edgeDensity N s := by unfold edgeDensity; positivity
    have hdeg := le_trans (abs_nonneg _) (hgood.degree_bound v)
    nlinarith
  calc ∑ j : Fin N, |adjPerturb s v j|
      ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * ‖sgn‖ := hmul
    _ ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsgn_norm hcoeff_nn
    _ = (2 + γt) * edgeDensity N s * (N : ℝ) := mul_one _

private lemma abs_adjPerturb_le_one {N : ℕ} (s : State N) (v j : Fin N) :
    |adjPerturb s v j| ≤ 1 := by
  have hp0 : 0 ≤ edgeDensity N s := by unfold edgeDensity; positivity
  have hp1 : edgeDensity N s ≤ 1 := edgeDensity_le_one_duhamel s
  simp only [adjPerturb, Matrix.sub_apply, Matrix.smul_apply, onesMatrix, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hvj : v = j
  · subst hvj
    have hA : adjMatrix s v v = 0 := by
      unfold adjMatrix
      simp [show s(v, v) ∉ s.edges from fun h => s.loopless s(v, v) h rfl]
    simp [hA]
  · simp only [hvj, ↓reduceIte, sub_zero, mul_one]
    unfold adjMatrix
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma row_l2_sq_adjPerturb_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (hgood : GoodGraph N γ γt s) (v : Fin N) :
    (∑ j : Fin N, (adjPerturb s v j) ^ 2) ≤ (2 + γt) * edgeDensity N s * (N : ℝ) := by
  calc ∑ j : Fin N, (adjPerturb s v j) ^ 2
      ≤ ∑ j : Fin N, |adjPerturb s v j| := by
        apply Finset.sum_le_sum
        intro j _
        have h1 := abs_adjPerturb_le_one s v j
        calc (adjPerturb s v j) ^ 2 = |adjPerturb s v j| * |adjPerturb s v j| := by
              rw [← sq, sq_abs]
          _ ≤ |adjPerturb s v j| * 1 :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = |adjPerturb s v j| := mul_one _
    _ ≤ (2 + γt) * edgeDensity N s * (N : ℝ) := row_l1_adjPerturb_le hgood v

private lemma sum_sq_statePhiVec_le {N : ℕ} (s : State N) (hN : 0 < N) :
    (∑ j : Fin N, (statePhiVec s j) ^ 2) ≤ (N : ℝ) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_spin : (∑ j : Fin N, spinVec s j) = (N : ℝ) * stateMeanSpin s := by
    simp only [stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin]
    field_simp [hNR]
  have hsum_sq : (∑ j : Fin N, (spinVec s j) ^ 2) = (N : ℝ) := by
    have h1 : ∀ j : Fin N, (spinVec s j) ^ 2 = 1 := by
      intro j
      unfold spinVec
      split_ifs <;> norm_num
    simp [h1]
  have hexpand : (∑ j : Fin N, (statePhiVec s j) ^ 2) =
      (N : ℝ) - (N : ℝ) * (stateMeanSpin s) ^ 2 := by
    have hpt : ∀ j : Fin N, (statePhiVec s j) ^ 2 =
        (spinVec s j) ^ 2 - 2 * stateMeanSpin s * spinVec s j + (stateMeanSpin s) ^ 2 := by
      intro j
      simp only [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
        OffendedVoterModel.Proof.SpinProduct.onesVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_sq, hsum_spin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexpand]
  have hnn : 0 ≤ (N : ℝ) * (stateMeanSpin s) ^ 2 := by positivity
  linarith

private lemma l2_norm_adjPerturb_mulVec_phi_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (hgood : GoodGraph N γ γt s) (hN : 0 < N) :
    ‖(WithLp.toLp 2 ((adjPerturb s) *ᵥ statePhiVec s) : EuclideanSpace ℝ (Fin N))‖ ≤
      (γ * edgeDensity N s * (N : ℝ) + edgeDensity N s) * Real.sqrt (N : ℝ) := by
  set M := adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ : Fin N => (1 : ℝ))
  have hEA_eq : adjPerturb s = M + edgeDensity N s • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    simp only [adjPerturb, M, onesMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    ring
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (statePhiVec s)
  have hx_norm : ‖x‖ ≤ Real.sqrt (N : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    have hsq : (∑ j : Fin N, ‖x j‖ ^ 2) = ∑ j : Fin N, (statePhiVec s j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      simp [x, Real.norm_eq_abs]
    rw [hsq]
    exact sum_sq_statePhiVec_le s hN
  have hvec : (WithLp.toLp 2 ((adjPerturb s) *ᵥ statePhiVec s) : EuclideanSpace ℝ (Fin N)) =
      (WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin N)) + edgeDensity N s • x := by
    ext i
    simp [hEA_eq, x, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hp0 : 0 ≤ edgeDensity N s := by unfold edgeDensity; positivity
  calc ‖(WithLp.toLp 2 ((adjPerturb s) *ᵥ statePhiVec s) : EuclideanSpace ℝ (Fin N))‖
      = ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin N)) + edgeDensity N s • x‖ := by
          rw [hvec]
    _ ≤ ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin N))‖ + ‖edgeDensity N s • x‖ :=
          norm_add_le _ _
    _ ≤ ‖M‖ * ‖x‖ + edgeDensity N s * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hp0]
          exact add_le_add (Matrix.l2_opNorm_mulVec M x) le_rfl
    _ = (‖M‖ + edgeDensity N s) * ‖x‖ := by ring
    _ ≤ (γ * edgeDensity N s * (N : ℝ) + edgeDensity N s) * Real.sqrt (N : ℝ) := by
          have h1 : ‖M‖ + edgeDensity N s ≤ γ * edgeDensity N s * (N : ℝ) + edgeDensity N s :=
            add_le_add hgood.opNorm_bound le_rfl
          have hnn : 0 ≤ γ * edgeDensity N s * (N : ℝ) + edgeDensity N s :=
            le_trans (add_nonneg (norm_nonneg _) hp0) h1
          exact mul_le_mul h1 hx_norm (norm_nonneg _) hnn

private lemma abs_discAdjMatrix_mulVec_phi_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (hgood : GoodGraph N γ γt s) (hN : 0 < N) (v : Fin N) :
    |(discAdjMatrix s *ᵥ statePhiVec s) v| ≤ 2 * (1 + γt) * edgeDensity N s * (N : ℝ) := by
  have hdeg : (s.toSimpleGraph.degree v : ℝ) ≤ (1 + γt) * edgeDensity N s * (N : ℝ) := by
    have h1 := (abs_le.mp (hgood.degree_bound v)).2
    have hp0 : 0 ≤ edgeDensity N s := by unfold edgeDensity; positivity
    linarith
  have hrow : (∑ j : Fin N, discAdjMatrix s v j) ≤ (s.toSimpleGraph.degree v : ℝ) := by
    have hA : (∑ j : Fin N, adjMatrix s v j) = (s.toSimpleGraph.degree v : ℝ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      unfold adjMatrix
      rw [Finset.sum_boole]
      exact_mod_cast congrArg Finset.card
        (show Finset.univ.filter (fun j : Fin N => s(v, j) ∈ s.edges) =
            s.toSimpleGraph.neighborFinset v by
          ext j
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          simp [State.toSimpleGraph])
    rw [← hA]
    apply Finset.sum_le_sum
    intro j _
    unfold discAdjMatrix adjMatrix
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Finset.mem_filter.mp h1).1 h2
    · norm_num
    · exact le_rfl
  calc |(discAdjMatrix s *ᵥ statePhiVec s) v|
      = |∑ j : Fin N, discAdjMatrix s v j * statePhiVec s j| := rfl
    _ ≤ ∑ j : Fin N, |discAdjMatrix s v j * statePhiVec s j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, discAdjMatrix s v j * |statePhiVec s j| := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, abs_of_nonneg (by unfold discAdjMatrix; split_ifs <;> norm_num)]
    _ ≤ ∑ j : Fin N, discAdjMatrix s v j * 2 := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (abs_statePhiVec_le s hN j)
            (by unfold discAdjMatrix; split_ifs <;> norm_num)
    _ = (∑ j : Fin N, discAdjMatrix s v j) * 2 := by rw [← Finset.sum_mul]
    _ ≤ ((1 + γt) * edgeDensity N s * (N : ℝ)) * 2 := by
          exact mul_le_mul_of_nonneg_right (le_trans hrow hdeg) (by norm_num)
    _ = 2 * (1 + γt) * edgeDensity N s * (N : ℝ) := by ring

private lemma onesMatrix_sub_one_mulVec_phi {N : ℕ} (s : State N) (hN : 0 < N) (v : Fin N) :
    (((onesMatrix N - 1) *ᵥ statePhiVec s) v) = - statePhiVec s v := by
  have hsum : (∑ j : Fin N, statePhiVec s j) = 0 := by
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [statePhiVec, OffendedVoterModel.Proof.SpinProduct.phiVec,
      OffendedVoterModel.Proof.SpinProduct.onesVec, OffendedVoterModel.Proof.SpinProduct.meanSpin,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNR]
    ring
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have hJ : (onesMatrix N *ᵥ statePhiVec s) v = 0 := by
    simp only [Matrix.mulVec, dotProduct, onesMatrix, Matrix.of_apply, one_mul, hsum]
  rw [hJ, zero_sub]

/-- **Homogeneous residual bound.** On a good non-stopped graph the residual is
`O((γ + γ_t) p N + (1+γ_t)/q)`. -/
theorem abs_Rcoord_le {N : ℕ} {q γ γt ε η : ℝ} {s : State N}
    (hq : 0 < q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hs : ¬ bootstrapStop q ε η γ γt N s) (v : Fin N) :
    |Rcoord q s v| ≤
      lambdaRate q s *
        (((2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε)
            * edgeDensity N s * (N : ℝ))
          + 16 * (1 + γt) / q) := by
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hnotSparse : ¬ Sparse N ε s := fun h => hs (Or.inr (Or.inl h))
  have hnotNear : ¬ NearBoundary N η s := fun h => hs (Or.inr (Or.inr (Or.inl h)))
  have hgood : GoodGraph N γ γt s :=
    not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
  have hp_ge : ε ≤ edgeDensity N s := eps_le_edgeDensity_of_not_sparse_duhamel hN hnotSparse
  have hp_pos : 0 < edgeDensity N s := lt_of_lt_of_le hε0 hp_ge
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hd_ge : (s.discordantEdges.card : ℝ) ≥
      edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
    discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ hN hNbig
  have hd_pos : (0 : ℝ) < (s.discordantEdges.card : ℝ) :=
    lt_of_lt_of_le (by positivity) hd_ge
  have hlam_pos : 0 < lambdaRate q s := by
    unfold lambdaRate
    positivity
  -- Bound 1: |(E_A E_D φ)_v| ≤ 2 γt (2 + γt) (p N)^2.
  have hB1 : |(((adjPerturb s) * Matrix.diagonal (fun u : Fin N =>
        (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1))) *ᵥ
      statePhiVec s) v| ≤
      2 * γt * (2 + γt) * (edgeDensity N s * (N : ℝ)) ^ 2 := by
    rw [← Matrix.mulVec_mulVec]
    set y : Fin N → ℝ := Matrix.diagonal (fun u : Fin N =>
      (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1)) *ᵥ statePhiVec s
    have hy_norm : ‖y‖ ≤ 2 * γt * edgeDensity N s * (N : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro u
      simp only [y, Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul]
      calc |(s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1)| * |statePhiVec s u|
          ≤ (γt * edgeDensity N s * (N : ℝ)) * 2 :=
            mul_le_mul (hgood.degree_bound u) (abs_statePhiVec_le s hNpos_nat u)
              (abs_nonneg _) (by positivity)
        _ = 2 * γt * edgeDensity N s * (N : ℝ) := by ring
    calc |((adjPerturb s) *ᵥ y) v|
        ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * ‖y‖ := abs_mulVec_adjPerturb_le hgood v y
      _ ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * (2 * γt * edgeDensity N s * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hy_norm (by positivity)
      _ = 2 * γt * (2 + γt) * (edgeDensity N s * (N : ℝ)) ^ 2 := by ring
  -- Bound 2: |(E_A^2 φ)_v| ≤ (γ √(2 + γt) / √ε) * (p N)^2 + 2 (1 + γt) / q * (p N).
  have hB2 : |(((adjPerturb s) * (adjPerturb s)) *ᵥ statePhiVec s) v| ≤
      (γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (edgeDensity N s * (N : ℝ)) ^ 2 +
      (2 * (1 + γt) / q) * (edgeDensity N s * (N : ℝ)) := by
    rw [← Matrix.mulVec_mulVec]
    set w : Fin N → ℝ := (adjPerturb s) *ᵥ statePhiVec s
    have hcs : |((adjPerturb s) *ᵥ w) v| ≤
        Real.sqrt (∑ u : Fin N, (adjPerturb s v u) ^ 2) *
          Real.sqrt (∑ u : Fin N, (w u) ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun u : Fin N => adjPerturb s v u) (fun u : Fin N => w u)
      have h1 : |∑ u : Fin N, adjPerturb s v u * w u| =
          Real.sqrt ((∑ u : Fin N, adjPerturb s v u * w u) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      rw [show ((adjPerturb s) *ᵥ w) v = ∑ u : Fin N, adjPerturb s v u * w u from rfl, h1]
      calc Real.sqrt ((∑ u : Fin N, adjPerturb s v u * w u) ^ 2)
          ≤ Real.sqrt ((∑ u : Fin N, (adjPerturb s v u) ^ 2) * (∑ u : Fin N, (w u) ^ 2)) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ u : Fin N, (adjPerturb s v u) ^ 2) *
              Real.sqrt (∑ u : Fin N, (w u) ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hrow : Real.sqrt (∑ u : Fin N, (adjPerturb s v u) ^ 2) ≤
        Real.sqrt ((2 + γt) * edgeDensity N s * (N : ℝ)) :=
      Real.sqrt_le_sqrt (row_l2_sq_adjPerturb_le hgood v)
    have hw_l2 : Real.sqrt (∑ u : Fin N, (w u) ^ 2) ≤
        (γ * edgeDensity N s * (N : ℝ) + edgeDensity N s) * Real.sqrt (N : ℝ) := by
      have hnorm_eq : Real.sqrt (∑ u : Fin N, (w u) ^ 2) =
          ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin N))‖ := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        simp [Real.norm_eq_abs]
      rw [hnorm_eq]
      exact l2_norm_adjPerturb_mulVec_phi_le hgood hNpos_nat
    have hsqrt_eps_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hsqrt_eps_le : Real.sqrt ε ≤ Real.sqrt (edgeDensity N s) := Real.sqrt_le_sqrt hp_ge
    have hp_le1 : edgeDensity N s ≤ 1 := edgeDensity_le_one_duhamel s
    have hsqrt_p_le1 : Real.sqrt (edgeDensity N s) ≤ 1 := by
      calc Real.sqrt (edgeDensity N s) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hp_le1
        _ = 1 := Real.sqrt_one
    have hsqrt_2γt : Real.sqrt (2 + γt) ≤ 2 * (1 + γt) := by
      have h1 : Real.sqrt (2 + γt) ≤ 2 + γt := by
        have hge1 : (1 : ℝ) ≤ 2 + γt := by linarith
        nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 + γt), Real.sqrt_nonneg (2 + γt)]
      linarith
    have haux : Real.sqrt ((2 + γt) * edgeDensity N s * (N : ℝ)) *
        ((γ * edgeDensity N s * (N : ℝ) + edgeDensity N s) * Real.sqrt (N : ℝ)) ≤
        (γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (edgeDensity N s * (N : ℝ)) ^ 2 +
        (2 * (1 + γt) / q) * (edgeDensity N s * (N : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have hsq_p : Real.sqrt (edgeDensity N s) * Real.sqrt (edgeDensity N s) = edgeDensity N s :=
        Real.mul_self_sqrt hp_pos.le
      have hsq_N : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt hNpos.le
      have hexp : Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * Real.sqrt (N : ℝ) *
          ((γ * edgeDensity N s * (N : ℝ) + edgeDensity N s) * Real.sqrt (N : ℝ)) =
          γ * Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * edgeDensity N s * (N : ℝ) ^ 2 +
          Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * (edgeDensity N s * (N : ℝ)) := by
        calc Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * Real.sqrt (N : ℝ) *
              ((γ * edgeDensity N s * (N : ℝ) + edgeDensity N s) * Real.sqrt (N : ℝ))
            = (Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) *
                (γ * edgeDensity N s * (N : ℝ) + edgeDensity N s)) *
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
          _ = (Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) *
                (γ * edgeDensity N s * (N : ℝ) + edgeDensity N s)) * (N : ℝ) := by rw [hsq_N]
          _ = γ * Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * edgeDensity N s * (N : ℝ) ^ 2 +
              Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * (edgeDensity N s * (N : ℝ)) := by ring
      rw [hexp]
      have hterm_a : γ * Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * edgeDensity N s * (N : ℝ) ^ 2 ≤
          (γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (edgeDensity N s * (N : ℝ)) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_eps_pos]
        have h1 : γ * Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * edgeDensity N s * (N : ℝ) ^ 2 *
            Real.sqrt ε =
            (γ * Real.sqrt (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2) *
            (Real.sqrt (edgeDensity N s) * Real.sqrt ε) := by ring
        have h2 : γ * Real.sqrt (2 + γt) * (edgeDensity N s * (N : ℝ)) ^ 2 =
            (γ * Real.sqrt (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2) *
            (Real.sqrt (edgeDensity N s) * Real.sqrt (edgeDensity N s)) := by
          rw [hsq_p]; ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrt_eps_le (Real.sqrt_nonneg _)) (by positivity)
      have hterm_b : Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) * (edgeDensity N s * (N : ℝ)) ≤
          (2 * (1 + γt) / q) * (edgeDensity N s * (N : ℝ)) := by
        have h1 : Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s) ≤ 2 * (1 + γt) / q := by
          calc Real.sqrt (2 + γt) * Real.sqrt (edgeDensity N s)
              ≤ (2 * (1 + γt)) * 1 :=
                mul_le_mul hsqrt_2γt hsqrt_p_le1 (Real.sqrt_nonneg _) (by positivity)
            _ = 2 * (1 + γt) := mul_one _
            _ ≤ 2 * (1 + γt) / q := by
                rw [le_div_iff₀ hq]
                nlinarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      exact add_le_add hterm_a hterm_b
    exact le_trans hcs (le_trans (mul_le_mul hrow hw_l2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) haux)
  -- Bound 3: |((-(1-q)/d A_D + (1-q)/C (J - I)) φ)_v| ≤ λ * 8 (1 + γt) / q.
  have hB3 : |(((-((1 - q) / ((s.discordantEdges.card : ℝ)))) • discAdjMatrix s +
        (((1 - q) / (Nat.choose N 2 : ℝ))) • (onesMatrix N - 1)) *ᵥ
      statePhiVec s) v| ≤ lambdaRate q s * (8 * (1 + γt) / q) := by
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hpart1 : |-((1 - q) / (s.discordantEdges.card : ℝ)) *
        (discAdjMatrix s *ᵥ statePhiVec s) v| ≤
        lambdaRate q s * (4 * (1 + γt) / q) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg h1q hd_pos.le)]
      calc ((1 - q) / (s.discordantEdges.card : ℝ)) * |(discAdjMatrix s *ᵥ statePhiVec s) v|
          ≤ ((1 - q) / (s.discordantEdges.card : ℝ)) *
              (2 * (1 + γt) * edgeDensity N s * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (abs_discAdjMatrix_mulVec_phi_le hgood hNpos_nat v)
              (div_nonneg h1q hd_pos.le)
        _ ≤ (1 / (s.discordantEdges.card : ℝ)) *
              (2 * (1 + γt) * edgeDensity N s * (N : ℝ)) := by
            have h1q_le : 1 - q ≤ 1 := by linarith
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right h1q_le hd_pos.le) (by positivity)
        _ = lambdaRate q s * (4 * (1 + γt) / q) := by
            unfold lambdaRate
            field_simp [hq.ne', hd_pos.ne']
            ring
    have hpart2 : |((1 - q) / (Nat.choose N 2 : ℝ)) *
        ((onesMatrix N - 1) *ᵥ statePhiVec s) v| ≤
        lambdaRate q s * (4 * (1 + γt) / q) := by
      rw [onesMatrix_sub_one_mulVec_phi s hNpos_nat v, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg h1q hCpos.le)]
      have hd_le_edges : (s.discordantEdges.card : ℝ) ≤ (s.edges.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hd_le_pC : (s.discordantEdges.card : ℝ) ≤ edgeDensity N s * (Nat.choose N 2 : ℝ) := by
        unfold edgeDensity
        rwa [div_mul_cancel₀ _ hCpos.ne']
      calc ((1 - q) / (Nat.choose N 2 : ℝ)) * |statePhiVec s v|
          ≤ (1 / (Nat.choose N 2 : ℝ)) * 2 := by
            have h1q_le : 1 - q ≤ 1 := by linarith
            exact mul_le_mul (div_le_div_of_nonneg_right h1q_le hCpos.le)
              (abs_statePhiVec_le s hNpos_nat v) (abs_nonneg _) (by positivity)
        _ ≤ lambdaRate q s * (4 * (1 + γt) / q) := by
            unfold lambdaRate
            rw [show (q * edgeDensity N s * (N : ℝ) / (2 * (s.discordantEdges.card : ℝ))) *
                (4 * (1 + γt) / q) =
                2 * (1 + γt) * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ) by
              field_simp [hq.ne', hd_pos.ne']; ring]
            rw [one_div_mul_eq_div, div_le_div_iff₀ hCpos hd_pos]
            have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            have h1γt : (1 : ℝ) ≤ 1 + γt := by linarith
            have hpC_pos : 0 < edgeDensity N s * (Nat.choose N 2 : ℝ) := mul_pos hp_pos hCpos
            have h1N : (1 : ℝ) ≤ (1 + γt) * (N : ℝ) := by nlinarith
            calc 2 * (s.discordantEdges.card : ℝ)
                ≤ 2 * (edgeDensity N s * (Nat.choose N 2 : ℝ)) := by linarith
              _ = 2 * (1 * (edgeDensity N s * (Nat.choose N 2 : ℝ))) := by ring
              _ ≤ 2 * (((1 + γt) * (N : ℝ)) * (edgeDensity N s * (Nat.choose N 2 : ℝ))) := by
                  nlinarith
              _ = 2 * (1 + γt) * edgeDensity N s * (N : ℝ) * (Nat.choose N 2 : ℝ) := by ring
    have htri := abs_add_le
      (-((1 - q) / (s.discordantEdges.card : ℝ)) * (discAdjMatrix s *ᵥ statePhiVec s) v)
      (((1 - q) / (Nat.choose N 2 : ℝ)) * ((onesMatrix N - 1) *ᵥ statePhiVec s) v)
    calc _ ≤ lambdaRate q s * (4 * (1 + γt) / q) + lambdaRate q s * (4 * (1 + γt) / q) :=
          le_trans htri (add_le_add hpart1 hpart2)
      _ = lambdaRate q s * (8 * (1 + γt) / q) := by ring
  -- Combine all three bounds.
  unfold Rcoord
  have hcoef_pos : 0 < q / (2 * (s.discordantEdges.card : ℝ)) := by positivity
  have h1 : |-(q / (2 * (s.discordantEdges.card : ℝ))) *
      ((((adjPerturb s) * Matrix.diagonal (fun u : Fin N =>
          (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1))) *ᵥ
        statePhiVec s) v)| ≤
      lambdaRate q s * (2 * γt * (2 + γt) * edgeDensity N s * (N : ℝ)) := by
    rw [abs_mul, abs_neg, abs_of_pos hcoef_pos]
    calc (q / (2 * (s.discordantEdges.card : ℝ))) *
          |(((adjPerturb s) * Matrix.diagonal (fun u : Fin N =>
              (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1))) *ᵥ
            statePhiVec s) v|
        ≤ (q / (2 * (s.discordantEdges.card : ℝ))) *
            (2 * γt * (2 + γt) * (edgeDensity N s * (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hB1 hcoef_pos.le
      _ = lambdaRate q s * (2 * γt * (2 + γt) * edgeDensity N s * (N : ℝ)) := by
          unfold lambdaRate
          ring
  have h2 : |(q / (2 * (s.discordantEdges.card : ℝ))) *
      ((((adjPerturb s) * (adjPerturb s)) *ᵥ statePhiVec s) v)| ≤
      lambdaRate q s * (γ * Real.sqrt (2 + γt) / Real.sqrt ε * edgeDensity N s * (N : ℝ) +
        2 * (1 + γt) / q) := by
    rw [abs_mul, abs_of_pos hcoef_pos]
    calc (q / (2 * (s.discordantEdges.card : ℝ))) *
          |(((adjPerturb s) * (adjPerturb s)) *ᵥ statePhiVec s) v|
        ≤ (q / (2 * (s.discordantEdges.card : ℝ))) *
            ((γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (edgeDensity N s * (N : ℝ)) ^ 2 +
              (2 * (1 + γt) / q) * (edgeDensity N s * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hB2 hcoef_pos.le
      _ = lambdaRate q s * (γ * Real.sqrt (2 + γt) / Real.sqrt ε * edgeDensity N s * (N : ℝ) +
            2 * (1 + γt) / q) := by
          unfold lambdaRate
          ring
  have htri1 := abs_add_le
    (-(q / (2 * (s.discordantEdges.card : ℝ))) *
        ((((adjPerturb s) * Matrix.diagonal (fun u : Fin N =>
            (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1))) *ᵥ
          statePhiVec s) v) +
      (q / (2 * (s.discordantEdges.card : ℝ))) *
        ((((adjPerturb s) * (adjPerturb s)) *ᵥ statePhiVec s) v))
    ((((-((1 - q) / (s.discordantEdges.card : ℝ))) • discAdjMatrix s +
        ((1 - q) / (Nat.choose N 2 : ℝ)) • (onesMatrix N - 1)) *ᵥ statePhiVec s) v)
  have htri2 := abs_add_le
    (-(q / (2 * (s.discordantEdges.card : ℝ))) *
        ((((adjPerturb s) * Matrix.diagonal (fun u : Fin N =>
            (s.toSimpleGraph.degree u : ℝ) - edgeDensity N s * ((N : ℝ) - 1))) *ᵥ
          statePhiVec s) v))
    ((q / (2 * (s.discordantEdges.card : ℝ))) *
        ((((adjPerturb s) * (adjPerturb s)) *ᵥ statePhiVec s) v))
  have hslack : 0 ≤ lambdaRate q s * ((1 + γt) / q) := by positivity
  calc _ ≤ lambdaRate q s * (2 * γt * (2 + γt) * edgeDensity N s * (N : ℝ)) +
            lambdaRate q s * (γ * Real.sqrt (2 + γt) / Real.sqrt ε * edgeDensity N s * (N : ℝ) +
              2 * (1 + γt) / q) +
            lambdaRate q s * (8 * (1 + γt) / q) := by linarith
    _ = lambdaRate q s *
          (((2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε)
              * edgeDensity N s * (N : ℝ))
            + 16 * (1 + γt) / q) - 6 * (lambdaRate q s * ((1 + γt) / q)) := by ring
    _ ≤ lambdaRate q s *
          (((2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε)
              * edgeDensity N s * (N : ℝ))
            + 16 * (1 + γt) / q) := by linarith

end OffendedVoterModel.Proof
