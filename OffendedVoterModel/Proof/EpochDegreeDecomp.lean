module

public import OffendedVoterModel.Proof.EpochMuPhiCoord

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Row-sum decomposition of the discordant degree and row-wise `ℓ¹–ℓ∞` perturbation bounds

Decomposes the centered discordant degree `discRowSum s v - (|E_D| / C(N,2)) (N - 1)` into
the `μφ` drift, the `E_A` row term `Y_v`, and the global `E_A` residual, and establishes
row-wise `ℓ¹–ℓ∞` bounds for the zero-diagonal adjacency perturbation `E_A = A - p (J - I)`.
-/

/-- The zero-diagonal adjacency perturbation `E_A = adjMatrix - p (J - I)`. -/
@[expose] noncomputable def adjPerturb {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  adjMatrix s - edgeDensity N s • (onesMatrix N - 1)

/-- The total discordant-adjacency mass is twice the number of discordant edges. -/
theorem sum_discAdjMatrix_eq {N : ℕ} (s : State N) :
    (∑ i : Fin N, ∑ j : Fin N, discAdjMatrix s i j) = 2 * (s.discordantEdges.card : ℝ) := by
  have h1 : ∀ i j : Fin N,
      discAdjMatrix s i j = ∑ e ∈ s.discordantEdges, (if s(i, j) = e then (1 : ℝ) else 0) := by
    intro i j
    unfold discAdjMatrix
    rw [Finset.sum_ite_eq]
  simp_rw [h1]
  trans ∑ e ∈ s.discordantEdges, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)
  · calc ∑ i : Fin N, ∑ j : Fin N, ∑ e ∈ s.discordantEdges, (if s(i, j) = e then (1 : ℝ) else 0)
        = ∑ i : Fin N, ∑ e ∈ s.discordantEdges, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e ∈ s.discordantEdges, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
            Finset.sum_comm
  · have h2 : ∀ e ∈ s.discordantEdges,
        (∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)) = 2 := by
      intro e he
      have hnd := s.loopless e (Finset.mem_filter.mp he).1
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
        have hsplit : ∀ i j : Fin N,
            (if s(i, j) = s(a, b) then (1 : ℝ) else 0) =
              (if i = a ∧ j = b then (1 : ℝ) else 0) +
                (if i = b ∧ j = a then (1 : ℝ) else 0) := by
          intro i j
          simp only [Sym2.eq_iff]
          by_cases h1 : i = a ∧ j = b
          · simp [h1, hab]
          · by_cases h2 : i = b ∧ j = a
            · simp [h2, hab.symm]
            · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp [ite_and]
        norm_num
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    ring

private lemma sum_spinVec_eq_mul_mean {N : ℕ} (s : State N) :
    (∑ i : Fin N, spinVec s i) = (N : ℝ) * stateMeanSpin s := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
    rw [← mul_assoc, mul_inv_cancel₀ hNR, one_mul]

private lemma spinVec_sq {N : ℕ} (s : State N) (i : Fin N) :
    spinVec s i * spinVec s i = 1 := by
  unfold spinVec
  by_cases hi : i ∈ s.ones <;> simp [hi]

private lemma sum_spinVec_mul_self {N : ℕ} (s : State N) :
    (∑ i : Fin N, spinVec s i * spinVec s i) = (N : ℝ) := by
  simp_rw [spinVec_sq]
  simp

private lemma onesVec_apply {N : ℕ} (i : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.onesVec N i = 1 := rfl

private lemma statePhiVec_apply {N : ℕ} (s : State N) (v : Fin N) :
    statePhiVec s v = spinVec s v - stateMeanSpin s := by
  simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
    OffendedVoterModel.Proof.SpinProduct.onesVec]

/-- **Row-sum decomposition of the discordant degree.** Writing `E_A = A - p(J-I)` and
`σ = μ 1 + φ`, the centered row sum splits into the `μφ` drift, the `E_A` row term `Y_v`,
and the global `E_A` residual. -/
theorem discRowSum_decomp {N : ℕ} (s : State N) (v : Fin N) :
    discRowSum s v -
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1) =
      - (1 / 2) * edgeDensity N s * (N : ℝ) * (stateMeanSpin s * statePhiVec s v)
        + (1 / 2) * ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) v
        - (1 / 2) * spinVec s v *
            ((adjPerturb s) *ᵥ spinVec s) v
        - (1 / (2 * (N : ℝ))) *
          ((OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
              ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N)) -
            (spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s))) := by
  have hNpos : 0 < N := Fin.pos v
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos)
  by_cases hN1 : N = 1
  · subst hN1
    have hE : s.edges = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hnd := s.loopless e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
        exact hab (Fin.ext (by omega))
    have hD : s.discordantEdges = ∅ := by
      ext e
      simp [State.discordantEdges, hE]
    have hp0 : edgeDensity 1 s = 0 := by
      simp [edgeDensity, hE]
    have hA0 : adjMatrix s = 0 := by
      ext i j
      simp [adjMatrix, hE]
    have hEA0 : adjPerturb s = 0 := by
      simp [adjPerturb, hA0, hp0]
    have hrow0 : discRowSum s v = 0 := by
      simp [discRowSum, discAdjMatrix, hD]
    simp [hrow0, hD, hp0, hEA0]
  · have hN2 : 2 ≤ N := by omega
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      linarith
    have hC_eq : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      simpa using Nat.cast_choose_two (K := ℝ) N
    have hC_ne : (Nat.choose N 2 : ℝ) ≠ 0 := by
      rw [hC_eq]
      positivity
    -- Express `(d / C) * (N - 1)` in terms of `1ᵀ A 1 - σᵀ A σ`.
    have hmean_disc :
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1) =
          (1 / (2 * (N : ℝ))) *
            ((∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) -
              (∑ i : Fin N, ∑ j : Fin N, spinVec s i * adjMatrix s i j * spinVec s j)) := by
      have h1 : ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1) =
          (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ) := by
        rw [hC_eq]
        field_simp [hNR, hNm1]
      rw [h1, ← sum_discAdjMatrix_eq s]
      have h2 : (∑ i : Fin N, ∑ j : Fin N, discAdjMatrix s i j) =
          (1 / 2 : ℝ) *
            ((∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) -
              (∑ i : Fin N, ∑ j : Fin N, spinVec s i * adjMatrix s i j * spinVec s j)) := by
        rw [discAdjMatrix_eq_half_sub_conj]
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h2]
      ring
    -- Express `(adjPerturb s *ᵥ 1) v` and `(adjPerturb s *ᵥ σ) v`.
    have hEA1_v :
        ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) v =
          (∑ j : Fin N, adjMatrix s v j) - edgeDensity N s * ((N : ℝ) - 1) := by
      simp only [Matrix.mulVec, dotProduct, adjPerturb, Matrix.sub_apply, Matrix.smul_apply,
        onesMatrix, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, onesVec_apply, mul_one]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq]
    have hEAσ_v :
        ((adjPerturb s) *ᵥ spinVec s) v =
          (∑ j : Fin N, spinVec s j * adjMatrix s v j) -
            edgeDensity N s * ((N : ℝ) * stateMeanSpin s - spinVec s v) := by
      simp only [Matrix.mulVec, dotProduct, adjPerturb, Matrix.sub_apply, Matrix.smul_apply,
        onesMatrix, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
      have hterm : ∀ j : Fin N,
          (adjMatrix s v j - edgeDensity N s * (1 - if v = j then (1 : ℝ) else 0)) *
            spinVec s j =
          spinVec s j * adjMatrix s v j -
            edgeDensity N s * (spinVec s j - if v = j then spinVec s j else 0) := by
        intro j
        by_cases hvj : v = j <;> simp [hvj] <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [sum_spinVec_eq_mul_mean s]
      simp [Finset.sum_ite_eq]
    -- Express `1 ⬝ᵥ (E_A *ᵥ 1)` and `σ ⬝ᵥ (E_A *ᵥ σ)`.
    have h1EA1 :
        OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
            ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) =
          (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) -
            edgeDensity N s * (N : ℝ) * ((N : ℝ) - 1) := by
      simp only [dotProduct, onesVec_apply, one_mul]
      have hrow : ∀ i : Fin N,
          ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) i =
            (∑ j : Fin N, adjMatrix s i j) - edgeDensity N s * ((N : ℝ) - 1) := by
        intro i
        simp only [Matrix.mulVec, dotProduct, adjPerturb, Matrix.sub_apply, Matrix.smul_apply,
          onesMatrix, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, onesVec_apply, mul_one]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp [Finset.sum_ite_eq]
      simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hσEAσ :
        spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s) =
          (∑ i : Fin N, ∑ j : Fin N, spinVec s i * adjMatrix s i j * spinVec s j) -
            edgeDensity N s * ((N : ℝ) ^ 2 * stateMeanSpin s ^ 2 - (N : ℝ)) := by
      simp only [dotProduct]
      have hrow : ∀ i : Fin N,
          spinVec s i * ((adjPerturb s) *ᵥ spinVec s) i =
            (∑ j : Fin N, spinVec s i * adjMatrix s i j * spinVec s j) -
              edgeDensity N s * ((N : ℝ) * stateMeanSpin s * spinVec s i -
                spinVec s i * spinVec s i) := by
        intro i
        have hi : ((adjPerturb s) *ᵥ spinVec s) i =
            (∑ j : Fin N, spinVec s j * adjMatrix s i j) -
              edgeDensity N s * ((N : ℝ) * stateMeanSpin s - spinVec s i) := by
          simp only [Matrix.mulVec, dotProduct, adjPerturb, Matrix.sub_apply, Matrix.smul_apply,
            onesMatrix, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
          have hterm : ∀ j : Fin N,
              (adjMatrix s i j - edgeDensity N s * (1 - if i = j then (1 : ℝ) else 0)) *
                spinVec s j =
              spinVec s j * adjMatrix s i j -
                edgeDensity N s * (spinVec s j - if i = j then spinVec s j else 0) := by
            intro j
            by_cases hij : i = j <;> simp [hij] <;> ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          rw [sum_spinVec_eq_mul_mean s]
          simp [Finset.sum_ite_eq]
        rw [hi]
        have hmul : spinVec s i * ∑ j : Fin N, spinVec s j * adjMatrix s i j =
            ∑ j : Fin N, spinVec s i * adjMatrix s i j * spinVec s j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        linarith
      simp_rw [hrow]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_spinVec_eq_mul_mean s, sum_spinVec_mul_self s]
      ring
    rw [discRowSum_eq_half s v, hmean_disc, hEA1_v, hEAσ_v, h1EA1, hσEAσ, statePhiVec_apply]
    have hsq : spinVec s v * spinVec s v = 1 := spinVec_sq s v
    field_simp [hNR]
    linear_combination (edgeDensity N s * (N : ℝ)) * hsq

/-- **Row-wise ℓ1–ℓ∞ bound for the perturbation.** On a good graph, every row of `E_A`
has ℓ1 mass at most `(2 + γt) p N`. -/
theorem abs_mulVec_adjPerturb_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) (v : Fin N) (x : Fin N → ℝ) :
    |((adjPerturb s) *ᵥ x) v| ≤
      (2 + γt) * edgeDensity N s * (N : ℝ) * ‖x‖ := by
  have hp0 : 0 ≤ edgeDensity N s := by
    unfold edgeDensity
    positivity
  have hrow_l1 : (∑ j : Fin N, |adjPerturb s v j|) ≤
      (2 + γt) * edgeDensity N s * (N : ℝ) := by
    have hpt : ∀ j : Fin N,
        |adjPerturb s v j| ≤
          adjMatrix s v j + edgeDensity N s * (1 - if v = j then (1 : ℝ) else 0) := by
      intro j
      simp only [adjPerturb, Matrix.sub_apply, Matrix.smul_apply, onesMatrix, Matrix.of_apply,
        Matrix.one_apply, smul_eq_mul]
      have hA0 : 0 ≤ adjMatrix s v j := by
        unfold adjMatrix
        split_ifs <;> norm_num
      have hI0 : 0 ≤ edgeDensity N s * (1 - if v = j then (1 : ℝ) else 0) := by
        by_cases hvj : v = j <;> simp [hvj, hp0]
      calc |adjMatrix s v j - edgeDensity N s * (1 - if v = j then (1 : ℝ) else 0)|
          ≤ |adjMatrix s v j| + |edgeDensity N s * (1 - if v = j then (1 : ℝ) else 0)| :=
            abs_sub _ _
        _ = adjMatrix s v j + edgeDensity N s * (1 - if v = j then (1 : ℝ) else 0) := by
            rw [abs_of_nonneg hA0, abs_of_nonneg hI0]
    have hsum_le : (∑ j : Fin N, |adjPerturb s v j|) ≤
        (s.toSimpleGraph.degree v : ℝ) + edgeDensity N s * ((N : ℝ) - 1) := by
      calc (∑ j : Fin N, |adjPerturb s v j|)
          ≤ ∑ j : Fin N,
              (adjMatrix s v j + edgeDensity N s * (1 - if v = j then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = (∑ j : Fin N, adjMatrix s v j) +
              edgeDensity N s * (∑ j : Fin N, (1 - if v = j then (1 : ℝ) else 0)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (s.toSimpleGraph.degree v : ℝ) + edgeDensity N s * ((N : ℝ) - 1) := by
            rw [← degree_eq_sum_adjMatrix s v, Finset.sum_sub_distrib]
            simp [Finset.sum_ite_eq]
    have hdeg : (s.toSimpleGraph.degree v : ℝ) ≤
        edgeDensity N s * ((N : ℝ) - 1) + γt * edgeDensity N s * (N : ℝ) := by
      have hv := (abs_le.mp (h.1 v)).2
      linarith
    calc (∑ j : Fin N, |adjPerturb s v j|)
        ≤ (s.toSimpleGraph.degree v : ℝ) + edgeDensity N s * ((N : ℝ) - 1) := hsum_le
      _ ≤ 2 * edgeDensity N s * ((N : ℝ) - 1) + γt * edgeDensity N s * (N : ℝ) := by linarith
      _ ≤ 2 * edgeDensity N s * (N : ℝ) + γt * edgeDensity N s * (N : ℝ) := by
          have : 2 * edgeDensity N s * ((N : ℝ) - 1) ≤ 2 * edgeDensity N s * (N : ℝ) := by
            nlinarith
          linarith
      _ = (2 + γt) * edgeDensity N s * (N : ℝ) := by ring
  calc |((adjPerturb s) *ᵥ x) v|
      = |∑ j : Fin N, adjPerturb s v j * x j| := rfl
    _ ≤ ∑ j : Fin N, |adjPerturb s v j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |adjPerturb s v j| * |x j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin N, |adjPerturb s v j| * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
          (abs_nonneg _)
    _ = (∑ j : Fin N, |adjPerturb s v j|) * ‖x‖ := by rw [← Finset.sum_mul]
    _ ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hrow_l1 (norm_nonneg x)

/-- The `Y_v` term is `O(pN)`. -/
theorem abs_Y_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) (v : Fin N) :
    |((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) v -
        spinVec s v * ((adjPerturb s) *ᵥ spinVec s) v| ≤
      2 * (2 + γt) * edgeDensity N s * (N : ℝ) := by
  let x : Fin N → ℝ := fun j => 1 - spinVec s v * spinVec s j
  have heq :
      ((adjPerturb s) *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N) v -
          spinVec s v * ((adjPerturb s) *ᵥ spinVec s) v =
        ((adjPerturb s) *ᵥ x) v := by
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, x]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hx_norm : ‖x‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro j
    rw [Real.norm_eq_abs]
    have hv : |spinVec s v| = 1 := by
      unfold spinVec
      by_cases h1 : v ∈ s.ones <;> simp [h1]
    have hj : |spinVec s j| = 1 := by
      unfold spinVec
      by_cases h1 : j ∈ s.ones <;> simp [h1]
    calc |1 - spinVec s v * spinVec s j|
        ≤ |(1 : ℝ)| + |spinVec s v * spinVec s j| := abs_sub _ _
      _ = 1 + |spinVec s v| * |spinVec s j| := by rw [abs_one, abs_mul]
      _ = 2 := by rw [hv, hj]; norm_num
  have hcoeff : 0 ≤ (2 + γt) * edgeDensity N s * (N : ℝ) := by
    have h0 := abs_mulVec_adjPerturb_le h v (fun _ => (1 : ℝ))
    have h1 : ‖(fun _ : Fin N => (1 : ℝ))‖ = 1 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro _
        simp
      · simpa using norm_le_pi_norm (fun _ : Fin N => (1 : ℝ)) v
    rw [h1, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  rw [heq]
  calc |((adjPerturb s) *ᵥ x) v|
      ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * ‖x‖ := abs_mulVec_adjPerturb_le h v x
    _ ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hx_norm hcoeff
    _ = 2 * (2 + γt) * edgeDensity N s * (N : ℝ) := by ring

/-- The deterministic `E_A φ` row term is `O(pN)`. -/
theorem abs_EA_phi_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) (v : Fin N) :
    |((adjPerturb s) *ᵥ statePhiVec s) v| ≤
      2 * (2 + γt) * edgeDensity N s * (N : ℝ) := by
  have hNpos : 0 < N := Fin.pos v
  have hphi_norm : ‖statePhiVec s‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro j
    rw [Real.norm_eq_abs]
    exact abs_statePhiVec_le s hNpos j
  have hcoeff : 0 ≤ (2 + γt) * edgeDensity N s * (N : ℝ) := by
    have h0 := abs_mulVec_adjPerturb_le h v (fun _ => (1 : ℝ))
    have h1 : ‖(fun _ : Fin N => (1 : ℝ))‖ = 1 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro _
        simp
      · simpa using norm_le_pi_norm (fun _ : Fin N => (1 : ℝ)) v
    rw [h1, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  calc |((adjPerturb s) *ᵥ statePhiVec s) v|
      ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * ‖statePhiVec s‖ :=
        abs_mulVec_adjPerturb_le h v (statePhiVec s)
    _ ≤ (2 + γt) * edgeDensity N s * (N : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hphi_norm hcoeff
    _ = 2 * (2 + γt) * edgeDensity N s * (N : ℝ) := by ring

end OffendedVoterModel.Proof
