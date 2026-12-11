module

public import OffendedVoterModel.Proof.EpochBootstrap
public import OffendedVoterModel.Proof.SpinProduct
public import OffendedVoterModel.Foundations.Probability.Expect

open scoped BigOperators Matrix

public section

namespace OffendedVoterModel.Proof

/-!
# One-step conditional drift of the voter chain

Exact finite-sum expectations of the one-step voter kernel `stepPMF`. These are the
unconditional algebraic inputs to the Part B epoch estimate; no concentration is used.
-/

/-- The expected change of the surviving edge count in one voter step is `-(1-q)`. -/
theorem expect_stepPMF_edges_card {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => (t.edges.card : ℝ) - (s.edges.card : ℝ)) = -(1 - q) := by
  unfold stepPMF
  rw [dite_eq_left hne, OffendedVoterModel.Foundations.Probability.expect_uniformOfFinset_bind]
  trans ∑ _e ∈ s.discordantEdges, (s.discordantEdges.card : ℝ)⁻¹ * (-(1 - q))
  · apply Finset.sum_congr rfl
    intro e he
    congr 1
    have he' : e ∈ s.edges := (Finset.mem_filter.mp he).1
    rw [OffendedVoterModel.Foundations.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two]
    rw [OffendedVoterModel.Foundations.Probability.expect_pure, OffendedVoterModel.Foundations.Probability.expect_pure,
      OffendedVoterModel.Foundations.Probability.expect_pure]
    change q / 2 * (((s.adoptOne e).edges.card : ℝ) - (s.edges.card : ℝ)) +
        q / 2 * (((s.adoptZero e).edges.card : ℝ) - (s.edges.card : ℝ)) +
        (1 - q) * (((s.deleteEdge e).edges.card : ℝ) - (s.edges.card : ℝ)) = -(1 - q)
    have h1 : (s.adoptOne e).edges.card = s.edges.card := rfl
    have h0 : (s.adoptZero e).edges.card = s.edges.card := rfl
    have h2 : (s.deleteEdge e).edges.card = s.edges.card - 1 :=
      State.edges_card_deleteEdge s he'
    have hpos : 0 < s.edges.card := Finset.card_pos.mpr ⟨e, he'⟩
    rw [h1, h0, h2, Nat.cast_sub (by omega : 1 ≤ s.edges.card)]
    push_cast
    ring
  · rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have hcard : (s.discordantEdges.card : ℝ) ≠ 0 := by
      exact_mod_cast hne.card_pos.ne'
    field_simp

/-- The `0/1` adjacency matrix of the discordant edges. -/
@[expose] noncomputable def discAdjMatrix {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if s(i, j) ∈ s.discordantEdges then 1 else 0

private theorem adjMatrix_adoptOne {N : ℕ} (s : State N) (e : Sym2 (Fin N)) :
    adjMatrix (s.adoptOne e) = adjMatrix s := rfl

private theorem adjMatrix_adoptZero {N : ℕ} (s : State N) (e : Sym2 (Fin N)) :
    adjMatrix (s.adoptZero e) = adjMatrix s := rfl

private theorem adjMatrix_deleteEdge_apply {N : ℕ} (s : State N) {e : Sym2 (Fin N)}
    (he : e ∈ s.edges) (i j : Fin N) :
    adjMatrix (s.deleteEdge e) i j - adjMatrix s i j = if s(i, j) = e then -1 else 0 := by
  unfold adjMatrix State.deleteEdge
  dsimp only
  by_cases h : s(i, j) = e
  · subst h
    simp [he]
  · simp [Finset.mem_erase, h]

/-- Entrywise expected one-step change of the adjacency matrix. -/
theorem expect_stepPMF_adjMatrix_apply {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (i j : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => adjMatrix t i j - adjMatrix s i j) =
      -((1 - q) / (s.discordantEdges.card : ℝ)) * discAdjMatrix s i j := by
  unfold stepPMF
  rw [dite_eq_left hne, OffendedVoterModel.Foundations.Probability.expect_uniformOfFinset_bind]
  trans ∑ e ∈ s.discordantEdges,
      (s.discordantEdges.card : ℝ)⁻¹ * ((1 - q) * (if s(i, j) = e then (-1 : ℝ) else 0))
  · apply Finset.sum_congr rfl
    intro e he
    congr 1
    have he' : e ∈ s.edges := (Finset.mem_filter.mp he).1
    rw [OffendedVoterModel.Foundations.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two,
      OffendedVoterModel.Foundations.Probability.expect_pure, OffendedVoterModel.Foundations.Probability.expect_pure,
      OffendedVoterModel.Foundations.Probability.expect_pure]
    change q / 2 * (adjMatrix (s.adoptOne e) i j - adjMatrix s i j) +
        q / 2 * (adjMatrix (s.adoptZero e) i j - adjMatrix s i j) +
        (1 - q) * (adjMatrix (s.deleteEdge e) i j - adjMatrix s i j) = _
    rw [adjMatrix_adoptOne, adjMatrix_adoptZero, adjMatrix_deleteEdge_apply s he']
    ring
  · simp_rw [← mul_assoc, ← Finset.mul_sum]
    have hsum : ∑ e ∈ s.discordantEdges, (if s(i, j) = e then (-1 : ℝ) else 0) =
        -discAdjMatrix s i j := by
      rw [Finset.sum_ite_eq]
      unfold discAdjMatrix
      split_ifs <;> ring
    rw [hsum]
    ring

/-- The expected one-step change of the adjacency matrix (entrywise) is
`-((1 - q) / |D|) • discAdjMatrix s`. -/
theorem expect_stepPMF_adjMatrix {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    (fun i j => OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => adjMatrix t i j - adjMatrix s i j)) =
      -((1 - q) / (s.discordantEdges.card : ℝ)) • discAdjMatrix s := by
  ext i j
  exact expect_stepPMF_adjMatrix_apply q hq0 hq1 s hne i j

/-- The ±1 spin vector: +1 on `s.ones`, -1 elsewhere. -/
@[expose] noncomputable def spinVec {N : ℕ} (s : State N) : Fin N → ℝ :=
  fun i => if i ∈ s.ones then 1 else -1

/-- The spin-product matrix `s sᵀ`. -/
@[expose] noncomputable def spinProd {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => spinVec s i * spinVec s j

/-- The number of discordant edges incident to `i`. -/
@[expose] noncomputable def discDeg {N : ℕ} (s : State N) (i : Fin N) : ℝ :=
  ((s.discordantEdges.filter (fun e => i ∈ e)).card : ℝ)

private lemma spinVec_adoptOne {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.adoptOne e) i = if i ∈ e then 1 else spinVec s i := by
  unfold spinVec State.adoptOne
  by_cases hi : i ∈ e <;> simp [hi, Sym2.mem_toFinset]

private lemma spinVec_adoptZero {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.adoptZero e) i = if i ∈ e then -1 else spinVec s i := by
  unfold spinVec State.adoptZero
  by_cases hi : i ∈ e <;> simp [hi, Sym2.mem_toFinset]

private lemma spinVec_deleteEdge {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.deleteEdge e) i = spinVec s i := rfl

private lemma spinVec_mul_self {N : ℕ} (s : State N) (i : Fin N) :
    spinVec s i * spinVec s i = 1 := by
  unfold spinVec
  split_ifs <;> norm_num

private lemma spinVec_mul_of_discordant {N : ℕ} (s : State N) {i j : Fin N}
    (h : s(i, j) ∈ s.discordantEdges) :
    spinVec s i * spinVec s j = -1 := by
  have hd : s.isDiscordant s(i, j) = true := (Finset.mem_filter.mp h).2
  rw [State.isDiscordant_mk] at hd
  unfold spinVec
  by_cases hi : i ∈ s.ones <;> by_cases hj : j ∈ s.ones <;> simp [hi, hj] at hd ⊢

private lemma discDeg_eq_card_filter_neighbors {N : ℕ} (s : State N) (i : Fin N) :
    discDeg s i = ((Finset.univ.filter (fun j : Fin N => s(i, j) ∈ s.discordantEdges)).card : ℝ) := by
  unfold discDeg
  congr 1
  symm
  refine Finset.card_bij (fun j _ => s(i, j)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.2, Sym2.mem_mk_left i j⟩
  · intro j₁ _ j₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp he.2
    exact ⟨j, by simp [he.1], rfl⟩

/-- Key identity: `L s = 2 d_D s`. -/
lemma laplacian_mulVec_spinVec {N : ℕ} (s : State N) (i : Fin N) :
    (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i =
      2 * discDeg s i * spinVec s i := by
  have hL : (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i =
      ∑ j : Fin N, adjMatrix s i j * (spinVec s i - spinVec s j) := by
    simp only [OffendedVoterModel.Proof.SpinProduct.graphLaplacian, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul, mul_sub]
  rw [hL]
  have hterm : ∀ j : Fin N,
      adjMatrix s i j * (spinVec s i - spinVec s j) =
        if s(i, j) ∈ s.discordantEdges then 2 * spinVec s i else 0 := by
    intro j
    unfold adjMatrix State.discordantEdges
    by_cases he : s(i, j) ∈ s.edges
    · simp only [he, ↓reduceIte, one_mul, Finset.mem_filter, true_and]
      rw [State.isDiscordant_mk]
      unfold spinVec
      by_cases hi : i ∈ s.ones <;> by_cases hj : j ∈ s.ones <;> simp [hi, hj] <;> ring
    · simp [he, Finset.mem_filter]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    discDeg_eq_card_filter_neighbors]
  ring

/-- One-step spin-vector drift. -/
theorem expect_stepPMF_spinVec {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (i : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => spinVec t i - spinVec s i) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i := by
  unfold stepPMF
  rw [dite_eq_left hne, OffendedVoterModel.Foundations.Probability.expect_uniformOfFinset_bind]
  trans ∑ e ∈ s.discordantEdges,
      (s.discordantEdges.card : ℝ)⁻¹ * (if i ∈ e then -q * spinVec s i else 0)
  · apply Finset.sum_congr rfl
    intro e _
    congr 1
    rw [OffendedVoterModel.Foundations.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two,
      OffendedVoterModel.Foundations.Probability.expect_pure, OffendedVoterModel.Foundations.Probability.expect_pure,
      OffendedVoterModel.Foundations.Probability.expect_pure]
    change q / 2 * (spinVec (s.adoptOne e) i - spinVec s i) +
        q / 2 * (spinVec (s.adoptZero e) i - spinVec s i) +
        (1 - q) * (spinVec (s.deleteEdge e) i - spinVec s i) = _
    rw [spinVec_adoptOne, spinVec_adoptZero, spinVec_deleteEdge]
    split_ifs <;> ring
  · rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, laplacian_mulVec_spinVec]
    unfold discDeg
    ring

private lemma graphLaplacian_adjMatrix_symm {N : ℕ} (s : State N) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) i j =
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) j i := by
  simp only [OffendedVoterModel.Proof.SpinProduct.graphLaplacian, Matrix.sub_apply,
    Matrix.diagonal_apply, adjMatrix]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', Sym2.eq_swap]

/-- One-step spin-product drift. -/
theorem expect_stepPMF_spinProd {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => spinProd t - spinProd s) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) •
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s +
          spinProd s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) +
      ((2 * q) / (s.discordantEdges.card : ℝ)) •
        Matrix.diagonal (discDeg s) := by
  ext i j
  simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, Matrix.of_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hL1 : (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s) i j =
      2 * discDeg s i * spinVec s i * spinVec s j := by
    have hmul : (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s) i j =
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i * spinVec s j := by
      simp only [Matrix.mul_apply, spinProd, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, mul_assoc]
    rw [hmul, laplacian_mulVec_spinVec]
  have hL2 : (spinProd s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) i j =
      spinVec s i * (2 * discDeg s j * spinVec s j) := by
    have hmul : (spinProd s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) i j =
        spinVec s i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j := by
      simp only [Matrix.mul_apply, spinProd, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [graphLaplacian_adjMatrix_symm s k j]
      ring
    rw [hmul, laplacian_mulVec_spinVec]
  rw [hL1, hL2]
  unfold stepPMF
  rw [dite_eq_left hne, OffendedVoterModel.Foundations.Probability.expect_uniformOfFinset_bind]
  trans ∑ e ∈ s.discordantEdges,
      (s.discordantEdges.card : ℝ)⁻¹ *
        ((if i ∈ e then -q * spinVec s i * spinVec s j else 0) +
         (if j ∈ e then -q * spinVec s i * spinVec s j else 0) +
         (if i = j ∧ i ∈ e then 2 * q else 0))
  · apply Finset.sum_congr rfl
    intro e he
    congr 1
    rw [OffendedVoterModel.Foundations.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two,
      OffendedVoterModel.Foundations.Probability.expect_pure, OffendedVoterModel.Foundations.Probability.expect_pure,
      OffendedVoterModel.Foundations.Probability.expect_pure]
    change q / 2 * (spinVec (s.adoptOne e) i * spinVec (s.adoptOne e) j - spinVec s i * spinVec s j) +
        q / 2 * (spinVec (s.adoptZero e) i * spinVec (s.adoptZero e) j - spinVec s i * spinVec s j) +
        (1 - q) * (spinVec (s.deleteEdge e) i * spinVec (s.deleteEdge e) j - spinVec s i * spinVec s j) = _
    rw [spinVec_adoptOne, spinVec_adoptOne, spinVec_adoptZero, spinVec_adoptZero,
      spinVec_deleteEdge, spinVec_deleteEdge]
    by_cases hi : i ∈ e <;> by_cases hj : j ∈ e
    · by_cases hij : i = j
      · subst hij
        simp only [hi, ↓reduceIte, and_self]
        have hsq := spinVec_mul_self s i
        nlinarith
      · have he_eq : e = s(i, j) := by
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Sym2.mem_iff] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
            · exact (hij rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hij rfl).elim
        have hmul : spinVec s i * spinVec s j = -1 := by
          apply spinVec_mul_of_discordant s
          rwa [← he_eq]
        simp only [hi, hj, hij, false_and, ↓reduceIte]
        nlinarith
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, hj, hij, false_and, ↓reduceIte]
      ring
    · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [hi, hj, hij, false_and, ↓reduceIte]
      ring
    · simp only [hi, hj, and_false, ↓reduceIte]
      ring
  · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ e ∈ s.discordantEdges, (if i ∈ e then -q * spinVec s i * spinVec s j else 0) =
        discDeg s i * (-q * spinVec s i * spinVec s j) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    have h2 : ∑ e ∈ s.discordantEdges, (if j ∈ e then -q * spinVec s i * spinVec s j else 0) =
        discDeg s j * (-q * spinVec s i * spinVec s j) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    have h3 : ∑ e ∈ s.discordantEdges, (if i = j ∧ i ∈ e then 2 * q else 0) =
        if i = j then discDeg s i * (2 * q) else 0 := by
      by_cases hij : i = j
      · subst hij
        simp only [true_and, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        rfl
      · simp [hij]
    rw [h1, h2, h3]
    split_ifs <;> ring

/-- The orthogonal projection `I - (1/N) J` onto the zero-sum subspace. -/
@[expose] noncomputable def piPerp (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - (1 / (N : ℝ)) • (Matrix.of fun _ _ => (1 : ℝ))

/-- The centered spin-product matrix `Π_⊥ (s sᵀ) Π_⊥`. -/
@[expose] noncomputable def phiMatrix {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  piPerp N * spinProd s * piPerp N

lemma graphLaplacian_mul_piPerp {N : ℕ} (s : State N) (hN : 0 < N) :
    OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * piPerp N =
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) := by
  have _ := hN
  rw [piPerp, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hJ : OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *
      (Matrix.of fun _ _ => (1 : ℝ)) = 0 := by
    ext i j
    simpa [Matrix.mul_apply, mul_one] using
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian_row_sum (adjMatrix s) i
  rw [hJ, smul_zero, sub_zero]

lemma piPerp_mul_graphLaplacian {N : ℕ} (s : State N) (hN : 0 < N) :
    piPerp N * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) =
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) := by
  have _ := hN
  rw [piPerp, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have hJ : (Matrix.of fun _ _ => (1 : ℝ)) *
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
    have hsym : ∑ k : Fin N, OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) k j =
        ∑ k : Fin N, OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) j k :=
      Finset.sum_congr rfl fun k _ => graphLaplacian_adjMatrix_symm s k j
    rw [hsym, OffendedVoterModel.Proof.SpinProduct.graphLaplacian_row_sum]
  rw [hJ, smul_zero, sub_zero]

/-- One-step drift of the centered spin-product matrix `phiMatrix`. -/
theorem expect_stepPMF_phiMatrix {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 0 < N) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => phiMatrix t - phiMatrix s) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) •
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
          phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) +
      ((2 * q) / (s.discordantEdges.card : ℝ)) •
        (piPerp N * Matrix.diagonal (discDeg s) * piPerp N) := by
  have hsub : (fun t => phiMatrix t - phiMatrix s) =
      (fun t => piPerp N * (spinProd t - spinProd s) * piPerp N) := by
    funext t
    simp only [phiMatrix, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, OffendedVoterModel.Foundations.Probability.expectMatrix_mul_right,
    OffendedVoterModel.Foundations.Probability.expectMatrix_mul_left,
    expect_stepPMF_spinProd q hq0 hq1 s hne]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  congr 1
  rw [Matrix.mul_add, Matrix.add_mul]
  have hL1 : piPerp N * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s) * piPerp N =
      OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s := by
    calc piPerp N * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s) * piPerp N
        = (piPerp N * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) * spinProd s * piPerp N := by
            simp only [Matrix.mul_assoc]
      _ = OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s * piPerp N := by
            rw [piPerp_mul_graphLaplacian s hN]
      _ = (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * piPerp N) * spinProd s * piPerp N := by
            rw [graphLaplacian_mul_piPerp s hN]
      _ = OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s := by
            simp only [phiMatrix, Matrix.mul_assoc]
  have hL2 : piPerp N * (spinProd s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) * piPerp N =
      phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) := by
    calc piPerp N * (spinProd s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) * piPerp N
        = piPerp N * spinProd s * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * piPerp N) := by
            simp only [Matrix.mul_assoc]
      _ = piPerp N * spinProd s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) := by
            rw [graphLaplacian_mul_piPerp s hN]
      _ = piPerp N * spinProd s * (piPerp N * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) := by
            rw [piPerp_mul_graphLaplacian s hN]
      _ = phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) := by
            simp only [phiMatrix, Matrix.mul_assoc]
  rw [hL1, hL2]

/-- The mean spin of a voter state. -/
@[expose] noncomputable def stateMeanSpin {N : ℕ} (s : State N) : ℝ :=
  OffendedVoterModel.Proof.SpinProduct.meanSpin (spinVec s)

private lemma sum_graphLaplacian_mulVec_spinVec {N : ℕ} (s : State N) :
    ∑ i : Fin N, (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul]
  have hcol : ∑ i : Fin N, OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) i j = 0 := by
    have hsym : ∑ i : Fin N, OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) i j =
        ∑ i : Fin N, OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) j i :=
      Finset.sum_congr rfl fun i _ => graphLaplacian_adjMatrix_symm s i j
    rw [hsym, OffendedVoterModel.Proof.SpinProduct.graphLaplacian_row_sum]
  rw [hcol, zero_mul]

/-- The mean spin is a martingale: its expected one-step change is zero. -/
theorem expect_stepPMF_meanSpin {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => stateMeanSpin t - stateMeanSpin s) = 0 := by
  have hsub : (fun t => stateMeanSpin t - stateMeanSpin s) =
      (fun t => (N : ℝ)⁻¹ * ∑ i : Fin N, (spinVec t i - spinVec s i)) := by
    funext t
    simp only [stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin, ← mul_sub,
      Finset.sum_sub_distrib]
  rw [hsub, OffendedVoterModel.Foundations.Probability.expect_const_mul, OffendedVoterModel.Foundations.Probability.expect_sum]
  simp_rw [expect_stepPMF_spinVec q hq0 hq1 s hne]
  rw [← Finset.mul_sum, sum_graphLaplacian_mulVec_spinVec, mul_zero, mul_zero]

/-- The centered spin vector `φ = s - μ 1` of a voter state. -/
@[expose] noncomputable def statePhiVec {N : ℕ} (s : State N) : Fin N → ℝ :=
  OffendedVoterModel.Proof.SpinProduct.phiVec (spinVec s)

/-- The row-weighted spin-phi inner product `s_v * (a · φ)`. -/
@[expose] noncomputable def rowZ {N : ℕ} (a : Fin N → ℝ) (v : Fin N) (s : State N) : ℝ :=
  spinVec s v * (∑ i, a i * statePhiVec s i)

private lemma statePhiVec_apply {N : ℕ} (s : State N) (i : Fin N) :
    statePhiVec s i = spinVec s i - stateMeanSpin s := by
  simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
    OffendedVoterModel.Proof.SpinProduct.onesVec]

private lemma laplacian_mulVec_statePhiVec {N : ℕ} (s : State N) (i : Fin N) :
    (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i =
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i := by
  simp only [Matrix.mulVec, dotProduct, statePhiVec_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, OffendedVoterModel.Proof.SpinProduct.graphLaplacian_row_sum, zero_mul, sub_zero]

private lemma expect_stepPMF_spinVec_mul {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (i j : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => spinVec t i * spinVec t j - spinVec s i * spinVec s j) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) *
        ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i * spinVec s j +
         spinVec s i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j) +
      ((2 * q) / (s.discordantEdges.card : ℝ)) * (if i = j then discDeg s i else 0) := by
  have h := congr_fun (congr_fun (expect_stepPMF_spinProd q hq0 hq1 s hne) i) j
  simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, Matrix.of_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply] at h
  have hL1 : (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * spinProd s) i j =
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i * spinVec s j := by
    simp only [Matrix.mul_apply, spinProd, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  have hL2 : (spinProd s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)) i j =
      spinVec s i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j := by
    simp only [Matrix.mul_apply, spinProd, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [graphLaplacian_adjMatrix_symm s k j]
    ring
  rw [hL1, hL2] at h
  simpa [spinProd] using h

private lemma sum_discDeg {N : ℕ} (s : State N) :
    ∑ i : Fin N, discDeg s i = 2 * (s.discordantEdges.card : ℝ) := by
  have h1 : ∀ i : Fin N, discDeg s i =
      ∑ e ∈ s.discordantEdges, (if i ∈ e then (1 : ℝ) else 0) := by
    intro i
    unfold discDeg
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ s.discordantEdges,
      ∑ i : Fin N, (if i ∈ e then (1 : ℝ) else 0) = 2 := by
    intro e he
    have hd : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      rw [State.isDiscordant_mk] at hd
      have huv : u ≠ v := by
        intro h
        subst h
        simp at hd
      have hset : Finset.univ.filter (fun i : Fin N => i ∈ s(u, v)) = {u, v} := by
        ext i
        simp [Sym2.mem_iff]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, hset, Finset.card_pair huv]
      norm_num
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  ring

/-- One-step drift of the mean-phi product `μ * φ_i`. -/
theorem expect_stepPMF_muPhi {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 0 < N) (i : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i +
      ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
        (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)) := by
  have hdecomp : ∀ t : State N,
      stateMeanSpin t * statePhiVec t i =
        (N : ℝ)⁻¹ * (∑ j : Fin N, spinVec t j * spinVec t i) -
        ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * (∑ j : Fin N, ∑ k : Fin N, spinVec t j * spinVec t k) := by
    intro t
    rw [statePhiVec_apply, mul_sub]
    simp only [stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin]
    have h1 : (N : ℝ)⁻¹ * (∑ j : Fin N, spinVec t j) * spinVec t i =
        (N : ℝ)⁻¹ * ∑ j : Fin N, spinVec t j * spinVec t i := by
      rw [mul_assoc, Finset.sum_mul]
    have h2 : ((N : ℝ)⁻¹ * ∑ j : Fin N, spinVec t j) * ((N : ℝ)⁻¹ * ∑ k : Fin N, spinVec t k) =
        ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ j : Fin N, ∑ k : Fin N, spinVec t j * spinVec t k := by
      rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    rw [h1, h2]
  have hsub : (fun t => stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i) =
      (fun t =>
        (N : ℝ)⁻¹ * (∑ j : Fin N, (spinVec t j * spinVec t i - spinVec s j * spinVec s i)) +
        (-((N : ℝ)⁻¹ * (N : ℝ)⁻¹)) *
          (∑ j : Fin N, ∑ k : Fin N, (spinVec t j * spinVec t k - spinVec s j * spinVec s k))) := by
    funext t
    rw [hdecomp t, hdecomp s]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  have hexp_add : ∀ (f g : State N → ℝ),
      OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s) (fun t => f t + g t) =
        OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s) f +
        OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s) g := by
    intro f g
    have h := OffendedVoterModel.Foundations.Probability.expect_sum (stepPMF q hq0 hq1 s)
      (fun b : Bool => if b then g else f)
    simpa [Fintype.sum_bool, add_comm] using h
  rw [hexp_add, OffendedVoterModel.Foundations.Probability.expect_const_mul,
    OffendedVoterModel.Foundations.Probability.expect_const_mul, OffendedVoterModel.Foundations.Probability.expect_sum,
    OffendedVoterModel.Foundations.Probability.expect_sum]
  simp_rw [OffendedVoterModel.Foundations.Probability.expect_sum, expect_stepPMF_spinVec_mul q hq0 hq1 s hne]
  have hterm1 :
      ∑ j : Fin N,
        (-(q / (2 * (s.discordantEdges.card : ℝ))) *
          ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j * spinVec s i +
           spinVec s j * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i) +
         (2 * q) / (s.discordantEdges.card : ℝ) * (if j = i then discDeg s j else 0)) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) *
        ((∑ j : Fin N, spinVec s j) *
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i) +
      (2 * q) / (s.discordantEdges.card : ℝ) * discDeg s i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, sum_graphLaplacian_mulVec_spinVec, zero_mul, zero_add]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm2 :
      ∑ j : Fin N, ∑ k : Fin N,
        (-(q / (2 * (s.discordantEdges.card : ℝ))) *
          ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j * spinVec s k +
           spinVec s j * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) k) +
         (2 * q) / (s.discordantEdges.card : ℝ) * (if j = k then discDeg s j else 0)) =
      (2 * q) / (s.discordantEdges.card : ℝ) * (2 * (s.discordantEdges.card : ℝ)) := by
    have hinner : ∀ j : Fin N,
        ∑ k : Fin N,
          (-(q / (2 * (s.discordantEdges.card : ℝ))) *
            ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j * spinVec s k +
             spinVec s j * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) k) +
           (2 * q) / (s.discordantEdges.card : ℝ) * (if j = k then discDeg s j else 0)) =
        -(q / (2 * (s.discordantEdges.card : ℝ))) *
          ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) j *
            ∑ k : Fin N, spinVec s k) +
        (2 * q) / (s.discordantEdges.card : ℝ) * discDeg s j := by
      intro j
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, sum_graphLaplacian_mulVec_spinVec, mul_zero, add_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_graphLaplacian_mulVec_spinVec, zero_mul, mul_zero, zero_add, sum_discDeg]
  rw [hterm1, hterm2, laplacian_mulVec_statePhiVec]
  simp only [stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd0 : (s.discordantEdges.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  field_simp
  ring

/-- One-step drift of the row-weighted spin-phi inner product `rowZ`. -/
theorem expect_stepPMF_rowZ {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 0 < N)
    (a : Fin N → ℝ) (v : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => rowZ a v t - rowZ a v s) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) *
        (spinVec s v * (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i)
         + (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v * (∑ i, a i * statePhiVec s i)) +
      ((2 * q) / (s.discordantEdges.card : ℝ)) *
        discDeg s v * (a v - (1 / (N : ℝ)) * ∑ i, a i) := by
  have _ := hN
  let c : Fin N → ℝ := fun i => a i - (1 / (N : ℝ)) * ∑ j : Fin N, a j
  have hrowZ : ∀ t : State N, rowZ a v t = ∑ i : Fin N, c i * (spinVec t v * spinVec t i) := by
    intro t
    simp only [rowZ, c, statePhiVec_apply, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin,
      mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; ring
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro i _
      ring
  have hsub : (fun t => rowZ a v t - rowZ a v s) =
      (fun t => ∑ i : Fin N, c i * (spinVec t v * spinVec t i - spinVec s v * spinVec s i)) := by
    funext t
    rw [hrowZ t, hrowZ s, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsub, OffendedVoterModel.Foundations.Probability.expect_sum]
  simp_rw [OffendedVoterModel.Foundations.Probability.expect_const_mul, expect_stepPMF_spinVec_mul q hq0 hq1 s hne]
  have hsplit :
      ∑ i : Fin N,
        c i * (-(q / (2 * (s.discordantEdges.card : ℝ))) *
          ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) v * spinVec s i +
           spinVec s v * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i) +
         (2 * q) / (s.discordantEdges.card : ℝ) * (if v = i then discDeg s v else 0)) =
      -(q / (2 * (s.discordantEdges.card : ℝ))) *
        ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) v *
          (∑ i : Fin N, c i * spinVec s i) +
         spinVec s v *
          (∑ i : Fin N, c i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i)) +
      (2 * q) / (s.discordantEdges.card : ℝ) * discDeg s v * c v := by
    have h1 : ∀ i : Fin N,
        c i * (-(q / (2 * (s.discordantEdges.card : ℝ))) *
          ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) v * spinVec s i +
           spinVec s v * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i) +
         (2 * q) / (s.discordantEdges.card : ℝ) * (if v = i then discDeg s v else 0)) =
        -(q / (2 * (s.discordantEdges.card : ℝ))) *
          ((OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) v * (c i * spinVec s i) +
           spinVec s v * (c i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i)) +
        (if v = i then (2 * q) / (s.discordantEdges.card : ℝ) * discDeg s v * c i else 0) := by
      intro i
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hsplit]
  have hc_s : ∑ i : Fin N, c i * spinVec s i = ∑ i : Fin N, a i * statePhiVec s i := by
    simp only [c, statePhiVec_apply, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin,
      sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hc_Ls :
      ∑ i : Fin N, c i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ spinVec s) i =
      ∑ i : Fin N, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i := by
    simp only [c, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_graphLaplacian_mulVec_spinVec, mul_zero, sub_zero, laplacian_mulVec_statePhiVec]
  rw [hc_s, hc_Ls, ← laplacian_mulVec_statePhiVec]
  simp only [c]
  ring

end OffendedVoterModel.Proof
