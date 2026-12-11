module

public import OffendedVoterModel.Proof.EpochStructure
public import OffendedVoterModel.Proof.EpochVariation

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-- The adjacency matrix of a single edge. -/
@[expose] noncomputable def edgeMat {N : ℕ} (e : Sym2 (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if s(i, j) = e then 1 else 0

set_option linter.unusedVariables false in
/-- The edge part of the centered-adjacency increment: the one-step adjacency change with
the density change removed. -/
@[expose] noncomputable def incAEdge {N : ℕ} (q : ℝ) (s t : State N) : Matrix (Fin N) (Fin N) ℝ :=
  (adjMatrix t - adjMatrix s) - (edgeDensity N t - edgeDensity N s) • onesMatrix N

/-- `incA` is the edge part plus the state-dependent drift. -/
theorem incA_eq_incAEdge_add {N : ℕ} (q : ℝ) (s t : State N) :
    incA q s t = incAEdge q s t +
      ((1 - q) / (s.discordantEdges.card : ℝ)) •
        (discAdjMatrix s -
          ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N) := rfl

/-- Each single-edge matrix squares to the diagonal indicator of its two endpoints. -/
theorem edgeMat_mul_self {N : ℕ} (e : Sym2 (Fin N)) :
    edgeMat e * edgeMat e = Matrix.diagonal (fun i : Fin N => if i ∈ e.toFinset then (1:ℝ) else 0) := by
  ext i j
  simp only [Matrix.mul_apply, edgeMat, Matrix.diagonal_apply, Sym2.mem_toFinset]
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      have hterm : ∀ k : Fin N,
          (if s(i, k) = s(a, a) then (1 : ℝ) else 0) *
            (if s(k, j) = s(a, a) then (1 : ℝ) else 0) =
          if k = a then (if i = a ∧ j = a then 1 else 0) else 0 := by
        intro k
        simp only [Sym2.eq_iff]
        by_cases hk : k = a <;> by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hk, hi, hj]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp [Sym2.mem_iff]
      · simp [hij]
        intro hi hj
        exact hij (hi.trans hj.symm)
    · have hterm : ∀ k : Fin N,
          (if s(i, k) = s(a, b) then (1 : ℝ) else 0) *
            (if s(k, j) = s(a, b) then (1 : ℝ) else 0) =
          (if k = b then (if i = a ∧ j = a then (1 : ℝ) else 0) else 0) +
          (if k = a then (if i = b ∧ j = b then (1 : ℝ) else 0) else 0) := by
        intro k
        simp only [Sym2.eq_iff]
        by_cases hka : k = a <;> by_cases hkb : k = b <;>
          by_cases hia : i = a <;> by_cases hib : i = b <;>
          by_cases hja : j = a <;> by_cases hjb : j = b <;>
          simp [hka, hkb, hia, hib, hja, hjb, hab, Ne.symm hab]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        by_cases hia : i = a <;> by_cases hib : i = b <;>
          simp [hia, hib, hab, Ne.symm hab, Sym2.mem_iff]
      · have h1 : ¬(i = a ∧ j = a) := fun ⟨hi, hj⟩ => hij (hi.trans hj.symm)
        have h2 : ¬(i = b ∧ j = b) := fun ⟨hi, hj⟩ => hij (hi.trans hj.symm)
        simp [hij, h1, h2]

/-- The sum of the squared single-edge matrices over the discordant edges is the diagonal
of the discordant degrees. -/
theorem sum_edgeMat_sq {N : ℕ} (s : State N) :
    ∑ e ∈ s.discordantEdges, edgeMat e * edgeMat e =
      Matrix.diagonal (discDeg s) := by
  simp_rw [edgeMat_mul_self]
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Sym2.mem_toFinset, discDeg]
    rw [Finset.sum_boole]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The sum of the single-edge matrices is the discordant adjacency matrix. -/
theorem sum_edgeMat {N : ℕ} (s : State N) :
    ∑ e ∈ s.discordantEdges, edgeMat e = discAdjMatrix s := by
  ext i j
  rw [Matrix.sum_apply]
  unfold edgeMat discAdjMatrix
  rw [Finset.sum_ite_eq]

/-- Every single-edge matrix has spectral norm at most one. -/
theorem norm_edgeMat_le_one {N : ℕ} (e : Sym2 (Fin N)) : ‖edgeMat e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  change ∑ i : Fin N, (∑ j : Fin N, edgeMat e i j * x j) ^ 2 ≤ ∑ i : Fin N, (x i) ^ 2
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      have hrow : ∀ i : Fin N,
          (∑ j : Fin N, edgeMat s(a, a) i j * x j) ^ 2 =
            if i = a then (x a) ^ 2 else 0 := by
        intro i
        have hinner : ∀ j : Fin N,
            edgeMat s(a, a) i j * x j = if j = a then (if i = a then x a else 0) else 0 := by
          intro j
          unfold edgeMat
          simp only [Sym2.eq_iff]
          by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]
        simp_rw [hinner]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        split_ifs <;> simp
      simp_rw [hrow]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ a)
    · have hrow : ∀ i : Fin N,
          (∑ j : Fin N, edgeMat s(a, b) i j * x j) ^ 2 =
            (if i = a then (x b) ^ 2 else 0) + (if i = b then (x a) ^ 2 else 0) := by
        intro i
        have hinner : ∀ j : Fin N,
            edgeMat s(a, b) i j * x j =
              (if j = b then (if i = a then x b else 0) else 0) +
              (if j = a then (if i = b then x a else 0) else 0) := by
          intro j
          unfold edgeMat
          simp only [Sym2.eq_iff]
          by_cases hia : i = a <;> by_cases hib : i = b <;>
            by_cases hja : j = a <;> by_cases hjb : j = b <;>
            simp [hia, hib, hja, hjb, hab, Ne.symm hab]
        simp_rw [hinner, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hia : i = a <;> by_cases hib : i = b <;>
          simp [hia, hib, hab, Ne.symm hab]
      simp_rw [hrow, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpair : (x b) ^ 2 + (x a) ^ 2 = ∑ i ∈ ({a, b} : Finset (Fin N)), (x i) ^ 2 := by
        rw [Finset.sum_pair hab, add_comm]
      rw [hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)

/-- The all-ones matrix squares to `N` times itself. -/
theorem onesMatrix_mul_self {N : ℕ} :
    onesMatrix N * onesMatrix N = (N : ℝ) • onesMatrix N := by
  ext i j
  simp [onesMatrix, Matrix.mul_apply]

private theorem incAEdge_adoptOne {N : ℕ} (q : ℝ) (s : State N) (e : Sym2 (Fin N)) :
    incAEdge q s (s.adoptOne e) = 0 := by
  unfold incAEdge
  have h1 : adjMatrix (s.adoptOne e) = adjMatrix s := rfl
  have h2 : edgeDensity N (s.adoptOne e) = edgeDensity N s := rfl
  rw [h1, h2]
  simp

private theorem incAEdge_adoptZero {N : ℕ} (q : ℝ) (s : State N) (e : Sym2 (Fin N)) :
    incAEdge q s (s.adoptZero e) = 0 := by
  unfold incAEdge
  have h1 : adjMatrix (s.adoptZero e) = adjMatrix s := rfl
  have h2 : edgeDensity N (s.adoptZero e) = edgeDensity N s := rfl
  rw [h1, h2]
  simp

private theorem incAEdge_deleteEdge {N : ℕ} (q : ℝ) (s : State N) {e : Sym2 (Fin N)}
    (he : e ∈ s.edges) :
    incAEdge q s (s.deleteEdge e) =
      -(edgeMat e - (1 / (Nat.choose N 2 : ℝ)) • onesMatrix N) := by
  ext i j
  simp only [incAEdge, edgeMat, onesMatrix, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  have hadj : adjMatrix (s.deleteEdge e) i j - adjMatrix s i j =
      if s(i, j) = e then (-1 : ℝ) else 0 := by
    unfold adjMatrix State.deleteEdge
    dsimp only
    by_cases h : s(i, j) = e
    · subst h; simp [he]
    · simp [Finset.mem_erase, h]
  have hdens : edgeDensity N (s.deleteEdge e) - edgeDensity N s =
      -(1 / (Nat.choose N 2 : ℝ)) := by
    rw [edgeDensity_sub, State.edges_card_deleteEdge s he]
    have hpos : 0 < s.edges.card := Finset.card_pos.mpr ⟨e, he⟩
    rw [Nat.cast_sub (by omega : 1 ≤ s.edges.card)]
    push_cast
    ring
  rw [hadj, hdens]
  split_ifs <;> ring

/-- **Exact one-step second moment of the edge part.** Conditional on the state, the
centered adjacency-change matrix has second moment the average of the squared shifted
single-edge matrices, weighted by the deletion probability. -/
theorem expectMatrix_incAEdge_sq {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => incAEdge q s t * incAEdge q s t) =
      ((1 - q) / (s.discordantEdges.card : ℝ)) •
        ∑ e ∈ s.discordantEdges,
          (edgeMat e - (1 / (Nat.choose N 2 : ℝ)) • onesMatrix N) *
            (edgeMat e - (1 / (Nat.choose N 2 : ℝ)) • onesMatrix N) := by
  have _ := hN
  ext i j
  change OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => (incAEdge q s t * incAEdge q s t) i j) = _
  unfold stepPMF
  rw [dite_eq_left hne, OffendedVoterModel.Foundations.Probability.expect_uniformOfFinset_bind]
  trans ∑ e ∈ s.discordantEdges,
      (s.discordantEdges.card : ℝ)⁻¹ *
        ((1 - q) *
          ((edgeMat e - (1 / (Nat.choose N 2 : ℝ)) • onesMatrix N) *
            (edgeMat e - (1 / (Nat.choose N 2 : ℝ)) • onesMatrix N)) i j)
  · apply Finset.sum_congr rfl
    intro e he
    congr 1
    have he' : e ∈ s.edges := (Finset.mem_filter.mp he).1
    rw [OffendedVoterModel.Foundations.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two,
      OffendedVoterModel.Foundations.Probability.expect_pure, OffendedVoterModel.Foundations.Probability.expect_pure,
      OffendedVoterModel.Foundations.Probability.expect_pure]
    change q / 2 * (incAEdge q s (s.adoptOne e) * incAEdge q s (s.adoptOne e)) i j +
        q / 2 * (incAEdge q s (s.adoptZero e) * incAEdge q s (s.adoptZero e)) i j +
        (1 - q) * (incAEdge q s (s.deleteEdge e) * incAEdge q s (s.deleteEdge e)) i j = _
    rw [incAEdge_adoptOne, incAEdge_adoptZero, incAEdge_deleteEdge q s he',
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp
  · simp_rw [← mul_assoc, ← Finset.mul_sum]
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    ring

private theorem norm_onesMatrix_le {N : ℕ} : ‖onesMatrix N‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius (onesMatrix N)).trans ?_
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  simp [onesMatrix, sq]

private theorem norm_discAdjMatrix_le_N {N : ℕ} (s : State N) :
    ‖discAdjMatrix s‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius (discAdjMatrix s)).trans ?_
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  calc
    ∑ i : Fin N, ∑ j : Fin N, (discAdjMatrix s i j) ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          unfold discAdjMatrix
          split_ifs <;> norm_num
    _ = (N : ℝ) ^ 2 := by simp [sq]

private theorem discDeg_le_N {N : ℕ} (s : State N) (i : Fin N) :
    discDeg s i ≤ (N : ℝ) := by
  have hcard : (s.discordantEdges.filter (fun e => i ∈ e)).card ≤ N := by
    have hinj : ∀ e ∈ s.discordantEdges.filter (fun e => i ∈ e),
        ∃ j : Fin N, s(i, j) = e := by
      intro e he
      have hi : i ∈ e := (Finset.mem_filter.mp he).2
      rcases Sym2.mem_iff_exists.mp hi with ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    choose f hf using hinj
    have hle : (s.discordantEdges.filter (fun e => i ∈ e)).card ≤ (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ s.discordantEdges.filter (fun e => i ∈ e) then f e h else i)
        (fun _ _ => Finset.mem_univ _) ?_
      intro e₁ he₁ e₂ he₂ hfeq
      have h1 : e₁ ∈ s.discordantEdges.filter (fun e => i ∈ e) := Finset.mem_coe.mp he₁
      have h2 : e₂ ∈ s.discordantEdges.filter (fun e => i ∈ e) := Finset.mem_coe.mp he₂
      simp only [h1, h2, ↓reduceDIte] at hfeq
      rw [← hf e₁ h1, ← hf e₂ h2, hfeq]
    simpa using hle
  unfold discDeg
  exact_mod_cast hcard

private theorem sum_discAdjMatrix_eq {N : ℕ} (s : State N) :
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

private theorem discCard_le_choose {N : ℕ} (s : State N) :
    (s.discordantEdges.card : ℝ) ≤ (Nat.choose N 2 : ℝ) := by
  have h2C : 2 * (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have hnat : 2 * Nat.choose N 2 = N * (N - 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
      omega
    cases N with
    | zero => simp
    | succ n =>
      have : (2 * Nat.choose (n + 1) 2 : ℝ) = ((n + 1) * n : ℕ) := by exact_mod_cast hnat
      push_cast at this ⊢
      linarith
  have hsum_le : 2 * (s.discordantEdges.card : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) := by
    rw [← sum_discAdjMatrix_eq s]
    have hdiag : ∀ i : Fin N, discAdjMatrix s i i = 0 := by
      intro i
      unfold discAdjMatrix
      have hnot : s(i, i) ∉ s.discordantEdges := by
        intro hmem
        exact s.loopless s(i, i) (Finset.mem_filter.mp hmem).1 (Sym2.mk_isDiag_iff.mpr rfl)
      simp [hnot]
    have hrow : ∀ i : Fin N, ∑ j : Fin N, discAdjMatrix s i j ≤ (N : ℝ) - 1 := by
      intro i
      calc ∑ j : Fin N, discAdjMatrix s i j
          ≤ ∑ j : Fin N, (if j = i then (0 : ℝ) else 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hji : j = i
            · subst hji; simp [hdiag]
            · simp only [hji, ↓reduceIte]
              unfold discAdjMatrix
              split_ifs <;> norm_num
        _ = (N : ℝ) - 1 := by
            have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (Fin.pos i).ne'
            simp [Finset.sum_ite, Finset.filter_ne', Nat.cast_sub hNpos]
    calc ∑ i : Fin N, ∑ j : Fin N, discAdjMatrix s i j
        ≤ ∑ _i : Fin N, ((N : ℝ) - 1) := Finset.sum_le_sum fun i _ => hrow i
      _ = (N : ℝ) * ((N : ℝ) - 1) := by simp; ring
  linarith

private theorem norm_discAdjMatrix_mul_onesMatrix_le {N : ℕ} (s : State N) :
    ‖discAdjMatrix s * onesMatrix N‖ ≤ 2 * (s.discordantEdges.card : ℝ) * (N : ℝ) := by
  refine (l2_opNorm_le_sum_abs _).trans ?_
  have hentry : ∀ i j : Fin N,
      |(discAdjMatrix s * onesMatrix N) i j| = ∑ k : Fin N, discAdjMatrix s i k := by
    intro i j
    simp only [Matrix.mul_apply, onesMatrix, Matrix.of_apply, mul_one]
    exact abs_of_nonneg (Finset.sum_nonneg fun k _ => by unfold discAdjMatrix; split_ifs <;> norm_num)
  simp_rw [hentry]
  have hsum : (∑ i : Fin N, ∑ _j : Fin N, ∑ k : Fin N, discAdjMatrix s i k) =
      2 * (s.discordantEdges.card : ℝ) * (N : ℝ) := by
    calc ∑ i : Fin N, ∑ _j : Fin N, ∑ k : Fin N, discAdjMatrix s i k
        = ∑ i : Fin N, (N : ℝ) * ∑ k : Fin N, discAdjMatrix s i k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
      _ = (N : ℝ) * ∑ i : Fin N, ∑ k : Fin N, discAdjMatrix s i k := by
          rw [← Finset.mul_sum]
      _ = 2 * (s.discordantEdges.card : ℝ) * (N : ℝ) := by
          rw [sum_discAdjMatrix_eq s]; ring
  exact hsum.le

private theorem norm_onesMatrix_mul_discAdjMatrix_le {N : ℕ} (s : State N) :
    ‖onesMatrix N * discAdjMatrix s‖ ≤ 2 * (s.discordantEdges.card : ℝ) * (N : ℝ) := by
  refine (l2_opNorm_le_sum_abs _).trans ?_
  have hentry : ∀ i j : Fin N,
      |(onesMatrix N * discAdjMatrix s) i j| = ∑ k : Fin N, discAdjMatrix s k j := by
    intro i j
    simp only [Matrix.mul_apply, onesMatrix, Matrix.of_apply, one_mul]
    exact abs_of_nonneg (Finset.sum_nonneg fun k _ => by unfold discAdjMatrix; split_ifs <;> norm_num)
  simp_rw [hentry]
  have hsum : (∑ _i : Fin N, ∑ j : Fin N, ∑ k : Fin N, discAdjMatrix s k j) =
      2 * (s.discordantEdges.card : ℝ) * (N : ℝ) := by
    calc ∑ _i : Fin N, ∑ j : Fin N, ∑ k : Fin N, discAdjMatrix s k j
        = (N : ℝ) * ∑ j : Fin N, ∑ k : Fin N, discAdjMatrix s k j := by
          simp
      _ = (N : ℝ) * ∑ k : Fin N, ∑ j : Fin N, discAdjMatrix s k j := by
          rw [Finset.sum_comm]
      _ = 2 * (s.discordantEdges.card : ℝ) * (N : ℝ) := by
          rw [sum_discAdjMatrix_eq s]; ring
  exact hsum.le

private theorem norm_expectMatrix_incAEdge_sq_le_seven {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => incAEdge q s t * incAEdge q s t)‖ ≤
      7 * (N : ℝ) / (s.discordantEdges.card : ℝ) := by
  rw [expectMatrix_incAEdge_sq q hq0 hq1 s hne hN]
  set d : ℝ := (s.discordantEdges.card : ℝ)
  set C : ℝ := (Nat.choose N 2 : ℝ)
  set J : Matrix (Fin N) (Fin N) ℝ := onesMatrix N
  have hd_pos : 0 < d := Nat.cast_pos.mpr hne.card_pos
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hN)
  have hd_le_C : d ≤ C := discCard_le_choose s
  have hN_div_C : (N : ℝ) / C ≤ 2 := by
    rw [div_le_iff₀ hC_pos]
    have h2C : 2 * C = (N : ℝ) * ((N : ℝ) - 1) := by
      have hnat : 2 * Nat.choose N 2 = N * (N - 1) := by
        rw [Nat.choose_two_right]
        have hdvd : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
        omega
      cases N with
      | zero => omega
      | succ n =>
        have : (2 * Nat.choose (n + 1) 2 : ℝ) = ((n + 1) * n : ℕ) := by exact_mod_cast hnat
        push_cast at this ⊢
        linarith
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hexpand :
      ∑ e ∈ s.discordantEdges, (edgeMat e - (1 / C) • J) * (edgeMat e - (1 / C) • J) =
        Matrix.diagonal (discDeg s) -
          (1 / C) • (discAdjMatrix s * J) -
          (1 / C) • (J * discAdjMatrix s) +
          (d * (N : ℝ) / C ^ 2) • J := by
    have hterm : ∀ e ∈ s.discordantEdges,
        (edgeMat e - (1 / C) • J) * (edgeMat e - (1 / C) • J) =
          edgeMat e * edgeMat e - (1 / C) • (edgeMat e * J) - (1 / C) • (J * edgeMat e) +
            ((1 / C) * (1 / C) * (N : ℝ)) • J := by
      intro e _
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, onesMatrix_mul_self, smul_smul, smul_smul]
      change edgeMat e * edgeMat e - (1 / C) • (edgeMat e * J) -
        ((1 / C) • (J * edgeMat e) - (1 / C * (1 / C) * (N : ℝ)) • J) = _
      abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, sum_edgeMat_sq, ← Finset.smul_sum, ← Finset.smul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMat, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    ring
  rw [hexpand, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hd_pos.le)]
  have h1 : ‖Matrix.diagonal (discDeg s)‖ ≤ (N : ℝ) := by
    rw [Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact discDeg_le_N s i
  have h2 : ‖(1 / C) • (discAdjMatrix s * J)‖ ≤ 2 * (N : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / C) * ‖discAdjMatrix s * J‖
        ≤ (1 / C) * (2 * d * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_discAdjMatrix_mul_onesMatrix_le s) (by positivity)
      _ = 2 * (d / C) * (N : ℝ) := by ring
      _ ≤ 2 * 1 * (N : ℝ) := by
          gcongr
          exact (div_le_one hC_pos).mpr hd_le_C
      _ = 2 * (N : ℝ) := by ring
  have h3 : ‖(1 / C) • (J * discAdjMatrix s)‖ ≤ 2 * (N : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / C) * ‖J * discAdjMatrix s‖
        ≤ (1 / C) * (2 * d * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_onesMatrix_mul_discAdjMatrix_le s) (by positivity)
      _ = 2 * (d / C) * (N : ℝ) := by ring
      _ ≤ 2 * 1 * (N : ℝ) := by
          gcongr
          exact (div_le_one hC_pos).mpr hd_le_C
      _ = 2 * (N : ℝ) := by ring
  have h4 : ‖(d * (N : ℝ) / C ^ 2) • J‖ ≤ 2 * (N : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (d * (N : ℝ) / C ^ 2) * ‖J‖
        ≤ (d * (N : ℝ) / C ^ 2) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left norm_onesMatrix_le (by positivity)
      _ = (d / C) * ((N : ℝ) / C) * (N : ℝ) := by ring
      _ ≤ 1 * 2 * (N : ℝ) := by
          have hdC : d / C ≤ 1 := (div_le_one hC_pos).mpr hd_le_C
          gcongr
      _ = 2 * (N : ℝ) := by ring
  have hsum_norm :
      ‖Matrix.diagonal (discDeg s) - (1 / C) • (discAdjMatrix s * J) -
        (1 / C) • (J * discAdjMatrix s) + (d * (N : ℝ) / C ^ 2) • J‖ ≤ 7 * (N : ℝ) := by
    have ha := norm_add_le
      (Matrix.diagonal (discDeg s) - (1 / C) • (discAdjMatrix s * J) - (1 / C) • (J * discAdjMatrix s))
      ((d * (N : ℝ) / C ^ 2) • J)
    have hb := norm_sub_le
      (Matrix.diagonal (discDeg s) - (1 / C) • (discAdjMatrix s * J))
      ((1 / C) • (J * discAdjMatrix s))
    have hc := norm_sub_le
      (Matrix.diagonal (discDeg s))
      ((1 / C) • (discAdjMatrix s * J))
    linarith
  calc (1 - q) / d *
      ‖Matrix.diagonal (discDeg s) - (1 / C) • (discAdjMatrix s * J) -
        (1 / C) • (J * discAdjMatrix s) + (d * (N : ℝ) / C ^ 2) • J‖
      ≤ (1 - q) / d * (7 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_norm (div_nonneg (by linarith) hd_pos.le)
    _ ≤ (1 / d) * (7 * (N : ℝ)) := by
        gcongr
        linarith
    _ = 7 * (N : ℝ) / d := by ring

/-- **The one-step second moment is `O(N/d)`.** -/
theorem norm_expectMatrix_incAEdge_sq_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => incAEdge q s t * incAEdge q s t)‖ ≤
      16 * (N : ℝ) / (s.discordantEdges.card : ℝ) := by
  refine (norm_expectMatrix_incAEdge_sq_le_seven q hq0 hq1 s hne hN).trans ?_
  have hd_pos : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  gcongr
  linarith

/-- **The centered-adjacency increment's second moment is `O(N/d)`.** -/
theorem norm_expectMatrix_incA_sq_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => incA q s t * incA q s t)‖ ≤
      20 * (N : ℝ) / (s.discordantEdges.card : ℝ) := by
  set μ := stepPMF q hq0 hq1 s
  set d : ℝ := (s.discordantEdges.card : ℝ)
  set C : ℝ := (Nat.choose N 2 : ℝ)
  set D : Matrix (Fin N) (Fin N) ℝ :=
    ((1 - q) / d) • (discAdjMatrix s - (d / C) • onesMatrix N)
  have hd_pos : 0 < d := Nat.cast_pos.mpr hne.card_pos
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hN)
  have hd_le_C : d ≤ C := discCard_le_choose s
  have hN_div_C : (N : ℝ) / C ≤ 2 := by
    rw [div_le_iff₀ hC_pos]
    have h2C : 2 * C = (N : ℝ) * ((N : ℝ) - 1) := by
      have hnat : 2 * Nat.choose N 2 = N * (N - 1) := by
        rw [Nat.choose_two_right]
        have hdvd : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
        omega
      cases N with
      | zero => omega
      | succ n =>
        have : (2 * Nat.choose (n + 1) 2 : ℝ) = ((n + 1) * n : ℕ) := by exact_mod_cast hnat
        push_cast at this ⊢
        linarith
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hmean_edge : OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun t => incAEdge q s t) = -D := by
    have h0 := expectMatrix_incA q hq0 hq1 s hne
    have hadd : incA q s = (fun t => incAEdge q s t + D) := by
      funext t; exact incA_eq_incAEdge_add q s t
    rw [hadd, OffendedVoterModel.Foundations.Probability.expectMatrix_add, OffendedVoterModel.Foundations.Probability.expectMatrix_const] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hvar :
      OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun t => incA q s t * incA q s t) =
        OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun t => incAEdge q s t * incAEdge q s t) - D * D := by
    have hfun : (fun t => incA q s t * incA q s t) =
        fun t => incAEdge q s t * incAEdge q s t + incAEdge q s t * D + D * incAEdge q s t + D * D := by
      funext t
      rw [incA_eq_incAEdge_add q s t, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [hfun, OffendedVoterModel.Foundations.Probability.expectMatrix_add, OffendedVoterModel.Foundations.Probability.expectMatrix_add,
      OffendedVoterModel.Foundations.Probability.expectMatrix_add, OffendedVoterModel.Foundations.Probability.expectMatrix_mul_right,
      OffendedVoterModel.Foundations.Probability.expectMatrix_mul_left, OffendedVoterModel.Foundations.Probability.expectMatrix_const,
      hmean_edge, Matrix.neg_mul, Matrix.mul_neg]
    abel
  have hD_le_4 : ‖D‖ ≤ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hd_pos.le)]
    have hsub : ‖discAdjMatrix s - (d / C) • onesMatrix N‖ ≤ 4 * d := by
      calc ‖discAdjMatrix s - (d / C) • onesMatrix N‖
          ≤ ‖discAdjMatrix s‖ + ‖(d / C) • onesMatrix N‖ := norm_sub_le _ _
        _ ≤ 2 * d + (d / C) * (N : ℝ) := by
            gcongr
            · exact l2_opNorm_discAdjMatrix_le s
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left norm_onesMatrix_le (by positivity)
        _ = 2 * d + d * ((N : ℝ) / C) := by ring
        _ ≤ 2 * d + d * 2 := by gcongr
        _ = 4 * d := by ring
    calc (1 - q) / d * ‖discAdjMatrix s - (d / C) • onesMatrix N‖
        ≤ (1 - q) / d * (4 * d) := mul_le_mul_of_nonneg_left hsub (div_nonneg (by linarith) hd_pos.le)
      _ = 4 * (1 - q) := by field_simp
      _ ≤ 4 := by linarith
  have hD_le_2Nd : ‖D‖ ≤ 2 * (N : ℝ) / d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hd_pos.le)]
    have hsub : ‖discAdjMatrix s - (d / C) • onesMatrix N‖ ≤ 2 * (N : ℝ) := by
      calc ‖discAdjMatrix s - (d / C) • onesMatrix N‖
          ≤ ‖discAdjMatrix s‖ + ‖(d / C) • onesMatrix N‖ := norm_sub_le _ _
        _ ≤ (N : ℝ) + (d / C) * (N : ℝ) := by
            gcongr
            · exact norm_discAdjMatrix_le_N s
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left norm_onesMatrix_le (by positivity)
        _ ≤ (N : ℝ) + 1 * (N : ℝ) := by
            gcongr
            exact (div_le_one hC_pos).mpr hd_le_C
        _ = 2 * (N : ℝ) := by ring
    calc (1 - q) / d * ‖discAdjMatrix s - (d / C) • onesMatrix N‖
        ≤ (1 - q) / d * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hsub (div_nonneg (by linarith) hd_pos.le)
      _ ≤ (1 / d) * (2 * (N : ℝ)) := by gcongr; linarith
      _ = 2 * (N : ℝ) / d := by ring
  have hDD : ‖D * D‖ ≤ 8 * (N : ℝ) / d := by
    calc ‖D * D‖ ≤ ‖D‖ * ‖D‖ := Matrix.l2_opNorm_mul D D
      _ ≤ 4 * (2 * (N : ℝ) / d) :=
          mul_le_mul hD_le_4 hD_le_2Nd (norm_nonneg D) (by norm_num)
      _ = 8 * (N : ℝ) / d := by ring
  rw [hvar]
  calc ‖OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun t => incAEdge q s t * incAEdge q s t) - D * D‖
      ≤ ‖OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun t => incAEdge q s t * incAEdge q s t)‖ + ‖D * D‖ :=
        norm_sub_le _ _
    _ ≤ 7 * (N : ℝ) / d + 8 * (N : ℝ) / d :=
        add_le_add (norm_expectMatrix_incAEdge_sq_le_seven q hq0 hq1 s hne hN) hDD
    _ ≤ 20 * (N : ℝ) / d := by
        have hNN : (0 : ℝ) ≤ (N : ℝ) / d := by positivity
        have h1 : 7 * (N : ℝ) / d + 8 * (N : ℝ) / d = 15 * ((N : ℝ) / d) := by ring
        have h2 : 20 * (N : ℝ) / d = 20 * ((N : ℝ) / d) := by ring
        linarith

/-! ## Sharp predictable quadratic variation for the centered-adjacency increment -/

/-- **Sum of per-step second-moment bounds.** If every conditional second moment along
the path is bounded by `b` at the current state, the cumulative variation is bounded by the
sum of `b`. -/
theorem norm_sum_expectMatrix_le_of_step {α : Type*} [Fintype α] {d L : ℕ}
    (K : α → PMF α) (Y : Fin L → α → α → Matrix (Fin d) (Fin d) ℝ) (b : α → ℝ)
    (hstep : ∀ (n : Fin L) (s : α),
      ‖OffendedVoterModel.Foundations.Probability.expectMatrix (K s)
        (fun t' => Y n s t' * Y n s t')‖ ≤ b s) :
    ∀ ω : Fin (L + 1) → α,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖
      ≤ ∑ n : Fin L, b (ω (Fin.castSucc n)) := by
  intro ω
  calc ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖
      ≤ ∑ n : Fin L,
          ‖OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
            (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n : Fin L, b (ω (Fin.castSucc n)) :=
        Finset.sum_le_sum fun n _ => hstep n (ω (Fin.castSucc n))

set_option maxHeartbeats 1000000 in
/-- **Sharp variation bound for the centered-adjacency increment.** Along any path the
cumulative conditional second moment is at most the sum of `20 N / |D(ω_n)|` over the
non-stopped states. -/
theorem norm_sum_expectMatrix_incA_sq_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (L : ℕ) (_s0 : State N) (ω : Fin (L + 1) → State N) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
      (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
          (ω (Fin.castSucc n)) t' *
        stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
          (ω (Fin.castSucc n)) t')‖
    ≤ ∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω (Fin.castSucc n)) then 0
        else 20 * (N : ℝ) / ((ω (Fin.castSucc n)).discordantEdges.card : ℝ) := by
  have h := norm_sum_expectMatrix_le_of_step
    (K := stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N))
    (Y := fun (_ : Fin L) (s t' : State N) =>
      stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q) s t')
    (b := fun s : State N =>
      if bootstrapStop q ε η γ γt N s then 0
      else 20 * (N : ℝ) / (s.discordantEdges.card : ℝ))
    (fun n s => by
      by_cases hs : bootstrapStop q ε η γ γt N s
      · have hzero : (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q) s t' *
            stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q) s t') = fun _ => 0 := by
          funext t'
          rw [stoppedIncrement_of_stop hs]
          simp
        rw [hzero, OffendedVoterModel.Foundations.Probability.expectMatrix_const]
        simp [hs]
      · rw [stoppedStep_of_not_stop q hq0 hq1 hs]
        simp only [stoppedIncrement_of_not_stop hs, hs, ite_false]
        exact norm_expectMatrix_incA_sq_le q hq0 hq1 s
          (discordantEdges_nonempty_of_not_bootstrapStop hs) hN)
  exact h ω

/-- **Sharp variation from the structural bound.** If every non-stopped state along the
path lies in the good graph, outside the near-boundary region, with density at least `p`,
then the cumulative variation is at most `80 L / (p N η (1-η))`. -/
theorem norm_sum_expectMatrix_incA_sq_le_of_density {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {ε et γ γt p : ℝ} (hN : 2 ≤ N) (L : ℕ) (s0 : State N)
    (ω : Fin (L + 1) → State N)
    (het0 : 0 < et) (het1 : et < 1) (hγ0 : 0 ≤ γ) (hγ : γ ≤ et * (1 - et))
    (hNbig : 1 / (et * (1 - et)) ≤ (N : ℝ))
    (hgood : ∀ n : Fin L, ¬ bootstrapStop q ε et γ γt N (ω n.castSucc) →
      GoodGraph N γ γt (ω n.castSucc))
    (hnear : ∀ n : Fin L, ¬ bootstrapStop q ε et γ γt N (ω n.castSucc) →
      ¬ NearBoundary N et (ω n.castSucc))
    (hdens : ∀ n : Fin L, ¬ bootstrapStop q ε et γ γt N (ω n.castSucc) →
      p ≤ edgeDensity N (ω n.castSucc))
    (hp : 0 < p) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
      (stoppedStep q hq0 hq1 (bootstrapStop q ε et γ γt N) (ω (Fin.castSucc n)))
      (fun t' => stoppedIncrement (bootstrapStop q ε et γ γt N) (incA q)
          (ω (Fin.castSucc n)) t' *
        stoppedIncrement (bootstrapStop q ε et γ γt N) (incA q)
          (ω (Fin.castSucc n)) t')‖
    ≤ 80 * (L : ℝ) / (p * (N : ℝ) * (et * (1 - et))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hetpos : 0 < et * (1 - et) := mul_pos het0 (by linarith)
  have hden : 0 < p * (N : ℝ) * (et * (1 - et)) := by positivity
  have hterm : ∀ n : Fin L,
      (if bootstrapStop q ε et γ γt N (ω n.castSucc) then 0
       else 20 * (N : ℝ) / ((ω n.castSucc).discordantEdges.card : ℝ)) ≤
        80 / (p * (N : ℝ) * (et * (1 - et))) := by
    intro n
    by_cases hs : bootstrapStop q ε et γ γt N (ω n.castSucc)
    · rw [ite_eq_left hs]
      positivity
    · rw [ite_eq_right hs]
      have hd : (ω n.castSucc).discordantEdges.card ≥
          edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * et * (1 - et) / 4 :=
        discCard_ge_of_goodGraph_not_nearBoundary (hgood n hs) (hnear n hs) het0.le hγ0
          hγ hN hNbig
      have hdpos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) := by
        have h1 : 0 < edgeDensity N (ω n.castSucc) := by
          have := hdens n hs
          linarith
        have h2 : 0 < edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * et * (1 - et) / 4 := by
          positivity
        linarith
      have hdge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
          p * (N : ℝ) ^ 2 * (et * (1 - et)) / 4 := by
        have hle := hdens n hs
        nlinarith [hd, hp.le, hetpos.le]
      rw [div_le_div_iff₀ hdpos hden]
      nlinarith [hdge, hp.le, hNpos.le, hetpos.le]
  calc _ ≤ ∑ n : Fin L,
        (if bootstrapStop q ε et γ γt N (ω n.castSucc) then 0
         else 20 * (N : ℝ) / ((ω n.castSucc).discordantEdges.card : ℝ)) :=
        norm_sum_expectMatrix_incA_sq_le q hq0 hq1 hN L s0 ω
    _ ≤ ∑ _n : Fin L, 80 / (p * (N : ℝ) * (et * (1 - et))) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = 80 * (L : ℝ) / (p * (N : ℝ) * (et * (1 - et))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Density floor along a supported path.** Each stopped step freezes the state and each
unstopped step changes the density by at most `1/C`, so after `n` steps the density has
dropped by at most `n/C`. -/
theorem edgeDensity_path_ge {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] (hN : 2 ≤ N) :
    ∀ (L : ℕ) (s0 : State N) (ω : Fin (L + 1) → State N),
      ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0).support →
      ∀ n : Fin (L + 1),
        edgeDensity N s0 - (n : ℝ) / (Nat.choose N 2 : ℝ) ≤ edgeDensity N (ω n) := by
  intro L
  induction L with
  | zero =>
      intro s0 ω hω n
      rw [OffendedVoterModel.Foundations.Probability.pathPMF_zero] at hω
      rw [PMF.mem_support_pure_iff] at hω
      subst hω
      simp
  | succ L ih =>
      intro s0 ω hω n
      rw [OffendedVoterModel.Foundations.Probability.pathPMF_succ] at hω
      obtain ⟨s1, hs1, hω⟩ :=
        (PMF.mem_support_bind_iff (p := stoppedStep q hq0 hq1 stop s0)
          (f := fun s1 => (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s1).map
            (fun ω => Fin.cons s0 ω)) (b := ω)).mp hω
      obtain ⟨ω', hω', hcons⟩ :=
        (PMF.mem_support_map_iff (f := fun ω => Fin.cons s0 ω)
          (p := OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s1)
          (b := ω)).mp hω
      rw [← hcons]
      have hstep : edgeDensity N s0 - 1 / (Nat.choose N 2 : ℝ) ≤ edgeDensity N s1 := by
        by_cases hs : stop s0
        · rw [stoppedStep_of_stop q hq0 hq1 hs] at hs1
          rw [PMF.mem_support_pure_iff] at hs1
          subst hs1
          have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
            have : 0 < Nat.choose N 2 := Nat.choose_pos hN
            exact_mod_cast this
          have : (0 : ℝ) ≤ 1 / (Nat.choose N 2 : ℝ) := by positivity
          linarith
        · rw [stoppedStep_of_not_stop q hq0 hq1 hs] at hs1
          have hdp := abs_edgeDensity_sub_le q hq0 hq1 s0 hs1 hN
          rw [abs_le] at hdp
          linarith [hdp.1]
      refine Fin.cases ?_ (fun k => ?_) n
      · simp
      · have hk := ih s1 ω' hω' k
        rw [Fin.cons_succ]
        have hk' : edgeDensity N s0 - ((k : ℝ) + 1) / (Nat.choose N 2 : ℝ) ≤
            edgeDensity N (ω' k) := by
          have : (k : ℝ) / (Nat.choose N 2 : ℝ) + 1 / (Nat.choose N 2 : ℝ) =
              ((k : ℝ) + 1) / (Nat.choose N 2 : ℝ) := by ring
          linarith [hk, hstep, this.ge, this.le]
        simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using hk'

end OffendedVoterModel.Proof
