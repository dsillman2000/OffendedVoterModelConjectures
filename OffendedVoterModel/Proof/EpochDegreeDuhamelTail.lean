module

public import OffendedVoterModel.Proof.EpochDegreeDuhamelExp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Uniform `W_v` increment bound and Duhamel martingale tail

Establishes the uniform one-step increment bound for `W_v = (E_A φ)_v` on good non-stopped
graphs, the centered increment bound for `Wxi`, and the weighted scalar Freedman tail for
the Duhamel martingale.
-/

/-- The centered `W_v` increment on a supported step. -/
@[expose] noncomputable def Wxi {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (v : Fin N) : ℝ :=
  Wcoord t v - Wcoord s v -
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun u => Wcoord u v - Wcoord s v)

private lemma abs_spinVec_le_one {N : ℕ} (s : State N) (i : Fin N) :
    |spinVec s i| ≤ 1 := by
  unfold spinVec
  split_ifs <;> norm_num

private lemma abs_stateMeanSpin_le_one {N : ℕ} (s : State N) (hN : 0 < N) :
    |stateMeanSpin s| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdef : stateMeanSpin s = (∑ i : Fin N, spinVec s i) / (N : ℝ) := by
    unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
    ring
  rw [hdef, abs_div, abs_of_pos hNpos, div_le_one hNpos]
  calc |∑ i : Fin N, spinVec s i|
      ≤ ∑ i : Fin N, |spinVec s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_spinVec_le_one s i
    _ = (N : ℝ) := by simp

private lemma abs_statePhiVec_le_two {N : ℕ} (s : State N) (hN : 0 < N) (i : Fin N) :
    |statePhiVec s i| ≤ 2 := by
  have h1 := abs_spinVec_le_one s i
  have h2 := abs_stateMeanSpin_le_one s hN
  have hdef : statePhiVec s i = spinVec s i - stateMeanSpin s := by
    simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
      OffendedVoterModel.Proof.SpinProduct.onesVec]
  rw [hdef]
  calc |spinVec s i - stateMeanSpin s|
      ≤ |spinVec s i| + |stateMeanSpin s| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private lemma sum_statePhiVec_eq_zero {N : ℕ} (s : State N) (hN : 0 < N) :
    (∑ i : Fin N, statePhiVec s i) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [statePhiVec, OffendedVoterModel.Proof.SpinProduct.phiVec,
    OffendedVoterModel.Proof.SpinProduct.onesVec, OffendedVoterModel.Proof.SpinProduct.meanSpin,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNne]
  ring

private lemma edgeDensity_nonneg {N : ℕ} (s : State N) : 0 ≤ edgeDensity N s := by
  unfold edgeDensity
  positivity

private lemma edgeDensity_le_one {N : ℕ} (s : State N) (hN : 2 ≤ N) :
    edgeDensity N s ≤ 1 := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hN)
  unfold edgeDensity
  rw [div_le_one hCpos]
  have hcard : s.edges.card ≤ Nat.choose N 2 := by
    have heq : s.edges = s.toSimpleGraph.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset]
        simp [State.toSimpleGraph]
    rw [heq]
    simpa [Fintype.card_fin] using s.toSimpleGraph.card_edgeFinset_le_card_choose_two
  exact_mod_cast hcard

private lemma abs_adjPerturb_le_one {N : ℕ} (s : State N) (hN : 2 ≤ N) (v j : Fin N) :
    |adjPerturb s v j| ≤ 1 := by
  have hp0 : 0 ≤ edgeDensity N s := edgeDensity_nonneg s
  have hp1 : edgeDensity N s ≤ 1 := edgeDensity_le_one s hN
  unfold adjPerturb
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, onesMatrix, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hvj : v = j
  · subst hvj
    have hnd : s(v, v) ∉ s.edges := fun h => s.loopless _ h (Sym2.mk_isDiag_iff.mpr rfl)
    simp [adjMatrix, hnd]
  · simp only [hvj, ↓reduceIte, sub_zero, mul_one]
    unfold adjMatrix
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

private lemma sum_adjPerturb_row {N : ℕ} (s : State N) (v : Fin N) :
    (∑ j : Fin N, adjPerturb s v j) =
      (s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1) := by
  have hdeg : (∑ j : Fin N, adjMatrix s v j) = (s.toSimpleGraph.degree v : ℝ) := by
    have h1 : ∀ j : Fin N, adjMatrix s v j =
        if s.toSimpleGraph.Adj v j then (1 : ℝ) else 0 := by
      intro j
      unfold adjMatrix
      by_cases h : s(v, j) ∈ s.edges
      · simp [State.toSimpleGraph, h]
      · simp [State.toSimpleGraph, h]
    simp_rw [h1, Finset.sum_boole]
    rw [SimpleGraph.degree]
    congr 1
    congr 1
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  have hrow : (∑ j : Fin N, (onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) v j) =
      (N : ℝ) - 1 := by
    simp [onesMatrix, Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib]
  have hsub : ∀ j : Fin N,
      adjPerturb s v j = adjMatrix s v j - edgeDensity N s * (onesMatrix N - 1) v j :=
    fun _ => rfl
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg, hrow]

private lemma sum_abs_spinVec_adopt_le {N : ℕ} (s : State N) (e : Sym2 (Fin N))
    (t : State N) (ht : t = s.adoptOne e ∨ t = s.adoptZero e) :
    (∑ j : Fin N, |spinVec t j - spinVec s j|) ≤ 4 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hle : ∀ j : Fin N, |spinVec t j - spinVec s j| ≤
        (if j = a then (2 : ℝ) else 0) + (if j = b then (2 : ℝ) else 0) := by
      intro j
      by_cases hja : j = a
      · subst hja
        have h1 := abs_spinVec_le_one t j
        have h2 := abs_spinVec_le_one s j
        have h3 : |spinVec t j - spinVec s j| ≤ 2 :=
          (abs_sub _ _).trans (by linarith)
        have h4 : (0 : ℝ) ≤ if j = b then (2 : ℝ) else 0 := by split_ifs <;> norm_num
        simp only [↓reduceIte]
        linarith
      · by_cases hjb : j = b
        · subst hjb
          have h1 := abs_spinVec_le_one t j
          have h2 := abs_spinVec_le_one s j
          have h3 : |spinVec t j - spinVec s j| ≤ 2 :=
            (abs_sub _ _).trans (by linarith)
          simp only [hja, ↓reduceIte, zero_add]
          exact h3
        · have hnot : j ∉ s(a, b) := by simp [Sym2.mem_iff, hja, hjb]
          have heq : spinVec t j = spinVec s j := by
            rcases ht with rfl | rfl
            · simp [spinVec, State.adoptOne, hnot]
            · simp [spinVec, State.adoptZero, hnot]
          simp [heq, hja, hjb]
    calc (∑ j : Fin N, |spinVec t j - spinVec s j|)
        ≤ ∑ j : Fin N, ((if j = a then (2 : ℝ) else 0) + (if j = b then (2 : ℝ) else 0)) :=
          Finset.sum_le_sum fun j _ => hle j
      _ = (∑ j : Fin N, if j = a then (2 : ℝ) else 0) +
          (∑ j : Fin N, if j = b then (2 : ℝ) else 0) := Finset.sum_add_distrib
      _ = 2 + 2 := by simp
      _ = 4 := by norm_num

/-- **Uniform `W_v` increment bound.** On a good non-stopped graph, every supported step
changes `W_v` by at most `32(1+γ_t)`. -/
theorem abs_Wcoord_sub_le {N : ℕ} {q γ γt ε η : ℝ} {s t : State N}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (_hε0 : 0 < ε) (_hη0 : 0 < η) (_hη1 : η < 1)
    (_hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt) (_hγ : γ ≤ η * (1 - η))
    (_hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hs : ¬ bootstrapStop q ε η γ γt N s)
    (ht : t ∈ (stepPMF q hq0 hq1 s).support) (v : Fin N) :
    |Wcoord t v - Wcoord s v| ≤ 32 * (1 + γt) := by
  have hNpos : 0 < N := by omega
  have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hgood : GoodGraph N γ γt s :=
    not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
  rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, he, ht_case⟩
  · simp only [sub_self, abs_zero]
    linarith
  · rcases ht_case with rfl | rfl | rfl
    · -- Case `adoptOne e`
      have hadj : adjPerturb (s.adoptOne e) = adjPerturb s := rfl
      have hdiff : Wcoord (s.adoptOne e) v - Wcoord s v =
          (∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptOne e) j - spinVec s j)) -
          (stateMeanSpin (s.adoptOne e) - stateMeanSpin s) * (∑ j : Fin N, adjPerturb s v j) := by
        unfold Wcoord
        rw [hadj]
        simp only [Matrix.mulVec, dotProduct, statePhiVec, stateMeanSpin,
          OffendedVoterModel.Proof.SpinProduct.phiVec, OffendedVoterModel.Proof.SpinProduct.onesVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hsum_spin : (∑ j : Fin N, |spinVec (s.adoptOne e) j - spinVec s j|) ≤ 4 :=
        sum_abs_spinVec_adopt_le s e (s.adoptOne e) (Or.inl rfl)
      have h1 : |∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptOne e) j - spinVec s j)| ≤ 4 := by
        calc |∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptOne e) j - spinVec s j)|
            ≤ ∑ j : Fin N, |adjPerturb s v j * (spinVec (s.adoptOne e) j - spinVec s j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, |spinVec (s.adoptOne e) j - spinVec s j| := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (abs_adjPerturb_le_one s hN v j)
          _ ≤ 4 := hsum_spin
      have hmean : |stateMeanSpin (s.adoptOne e) - stateMeanSpin s| ≤ 4 / (N : ℝ) := by
        have hdef : stateMeanSpin (s.adoptOne e) - stateMeanSpin s =
            (∑ j : Fin N, (spinVec (s.adoptOne e) j - spinVec s j)) / (N : ℝ) := by
          unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
          rw [Finset.sum_sub_distrib]
          ring
        rw [hdef, abs_div, abs_of_pos hNRpos]
        exact div_le_div_of_nonneg_right
          ((Finset.abs_sum_le_sum_abs _ _).trans hsum_spin) hNRpos.le
      have hrow : |∑ j : Fin N, adjPerturb s v j| ≤ γt * (N : ℝ) := by
        rw [sum_adjPerturb_row]
        calc |(s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)|
            ≤ γt * edgeDensity N s * (N : ℝ) := hgood.degree_bound v
          _ ≤ γt * 1 * (N : ℝ) := by
              have hp1 := edgeDensity_le_one s hN
              have hγN : 0 ≤ γt * (N : ℝ) := by positivity
              nlinarith
          _ = γt * (N : ℝ) := by ring
      have h2 : |(stateMeanSpin (s.adoptOne e) - stateMeanSpin s) *
          (∑ j : Fin N, adjPerturb s v j)| ≤ 4 * γt := by
        rw [abs_mul]
        calc |stateMeanSpin (s.adoptOne e) - stateMeanSpin s| * |∑ j : Fin N, adjPerturb s v j|
            ≤ (4 / (N : ℝ)) * (γt * (N : ℝ)) :=
              mul_le_mul hmean hrow (abs_nonneg _) (by positivity)
          _ = 4 * γt := by field_simp [hNRpos.ne']
      rw [hdiff]
      calc |(∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptOne e) j - spinVec s j)) -
              (stateMeanSpin (s.adoptOne e) - stateMeanSpin s) *
                (∑ j : Fin N, adjPerturb s v j)|
          ≤ |∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptOne e) j - spinVec s j)| +
              |(stateMeanSpin (s.adoptOne e) - stateMeanSpin s) *
                (∑ j : Fin N, adjPerturb s v j)| := abs_sub _ _
        _ ≤ 4 + 4 * γt := add_le_add h1 h2
        _ ≤ 32 * (1 + γt) := by linarith
    · -- Case `adoptZero e`
      have hadj : adjPerturb (s.adoptZero e) = adjPerturb s := rfl
      have hdiff : Wcoord (s.adoptZero e) v - Wcoord s v =
          (∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptZero e) j - spinVec s j)) -
          (stateMeanSpin (s.adoptZero e) - stateMeanSpin s) * (∑ j : Fin N, adjPerturb s v j) := by
        unfold Wcoord
        rw [hadj]
        simp only [Matrix.mulVec, dotProduct, statePhiVec, stateMeanSpin,
          OffendedVoterModel.Proof.SpinProduct.phiVec, OffendedVoterModel.Proof.SpinProduct.onesVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hsum_spin : (∑ j : Fin N, |spinVec (s.adoptZero e) j - spinVec s j|) ≤ 4 :=
        sum_abs_spinVec_adopt_le s e (s.adoptZero e) (Or.inr rfl)
      have h1 : |∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptZero e) j - spinVec s j)| ≤ 4 := by
        calc |∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptZero e) j - spinVec s j)|
            ≤ ∑ j : Fin N, |adjPerturb s v j * (spinVec (s.adoptZero e) j - spinVec s j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, |spinVec (s.adoptZero e) j - spinVec s j| := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (abs_adjPerturb_le_one s hN v j)
          _ ≤ 4 := hsum_spin
      have hmean : |stateMeanSpin (s.adoptZero e) - stateMeanSpin s| ≤ 4 / (N : ℝ) := by
        have hdef : stateMeanSpin (s.adoptZero e) - stateMeanSpin s =
            (∑ j : Fin N, (spinVec (s.adoptZero e) j - spinVec s j)) / (N : ℝ) := by
          unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
          rw [Finset.sum_sub_distrib]
          ring
        rw [hdef, abs_div, abs_of_pos hNRpos]
        exact div_le_div_of_nonneg_right
          ((Finset.abs_sum_le_sum_abs _ _).trans hsum_spin) hNRpos.le
      have hrow : |∑ j : Fin N, adjPerturb s v j| ≤ γt * (N : ℝ) := by
        rw [sum_adjPerturb_row]
        calc |(s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)|
            ≤ γt * edgeDensity N s * (N : ℝ) := hgood.degree_bound v
          _ ≤ γt * 1 * (N : ℝ) := by
              have hp1 := edgeDensity_le_one s hN
              have hγN : 0 ≤ γt * (N : ℝ) := by positivity
              nlinarith
          _ = γt * (N : ℝ) := by ring
      have h2 : |(stateMeanSpin (s.adoptZero e) - stateMeanSpin s) *
          (∑ j : Fin N, adjPerturb s v j)| ≤ 4 * γt := by
        rw [abs_mul]
        calc |stateMeanSpin (s.adoptZero e) - stateMeanSpin s| * |∑ j : Fin N, adjPerturb s v j|
            ≤ (4 / (N : ℝ)) * (γt * (N : ℝ)) :=
              mul_le_mul hmean hrow (abs_nonneg _) (by positivity)
          _ = 4 * γt := by field_simp [hNRpos.ne']
      rw [hdiff]
      calc |(∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptZero e) j - spinVec s j)) -
              (stateMeanSpin (s.adoptZero e) - stateMeanSpin s) *
                (∑ j : Fin N, adjPerturb s v j)|
          ≤ |∑ j : Fin N, adjPerturb s v j * (spinVec (s.adoptZero e) j - spinVec s j)| +
              |(stateMeanSpin (s.adoptZero e) - stateMeanSpin s) *
                (∑ j : Fin N, adjPerturb s v j)| := abs_sub _ _
        _ ≤ 4 + 4 * γt := add_le_add h1 h2
        _ ≤ 32 * (1 + γt) := by linarith
    · -- Case `deleteEdge e`
      have hphi : statePhiVec (s.deleteEdge e) = statePhiVec s := rfl
      have he_mem : e ∈ s.edges := (Finset.mem_filter.mp he).1
      have hdiff : Wcoord (s.deleteEdge e) v - Wcoord s v =
          (∑ j : Fin N, (adjMatrix (s.deleteEdge e) v j - adjMatrix s v j) * statePhiVec s j) -
          (edgeDensity N (s.deleteEdge e) - edgeDensity N s) *
            (∑ j : Fin N, (onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) v j * statePhiVec s j) := by
        unfold Wcoord adjPerturb
        rw [hphi]
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have h1 : |∑ j : Fin N,
          (adjMatrix (s.deleteEdge e) v j - adjMatrix s v j) * statePhiVec s j| ≤ 4 := by
        induction e using Sym2.ind with
        | _ a b =>
          have hterm : ∀ j : Fin N,
              |(adjMatrix (s.deleteEdge s(a, b)) v j - adjMatrix s v j) * statePhiVec s j| ≤
                (if j = a then (2 : ℝ) else 0) + (if j = b then (2 : ℝ) else 0) := by
            intro j
            have hphi2 := abs_statePhiVec_le_two s hNpos j
            by_cases hja : j = a
            · subst hja
              have hadj1 : |adjMatrix (s.deleteEdge s(j, b)) v j - adjMatrix s v j| ≤ 1 := by
                unfold adjMatrix State.deleteEdge
                simp only
                split_ifs <;> norm_num
              have hle : |(adjMatrix (s.deleteEdge s(j, b)) v j - adjMatrix s v j) *
                  statePhiVec s j| ≤ 2 := by
                rw [abs_mul]
                exact (mul_le_mul hadj1 hphi2 (abs_nonneg _) zero_le_one).trans (by norm_num)
              have h4 : (0 : ℝ) ≤ if j = b then (2 : ℝ) else 0 := by split_ifs <;> norm_num
              simp only [↓reduceIte]
              linarith
            · by_cases hjb : j = b
              · subst hjb
                have hadj1 : |adjMatrix (s.deleteEdge s(a, j)) v j - adjMatrix s v j| ≤ 1 := by
                  unfold adjMatrix State.deleteEdge
                  simp only
                  split_ifs <;> norm_num
                have hle : |(adjMatrix (s.deleteEdge s(a, j)) v j - adjMatrix s v j) *
                    statePhiVec s j| ≤ 2 := by
                  rw [abs_mul]
                  exact (mul_le_mul hadj1 hphi2 (abs_nonneg _) zero_le_one).trans (by norm_num)
                simp only [hja, ↓reduceIte, zero_add]
                exact hle
              · have hne : s(v, j) ≠ s(a, b) := by
                  intro heq
                  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
                  · exact hjb rfl
                  · exact hja rfl
                have heq : adjMatrix (s.deleteEdge s(a, b)) v j = adjMatrix s v j := by
                  unfold adjMatrix State.deleteEdge
                  simp [Finset.mem_erase, hne]
                simp [heq, hja, hjb]
          calc |∑ j : Fin N,
                (adjMatrix (s.deleteEdge s(a, b)) v j - adjMatrix s v j) * statePhiVec s j|
              ≤ ∑ j : Fin N,
                |(adjMatrix (s.deleteEdge s(a, b)) v j - adjMatrix s v j) * statePhiVec s j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin N, ((if j = a then (2 : ℝ) else 0) + (if j = b then (2 : ℝ) else 0)) :=
                Finset.sum_le_sum fun j _ => hterm j
            _ = 2 + 2 := by rw [Finset.sum_add_distrib]; simp
            _ = 4 := by norm_num
      have hJIphi : (∑ j : Fin N,
          (onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) v j * statePhiVec s j) =
          - statePhiVec s v := by
        simp only [Matrix.sub_apply, onesMatrix, Matrix.of_apply, Matrix.one_apply,
          sub_mul, one_mul, Finset.sum_sub_distrib, sum_statePhiVec_eq_zero s hNpos,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zero_sub]
      have hdp : |edgeDensity N (s.deleteEdge e) - edgeDensity N s| ≤ 1 := by
        have hp0 := edgeDensity_nonneg (s.deleteEdge e)
        have hp1 := edgeDensity_le_one (s.deleteEdge e) hN
        have hq0' := edgeDensity_nonneg s
        have hq1' := edgeDensity_le_one s hN
        rw [abs_le]
        constructor <;> linarith
      have h2 : |(edgeDensity N (s.deleteEdge e) - edgeDensity N s) *
          (∑ j : Fin N, (onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) v j *
            statePhiVec s j)| ≤ 2 := by
        rw [hJIphi, abs_mul, abs_neg]
        exact (mul_le_mul hdp (abs_statePhiVec_le_two s hNpos v) (abs_nonneg _) zero_le_one).trans
          (by norm_num)
      rw [hdiff]
      calc |(∑ j : Fin N, (adjMatrix (s.deleteEdge e) v j - adjMatrix s v j) * statePhiVec s j) -
              (edgeDensity N (s.deleteEdge e) - edgeDensity N s) *
                (∑ j : Fin N, (onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) v j *
                  statePhiVec s j)|
          ≤ |∑ j : Fin N, (adjMatrix (s.deleteEdge e) v j - adjMatrix s v j) * statePhiVec s j| +
              |(edgeDensity N (s.deleteEdge e) - edgeDensity N s) *
                (∑ j : Fin N, (onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) v j *
                  statePhiVec s j)| := abs_sub _ _
        _ ≤ 4 + 2 := add_le_add h1 h2
        _ ≤ 32 * (1 + γt) := by linarith

/-- **Uniform centered-increment bound.** -/
theorem abs_Wxi_le {N : ℕ} {q γ γt ε η : ℝ} {s t : State N}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hs : ¬ bootstrapStop q ε η γ γt N s)
    (ht : t ∈ (stepPMF q hq0 hq1 s).support) (v : Fin N) :
    |Wxi q hq0 hq1 s t v| ≤ 64 * (1 + γt) := by
  have h1 : |Wcoord t v - Wcoord s v| ≤ 32 * (1 + γt) :=
    abs_Wcoord_sub_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig hs ht v
  have h2 : |OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun u => Wcoord u v - Wcoord s v)| ≤ 32 * (1 + γt) := by
    unfold OffendedVoterModel.Foundations.Probability.expect
    calc |∑ u : State N, ((stepPMF q hq0 hq1 s) u).toReal * (Wcoord u v - Wcoord s v)|
        ≤ ∑ u : State N, |((stepPMF q hq0 hq1 s) u).toReal * (Wcoord u v - Wcoord s v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : State N, ((stepPMF q hq0 hq1 s) u).toReal * (32 * (1 + γt)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          by_cases hu : u ∈ (stepPMF q hq0 hq1 s).support
          · exact mul_le_mul_of_nonneg_left
              (abs_Wcoord_sub_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig hs hu v)
              ENNReal.toReal_nonneg
          · have h0 : ((stepPMF q hq0 hq1 s) u).toReal = 0 := by
              rw [ENNReal.toReal_eq_zero_iff]
              exact Or.inl ((PMF.apply_eq_zero_iff _ _).mpr hu)
            simp [h0]
      _ = (∑ u : State N, ((stepPMF q hq0 hq1 s) u).toReal) * (32 * (1 + γt)) := by
          rw [Finset.sum_mul]
      _ = 32 * (1 + γt) := by
          have hsum : ∑ u : State N, ((stepPMF q hq0 hq1 s) u).toReal = 1 := by
            simpa [OffendedVoterModel.Foundations.Probability.massOf] using
              OffendedVoterModel.Foundations.Probability.massOf_univ (stepPMF q hq0 hq1 s)
          rw [hsum, one_mul]
  unfold Wxi
  calc |(Wcoord t v - Wcoord s v) -
          OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
            (fun u => Wcoord u v - Wcoord s v)|
      ≤ |Wcoord t v - Wcoord s v| +
          |OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
            (fun u => Wcoord u v - Wcoord s v)| := abs_sub _ _
    _ ≤ 32 * (1 + γt) + 32 * (1 + γt) := add_le_add h1 h2
    _ = 64 * (1 + γt) := by ring

private lemma lambdaRate0_bounds {N : ℕ} {q : ℝ} (hq : 0 < q) (_hq1lt : q < 1)
    (hN : 2 ≤ N) {s0 : State N} (hnotAbs : ¬ s0.IsAbsorbed) :
    2 * q / (N : ℝ) ≤ lambdaRate0 q s0 ∧ lambdaRate0 q s0 ≤ q := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : s0.discordantEdges.Nonempty := by
    by_contra h
    exact hnotAbs (Finset.not_nonempty_iff_eq_empty.mp h)
  obtain ⟨e, he⟩ := hne
  have hdisc := (Finset.mem_filter.mp he).2
  have hpos_neg : (∃ a : Fin N, spinVec s0 a = 1) ∧ (∃ b : Fin N, spinVec s0 b = -1) := by
    induction e using Sym2.ind with
    | _ u w =>
      have hne_spin : (u ∈ s0.ones) ≠ (w ∈ s0.ones) := by
        simpa [State.isDiscordant] using hdisc
      by_cases hu : u ∈ s0.ones <;> by_cases hw : w ∈ s0.ones
      · exact absurd (by simp [hu, hw]) hne_spin
      · exact ⟨⟨u, by simp [spinVec, hu]⟩, ⟨w, by simp [spinVec, hw]⟩⟩
      · exact ⟨⟨w, by simp [spinVec, hw]⟩, ⟨u, by simp [spinVec, hu]⟩⟩
      · exact absurd (by simp [hu, hw]) hne_spin
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hpos_neg
  have hsum_le : (∑ i : Fin N, spinVec s0 i) ≤ (N : ℝ) - 2 := by
    have h1 : (∑ i : Fin N, spinVec s0 i) =
        spinVec s0 b + ∑ i ∈ Finset.univ.erase b, spinVec s0 i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
    have h2 : ∑ i ∈ Finset.univ.erase b, spinVec s0 i ≤
        ∑ _i ∈ Finset.univ.erase b, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => (abs_le.mp (abs_spinVec_le_one s0 i)).2
    have hcard : ((Finset.univ.erase b : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h2
    linarith
  have hsum_ge : -((N : ℝ) - 2) ≤ (∑ i : Fin N, spinVec s0 i) := by
    have h1 : (∑ i : Fin N, spinVec s0 i) =
        spinVec s0 a + ∑ i ∈ Finset.univ.erase a, spinVec s0 i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    have h2 : ∑ _i ∈ Finset.univ.erase a, (-1 : ℝ) ≤
        ∑ i ∈ Finset.univ.erase a, spinVec s0 i :=
      Finset.sum_le_sum fun i _ => (abs_le.mp (abs_spinVec_le_one s0 i)).1
    have hcard : ((Finset.univ.erase a : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h2
    linarith
  have hmu_abs : |stateMeanSpin s0| ≤ 1 - 2 / (N : ℝ) := by
    have hdef : stateMeanSpin s0 = (∑ i : Fin N, spinVec s0 i) / (N : ℝ) := by
      unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
      ring
    rw [hdef, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    have hmul : (1 - 2 / (N : ℝ)) * (N : ℝ) = (N : ℝ) - 2 := by
      field_simp [hNpos.ne']
    rw [hmul, abs_le]
    exact ⟨hsum_ge, hsum_le⟩
  have h1m_ge : 2 / (N : ℝ) ≤ 1 - (stateMeanSpin s0) ^ 2 := by
    have hsq : (stateMeanSpin s0) ^ 2 = |stateMeanSpin s0| ^ 2 := (sq_abs _).symm
    rw [hsq]
    have h0 : 0 ≤ |stateMeanSpin s0| := abs_nonneg _
    have h1 : 2 / (N : ℝ) ≤ 1 - |stateMeanSpin s0| := by linarith
    have h2 : 1 ≤ 1 + |stateMeanSpin s0| := by linarith
    have h3 : 0 ≤ 2 / (N : ℝ) := by positivity
    calc 2 / (N : ℝ)
        = (2 / (N : ℝ)) * 1 := by ring
      _ ≤ (1 - |stateMeanSpin s0|) * (1 + |stateMeanSpin s0|) :=
          mul_le_mul h1 h2 zero_le_one (by linarith)
      _ = 1 - |stateMeanSpin s0| ^ 2 := by ring
  have h1m_le : 1 - (stateMeanSpin s0) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (stateMeanSpin s0)]
  have h1m_pos : 0 < 1 - (stateMeanSpin s0) ^ 2 := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have hden_ge : 2 ≤ (N : ℝ) * (1 - (stateMeanSpin s0) ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1m_ge hNpos.le
    have hcancel : (N : ℝ) * (2 / (N : ℝ)) = 2 := by field_simp [hNpos.ne']
    linarith
  have hden_le : (N : ℝ) * (1 - (stateMeanSpin s0) ^ 2) ≤ (N : ℝ) := by
    nlinarith [h1m_le, hNpos]
  unfold lambdaRate0
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  · calc 2 * q / ((N : ℝ) * (1 - (stateMeanSpin s0) ^ 2))
        ≤ 2 * q / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = q := by ring

private lemma geom_sum_rev_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, (r ^ (n - 1 - k)) ^ 2) ≤ 1 / (1 - r ^ 2) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hsub : 0 < 1 - r ^ 2 := by linarith
  have hpow : ∀ k ∈ Finset.range n, (r ^ (n - 1 - k)) ^ 2 = (r ^ 2) ^ (n - 1 - k) := by
    intro k _
    rw [← pow_mul, mul_comm, pow_mul]
  rw [Finset.sum_congr rfl hpow]
  have hrev : (∑ k ∈ Finset.range n, (r ^ 2) ^ (n - 1 - k)) =
      ∑ j ∈ Finset.range n, (r ^ 2) ^ j := by
    simpa using Finset.sum_range_reflect (fun j => (r ^ 2) ^ j) n
  rw [hrev, geom_sum_eq (ne_of_lt hr2_1)]
  rw [show ((r ^ 2) ^ n - 1) / (r ^ 2 - 1) = (1 - (r ^ 2) ^ n) / (1 - r ^ 2) by
    field_simp [ne_of_gt hsub, sub_ne_zero.mpr (ne_of_lt hr2_1)]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr2_0 n]) hsub.le

/-- **Duhamel martingale tail.** For `n ≤ L`, the weighted centered increments of `W_v`
(gated on active states) satisfy a scalar Freedman tail. The weights are `r^(n-1-k)` with
`r = 1 - lambdaRate0`. -/
theorem mass_duhamel_tail_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (v : Fin N) (n : ℕ) (hn : n ≤ L)
    {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ |∑ k : Fin n,
          (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
            (if bootstrapStop q ε η γ γt N (ω ⟨k.1, by omega⟩) then 0
             else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|}
      ≤ 2 * Real.exp (-(t ^ 2) /
          (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
            (64 * (1 + γt)) * t / 3))) := by
  let stop := bootstrapStop q ε η γ γt N
  by_cases hstop0 : stop s0
  · -- If `s0` is already stopped, every supported path is constant `s0`, so the gated sum is 0.
    have hzero : OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0)
        {ω : Fin (L + 1) → State N |
          t ≤ |∑ k : Fin n,
            (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
              (if stop (ω ⟨k.1, by omega⟩) then 0
               else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|} = 0 := by
      unfold OffendedVoterModel.Foundations.Probability.massOf
      apply Finset.sum_eq_zero
      intro ω hω
      have hmem := (Finset.mem_filter.mp hω).2
      by_cases hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0).support
      · have hconst : ∀ m : ℕ, (hm : m ≤ L) → ω ⟨m, by omega⟩ = s0 := by
          intro m hm
          induction m with
          | zero =>
            exact OffendedVoterModel.Foundations.Probability.pathPMF_support_zero _ L s0 hsupp
          | succ m ih =>
            have hm' : m ≤ L := by omega
            have hprev : ω ⟨m, by omega⟩ = s0 := ih hm'
            have hstep := pathPMF_step_mem_support (stoppedStep q hq0 hq1 stop) hsupp
              ⟨m, by omega⟩
            have hcast : (⟨m, by omega⟩ : Fin L).castSucc = ⟨m, by omega⟩ := rfl
            have hsucc : (⟨m, by omega⟩ : Fin L).succ = ⟨m + 1, by omega⟩ := rfl
            rw [hcast, hsucc, hprev, stoppedStep_of_stop q hq0 hq1 hstop0,
              PMF.mem_support_pure_iff] at hstep
            exact hstep
        have hsum0 : (∑ k : Fin n,
            (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
              (if stop (ω ⟨k.1, by omega⟩) then 0
               else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hk' : k.1 ≤ L := by omega
          rw [hconst k.1 hk']
          simp [hstop0]
        rw [hsum0, abs_zero] at hmem
        linarith
      · rw [ENNReal.toReal_eq_zero_iff]
        exact Or.inl ((PMF.apply_eq_zero_iff _ _).mpr hsupp)
    rw [hzero]
    positivity
  · -- `s0` is not stopped, hence not absorbed.
    have hnotAbs : ¬ s0.IsAbsorbed := fun h => hstop0 (Or.inl h)
    obtain ⟨hlam_lo, hlam_hi⟩ := lambdaRate0_bounds hq hq1lt hN hnotAbs
    let r : ℝ := 1 - lambdaRate0 q s0
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos : 0 < 2 * q / (N : ℝ) := by positivity
      dsimp only [r]
      linarith
    let R : ℝ := 64 * (1 + γt)
    let V : ℝ := R ^ 2 * (N : ℝ) / (q * (1 - q))
    have hR : 0 ≤ R := by dsimp only [R]; linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hV : 0 ≤ V := by
      dsimp only [V]
      have h1q : 0 < 1 - q := by linarith
      positivity
    let Y : Fin L → State N → State N → Matrix (Fin 1) (Fin 1) ℝ :=
      fun k s t' =>
        if k.1 < n then
          stoppedIncrement stop
            (fun s t' => scalarMatrix (r ^ (n - 1 - k.1) * Wxi q hq0 hq1 s t' v)) s t'
        else 0
    obtain ⟨hFapp⟩ := hF
    have htail := hFapp (α := State N) (d := 1)
      (stoppedStep q hq0 hq1 stop) L s0 Y R V t hR hV ht
      ?_ ?_ ?_ ?_
    · -- Match the event sets and simplify `2 * 1 * exp ...`
      have hYeq : ∀ ω : Fin (L + 1) → State N,
          (∑ k : Fin L, Y k (ω k.castSucc) (ω k.succ)) =
          scalarMatrix (∑ k : Fin n,
            (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
              (if stop (ω ⟨k.1, by omega⟩) then 0
               else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)) := by
        intro ω
        have hterm : ∀ k : Fin L, Y k (ω k.castSucc) (ω k.succ) =
            scalarMatrix (if k.1 < n then
              r ^ (n - 1 - k.1) *
                (if stop (ω k.castSucc) then 0
                 else Wxi q hq0 hq1 (ω k.castSucc) (ω k.succ) v)
              else 0) := by
          intro k
          dsimp only [Y]
          by_cases hk : k.1 < n
          · simp only [hk, ↓reduceIte]
            by_cases hs : stop (ω k.castSucc)
            · rw [stoppedIncrement_of_stop hs]
              simp only [hs, ↓reduceIte, mul_zero]
              ext i j; simp [scalarMatrix]
            · rw [stoppedIncrement_of_not_stop hs]
              simp [hs]
          · simp only [hk, ↓reduceIte]
            ext i j; simp [scalarMatrix]
        rw [Finset.sum_congr rfl fun k _ => hterm k, sum_scalarMatrix]
        congr 1
        rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
        rw [← Finset.sum_subset (Finset.range_mono hn)]
        · apply Finset.sum_congr rfl
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          have hkL : k < L := by omega
          simp [hkL, hkn, Fin.castSucc, Fin.succ, r]
        · intro k hk hnot
          have hkn : ¬ k < n := fun h => hnot (Finset.mem_range.mpr h)
          simp [hkn]
      calc OffendedVoterModel.Foundations.Probability.massOf
              (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0)
              {ω : Fin (L + 1) → State N |
                t ≤ |∑ k : Fin n,
                  (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
                    (if stop (ω ⟨k.1, by omega⟩) then 0
                     else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|}
          = OffendedVoterModel.Foundations.Probability.massOf
              (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0)
              {ω : Fin (L + 1) → State N |
                t ≤ ‖∑ k : Fin L, Y k (ω k.castSucc) (ω k.succ)‖} := by
            congr 1
            ext ω
            simp [hYeq ω, norm_scalarMatrix]
        _ ≤ 2 * Real.exp (-(t ^ 2) /
              (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
                (64 * (1 + γt)) * t / 3))) := by
            simpa [R, V] using htail
    · -- hsym
      intro k s t'
      dsimp only [Y]
      split_ifs
      · by_cases hs : stop s
        · rw [stoppedIncrement_of_stop hs]; exact Matrix.isSymm_zero
        · rw [stoppedIncrement_of_not_stop hs]; exact scalarMatrix_isSymm _
      · exact Matrix.isSymm_zero
    · -- hmean
      intro k s
      dsimp only [Y]
      split_ifs with hk
      · by_cases hs : stop s
        · exact expectMatrix_stoppedIncrement_of_stop q hq0 hq1 hs _
        · rw [expectMatrix_stoppedIncrement_of_not_stop q hq0 hq1 hs _]
          ext i j
          fin_cases i; fin_cases j
          unfold OffendedVoterModel.Foundations.Probability.expectMatrix
          simp only [scalarMatrix, Matrix.of_apply, Matrix.zero_apply]
          have hpull : OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
              (fun t' => r ^ (n - 1 - k.1) * Wxi q hq0 hq1 s t' v) =
              r ^ (n - 1 - k.1) * OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
                (fun t' => Wxi q hq0 hq1 s t' v) := by
            unfold OffendedVoterModel.Foundations.Probability.expect
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t' _
            ring
          rw [hpull]
          have hmean0 : OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
              (fun t' => Wxi q hq0 hq1 s t' v) = 0 := by
            unfold Wxi
            rw [OffendedVoterModel.Foundations.Probability.expect_sub, OffendedVoterModel.Foundations.Probability.expect_const, sub_self]
          rw [hmean0, mul_zero]
      · ext i j
        simp [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect]
    · -- hjump
      intro k s t' ht'
      dsimp only [Y]
      split_ifs with hk
      · by_cases hs : stop s
        · rw [stoppedIncrement_of_stop hs]
          simpa using hR
        · rw [stoppedIncrement_of_not_stop hs]
          rw [stoppedStep_of_not_stop q hq0 hq1 hs] at ht'
          refine (norm_scalarMatrix_le _).trans ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
          have hrpow : r ^ (n - 1 - k.1) ≤ 1 := pow_le_one₀ hr0 hr1.le
          have hxi : |Wxi q hq0 hq1 s t' v| ≤ R :=
            abs_Wxi_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig hs ht' v
          exact (mul_le_mul hrpow hxi (abs_nonneg _) zero_le_one).trans (by simp)
      · simpa using hR
    · -- hvar
      intro ω _
      have hstep : ∀ k : Fin L,
          ‖OffendedVoterModel.Foundations.Probability.expectMatrix
              (stoppedStep q hq0 hq1 stop (ω k.castSucc))
              (fun t' => Y k (ω k.castSucc) t' * Y k (ω k.castSucc) t')‖ ≤
            if k.1 < n then (r ^ (n - 1 - k.1)) ^ 2 * R ^ 2 else 0 := by
        intro k
        refine norm_expectMatrix_mul_self_le_of_bound
          (stoppedStep q hq0 hq1 stop) (fun s t' => Y k s t')
          (fun _ => if k.1 < n then (r ^ (n - 1 - k.1)) ^ 2 * R ^ 2 else 0)
          ?_ (ω k.castSucc)
        intro s t' ht'
        dsimp only [Y]
        split_ifs with hk
        · by_cases hs : stop s
          · rw [stoppedIncrement_of_stop hs, Matrix.zero_mul, norm_zero]
            positivity
          · rw [stoppedIncrement_of_not_stop hs]
            rw [stoppedStep_of_not_stop q hq0 hq1 hs] at ht'
            have hmul : scalarMatrix (r ^ (n - 1 - k.1) * Wxi q hq0 hq1 s t' v) *
                scalarMatrix (r ^ (n - 1 - k.1) * Wxi q hq0 hq1 s t' v) =
                scalarMatrix ((r ^ (n - 1 - k.1) * Wxi q hq0 hq1 s t' v) ^ 2) := by
              ext i j; fin_cases i; fin_cases j
              simp [scalarMatrix, Matrix.mul_apply, sq]
            rw [hmul]
            refine (norm_scalarMatrix_le _).trans ?_
            rw [abs_of_nonneg (sq_nonneg _), mul_pow]
            have hxi : |Wxi q hq0 hq1 s t' v| ≤ R :=
              abs_Wxi_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig hs ht' v
            have hxi2 : (Wxi q hq0 hq1 s t' v) ^ 2 ≤ R ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hxi 2
            exact mul_le_mul_of_nonneg_left hxi2 (sq_nonneg _)
        · simp
      calc ‖∑ k : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
              (stoppedStep q hq0 hq1 stop (ω k.castSucc))
              (fun t' => Y k (ω k.castSucc) t' * Y k (ω k.castSucc) t')‖
          ≤ ∑ k : Fin L,
              ‖OffendedVoterModel.Foundations.Probability.expectMatrix
                (stoppedStep q hq0 hq1 stop (ω k.castSucc))
                (fun t' => Y k (ω k.castSucc) t' * Y k (ω k.castSucc) t')‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k : Fin L, (if k.1 < n then (r ^ (n - 1 - k.1)) ^ 2 * R ^ 2 else 0) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = (∑ k ∈ Finset.range n, (r ^ (n - 1 - k)) ^ 2) * R ^ 2 := by
            rw [Finset.sum_mul, Finset.sum_fin_eq_sum_range]
            rw [← Finset.sum_subset (Finset.range_mono hn)]
            · apply Finset.sum_congr rfl
              intro k hk
              have hkn : k < n := Finset.mem_range.mp hk
              have hkL : k < L := by omega
              simp [hkL, hkn]
            · intro k hk hnot
              have hkn : ¬ k < n := fun h => hnot (Finset.mem_range.mpr h)
              simp [hkn]
        _ ≤ (1 / (1 - r ^ 2)) * R ^ 2 :=
            mul_le_mul_of_nonneg_right (geom_sum_rev_le hr0 hr1 n) (sq_nonneg R)
        _ ≤ V := by
            have h1q : 0 < 1 - q := by linarith
            have h1mr2 : q * (1 - q) / (N : ℝ) ≤ 1 - r ^ 2 := by
              have hfac : 1 - r ^ 2 = lambdaRate0 q s0 * (2 - lambdaRate0 q s0) := by
                dsimp only [r]; ring
              rw [hfac]
              have h2m : 1 - q ≤ 2 - lambdaRate0 q s0 := by linarith
              have hlo : q / (N : ℝ) ≤ lambdaRate0 q s0 := by
                have hqN : 0 ≤ q / (N : ℝ) := by positivity
                have h2qN : 2 * q / (N : ℝ) = 2 * (q / (N : ℝ)) := by ring
                linarith
              calc q * (1 - q) / (N : ℝ)
                  = (q / (N : ℝ)) * (1 - q) := by ring
                _ ≤ lambdaRate0 q s0 * (2 - lambdaRate0 q s0) :=
                    mul_le_mul hlo h2m h1q.le (by linarith)
            have h1mr2_pos : 0 < 1 - r ^ 2 := by
              have : 0 < q * (1 - q) / (N : ℝ) := by positivity
              linarith
            have hinv : 1 / (1 - r ^ 2) ≤ (N : ℝ) / (q * (1 - q)) := by
              rw [div_le_div_iff₀ h1mr2_pos (by positivity)]
              have := (div_le_iff₀ hNpos).mp h1mr2
              linarith
            dsimp only [V]
            calc (1 / (1 - r ^ 2)) * R ^ 2
                ≤ ((N : ℝ) / (q * (1 - q))) * R ^ 2 :=
                  mul_le_mul_of_nonneg_right hinv (sq_nonneg R)
              _ = R ^ 2 * (N : ℝ) / (q * (1 - q)) := by ring

end OffendedVoterModel.Proof
