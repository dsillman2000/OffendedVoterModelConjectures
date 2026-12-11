module

public import OffendedVoterModel.Proof.EpochTelescoping
public import OffendedVoterModel.Proof.EpochJumpBounds

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Loewner rank-two square bound and `φφᵀ` jump bound
-/

private lemma rankOne_apply {N : ℕ} (w s : Fin N → ℝ) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.rankOne w s i j = w i * s j := by
  have h := congr_fun (congr_fun
    (OffendedVoterModel.Proof.SpinProduct.hadamard_rankOne (Matrix.of fun _ _ => (1 : ℝ)) w s) i) j
  simpa [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h

/-- **Loewner bound for a symmetric rank-two square.** For all `x`,
`xᵀ (uφᵀ + φuᵀ)² x ≤ xᵀ (2(uᵀu) φφᵀ + 2(φᵀφ) uuᵀ) x`. -/
theorem rankOne_add_sq_quadform_le_dotProduct {N : ℕ} (u φ x : Fin N → ℝ) :
    x ⬝ᵥ ((OffendedVoterModel.Proof.SpinProduct.rankOne u φ +
          OffendedVoterModel.Proof.SpinProduct.rankOne φ u) *ᵥ
        ((OffendedVoterModel.Proof.SpinProduct.rankOne u φ +
          OffendedVoterModel.Proof.SpinProduct.rankOne φ u) *ᵥ x))
      ≤ x ⬝ᵥ (((2 * (u ⬝ᵥ u)) • OffendedVoterModel.Proof.SpinProduct.rankOne φ φ +
          (2 * (φ ⬝ᵥ φ)) • OffendedVoterModel.Proof.SpinProduct.rankOne u u) *ᵥ x) := by
  have hrank : ∀ (a b v : Fin N → ℝ),
      OffendedVoterModel.Proof.SpinProduct.rankOne a b *ᵥ v = (b ⬝ᵥ v) • a := by
    intro a b v
    ext i
    simp only [Matrix.mulVec, dotProduct, rankOne_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  set a : ℝ := φ ⬝ᵥ x
  set b : ℝ := u ⬝ᵥ x
  have hM : (OffendedVoterModel.Proof.SpinProduct.rankOne u φ +
        OffendedVoterModel.Proof.SpinProduct.rankOne φ u) *ᵥ x = a • u + b • φ := by
    rw [Matrix.add_mulVec, hrank, hrank]
  have hLHS :
      x ⬝ᵥ ((OffendedVoterModel.Proof.SpinProduct.rankOne u φ +
            OffendedVoterModel.Proof.SpinProduct.rankOne φ u) *ᵥ
          ((OffendedVoterModel.Proof.SpinProduct.rankOne u φ +
            OffendedVoterModel.Proof.SpinProduct.rankOne φ u) *ᵥ x))
        = (a • u + b • φ) ⬝ᵥ (a • u + b • φ) := by
    rw [hM, Matrix.add_mulVec, hrank, hrank]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      a, b]
    rw [dotProduct_comm x u, dotProduct_comm x φ, dotProduct_comm φ u]
    ring
  have hRHS :
      x ⬝ᵥ (((2 * (u ⬝ᵥ u)) • OffendedVoterModel.Proof.SpinProduct.rankOne φ φ +
            (2 * (φ ⬝ᵥ φ)) • OffendedVoterModel.Proof.SpinProduct.rankOne u u) *ᵥ x)
        = 2 * (u ⬝ᵥ u) * a ^ 2 + 2 * (φ ⬝ᵥ φ) * b ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hrank, hrank]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, a, b]
    rw [dotProduct_comm x u, dotProduct_comm x φ]
    ring
  rw [hLHS, hRHS]
  have hdiff :
      (2 * (u ⬝ᵥ u) * a ^ 2 + 2 * (φ ⬝ᵥ φ) * b ^ 2) -
        (a • u + b • φ) ⬝ᵥ (a • u + b • φ)
        = (a • u - b • φ) ⬝ᵥ (a • u - b • φ) := by
    simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm φ u]
    ring
  have hnonneg : 0 ≤ (a • u - b • φ) ⬝ᵥ (a • u - b • φ) := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

private lemma spinVec_diff_of_discordant_flip {N : ℕ} (s t : State N)
    (h : ∃ e ∈ s.discordantEdges, t = s.adoptOne e ∨ t = s.adoptZero e) :
    ∃ w : Fin N, ∀ i : Fin N, i ≠ w → spinVec t i = spinVec s i := by
  obtain ⟨e, he, ht⟩ := h
  induction e using Sym2.ind with
  | _ u v =>
    have hd : s.isDiscordant s(u, v) = true := (Finset.mem_filter.mp he).2
    rw [State.isDiscordant_mk] at hd
    rcases ht with rfl | rfl
    · by_cases hu : u ∈ s.ones
      · refine ⟨v, fun i hiv => ?_⟩
        unfold spinVec State.adoptOne
        by_cases hi : i ∈ s(u, v)
        · have hiu : i = u := by
            rw [Sym2.mem_iff] at hi
            exact hi.resolve_right hiv
          subst hiu
          simp [hu, Sym2.mem_toFinset]
        · simp [hi, Sym2.mem_toFinset]
      · refine ⟨u, fun i hiu => ?_⟩
        have hv : v ∈ s.ones := by
          by_contra hv
          simp [hu, hv] at hd
        unfold spinVec State.adoptOne
        by_cases hi : i ∈ s(u, v)
        · have hiv : i = v := by
            rw [Sym2.mem_iff] at hi
            exact hi.resolve_left hiu
          subst hiv
          simp [hv, Sym2.mem_toFinset]
        · simp [hi, Sym2.mem_toFinset]
    · by_cases hu : u ∈ s.ones
      · refine ⟨u, fun i hiu => ?_⟩
        have hv : v ∉ s.ones := by
          intro hv
          simp [hu, hv] at hd
        unfold spinVec State.adoptZero
        by_cases hi : i ∈ s(u, v)
        · have hiv : i = v := by
            rw [Sym2.mem_iff] at hi
            exact hi.resolve_left hiu
          subst hiv
          simp [hv, Sym2.mem_toFinset]
        · simp [hi, Sym2.mem_toFinset]
      · refine ⟨v, fun i hiv => ?_⟩
        unfold spinVec State.adoptZero
        by_cases hi : i ∈ s(u, v)
        · have hiu : i = u := by
            rw [Sym2.mem_iff] at hi
            exact hi.resolve_right hiv
          subst hiu
          simp [hu, Sym2.mem_toFinset]
        · simp [hi, Sym2.mem_toFinset]

private lemma norm_spinProd_sub_le_of_single_flip {N : ℕ} (s t : State N) (w : Fin N)
    (hw : ∀ i : Fin N, i ≠ w → spinVec t i = spinVec s i) :
    ‖spinProd t - spinProd s‖ ≤ 4 * Real.sqrt (N : ℝ) := by
  refine (l2_opNorm_le_frobenius (spinProd t - spinProd s)).trans ?_
  have h16N : 4 * Real.sqrt (N : ℝ) = Real.sqrt (16 * (N : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    rw [h4]
  rw [h16N]
  apply Real.sqrt_le_sqrt
  have hsq : ∀ (st : State N) (i : Fin N), (spinVec st i) ^ 2 = 1 := by
    intro st i
    unfold spinVec
    split_ifs <;> norm_num
  have hdiff_sq : (spinVec t w - spinVec s w) ^ 2 ≤ 4 := by
    unfold spinVec
    split_ifs <;> norm_num
  have hentry : ∀ i j : Fin N,
      ((spinProd t - spinProd s) i j) ^ 2 ≤
        (if i = w then 4 else 0) + (if j = w then 4 else 0) := by
    intro i j
    simp only [Matrix.sub_apply, spinProd, Matrix.of_apply]
    by_cases hi : i = w
    · subst hi
      by_cases hj : j = i
      · subst hj
        have hts : spinVec t j * spinVec t j - spinVec s j * spinVec s j = 0 := by
          have ht1 := hsq t j
          have hs1 := hsq s j
          nlinarith
        rw [hts]
        norm_num
      · rw [hw j hj]
        have hfac : (spinVec t i * spinVec s j - spinVec s i * spinVec s j) ^ 2 =
            (spinVec t i - spinVec s i) ^ 2 * (spinVec s j) ^ 2 := by ring
        rw [hfac, hsq s j, mul_one]
        simp [hj]
        exact hdiff_sq
    · by_cases hj : j = w
      · subst hj
        rw [hw i hi]
        have hfac : (spinVec s i * spinVec t j - spinVec s i * spinVec s j) ^ 2 =
            (spinVec s i) ^ 2 * (spinVec t j - spinVec s j) ^ 2 := by ring
        rw [hfac, hsq s i, one_mul]
        simp [hi]
        exact hdiff_sq
      · rw [hw i hi, hw j hj, sub_self]
        simp [hi, hj]
  calc ∑ i : Fin N, ∑ j : Fin N, ((spinProd t - spinProd s) i j) ^ 2
      ≤ ∑ i : Fin N, ∑ j : Fin N, ((if i = w then (4 : ℝ) else 0) + (if j = w then 4 else 0)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = 8 * (N : ℝ) := by
        simp [Finset.sum_add_distrib]
        ring
    _ ≤ 16 * (N : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- **Jump bound for the `φφᵀ` observable.** Along one supported voter step the centered
spin-product matrix changes by at most `16√N + 16` in operator norm. -/
theorem norm_phiMatrix_diff_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖phiMatrix t - phiMatrix s‖ ≤ 16 * Real.sqrt (N : ℝ) + 16 := by
  by_cases hN : N = 0
  · subst hN
    have hzero : phiMatrix t - phiMatrix s = 0 := by
      ext i j
      exact Fin.elim0 i
    rw [hzero, norm_zero]
    positivity
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hPi : ‖piPerp N‖ ≤ 2 := norm_piPerp_le hNpos
    have hdecomp : phiMatrix t - phiMatrix s = piPerp N * (spinProd t - spinProd s) * piPerp N := by
      unfold phiMatrix
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hspin : ‖spinProd t - spinProd s‖ ≤ 4 * Real.sqrt (N : ℝ) := by
      rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, he, rfl | rfl | rfl⟩
      · rw [sub_self, norm_zero]; positivity
      · obtain ⟨w, hw⟩ := spinVec_diff_of_discordant_flip s (s.adoptOne e) ⟨e, he, Or.inl rfl⟩
        exact norm_spinProd_sub_le_of_single_flip s (s.adoptOne e) w hw
      · obtain ⟨w, hw⟩ := spinVec_diff_of_discordant_flip s (s.adoptZero e) ⟨e, he, Or.inr rfl⟩
        exact norm_spinProd_sub_le_of_single_flip s (s.adoptZero e) w hw
      · have hsame : spinProd (s.deleteEdge e) = spinProd s := rfl
        rw [hsame, sub_self, norm_zero]; positivity
    rw [hdecomp]
    calc ‖piPerp N * (spinProd t - spinProd s) * piPerp N‖
        ≤ ‖piPerp N * (spinProd t - spinProd s)‖ * ‖piPerp N‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖piPerp N‖ * ‖spinProd t - spinProd s‖) * ‖piPerp N‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ (2 * (4 * Real.sqrt (N : ℝ))) * 2 := by gcongr
      _ = 16 * Real.sqrt (N : ℝ) := by ring
      _ ≤ 16 * Real.sqrt (N : ℝ) + 16 := by linarith

end OffendedVoterModel.Proof
