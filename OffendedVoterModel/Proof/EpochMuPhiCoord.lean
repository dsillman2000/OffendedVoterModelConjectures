module

public import OffendedVoterModel.Proof.EpochScaledVarianceQ

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Per-coordinate sharpened `V_μφ`

Proves the per-coordinate conditional second moment bound `E[incMuPhi_i^2 | s] = O(q/N)`
and the resulting path-level bound `V_μφ = O((1 - q)^2 L / (q N^3))`.
-/

/-- Coordinate constant in the sharpened `V_μφ`. -/
@[expose] noncomputable def muPhiCoordConst (ε η : ℝ) : ℝ :=
  4096 / (ε * η * (1 - η)) ^ 2

/-- Outcomes whose spin vector differs from `s` (i.e. opinion-adoption outcomes). -/
@[expose] noncomputable def spinChangedSet {N : ℕ} (s : State N) : Finset (State N) :=
  Finset.univ.filter (fun t => spinVec t ≠ spinVec s)

/-- Outcomes whose spin at `i` differs from `s`. -/
@[expose] noncomputable def spinChangedAt {N : ℕ} (s : State N) (i : Fin N) : Finset (State N) :=
  Finset.univ.filter (fun t => spinVec t i ≠ spinVec s i)

private lemma massOf_le_of_support_subset {α : Type*} [Fintype α] (μ : PMF α)
    (A B : Finset α) (h : ∀ a ∈ μ.support, a ∈ A → a ∈ B) :
    OffendedVoterModel.Foundations.Probability.massOf μ A ≤ OffendedVoterModel.Foundations.Probability.massOf μ B := by
  unfold OffendedVoterModel.Foundations.Probability.massOf
  have h1 : ∑ a ∈ A, (μ a).toReal = ∑ a ∈ Finset.univ, if a ∈ A then (μ a).toReal else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∑ a ∈ B, (μ a).toReal = ∑ a ∈ Finset.univ, if a ∈ B then (μ a).toReal else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, h2]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases haA : a ∈ A
  · by_cases haS : a ∈ μ.support
    · simp [haA, h a haS haA]
    · have hzero : (μ a).toReal = 0 := by
        rw [PMF.mem_support_iff, not_not] at haS
        simp [haS]
      simp [haA, hzero]
  · simp only [haA, ↓reduceIte]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_refl 0

/-- Adoption outcomes have mass at most `q` (restated from `EpochScaledVarianceQ`). -/
theorem massOf_spinChangedSet_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) :
    OffendedVoterModel.Foundations.Probability.massOf (stepPMF q hq0 hq1 s) (spinChangedSet s) ≤ q := by
  refine (massOf_le_of_support_subset (stepPMF q hq0 hq1 s) (spinChangedSet s)
    (adoptionSet s) ?_).trans (massOf_adoptionSet_le q hq0 hq1 s)
  intro t ht htA
  simp only [spinChangedSet, Finset.mem_filter, Finset.mem_univ, true_and] at htA
  rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, he, rfl | rfl | rfl⟩
  · exact absurd rfl htA
  · simp only [adoptionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e, he, Or.inl rfl⟩
  · simp only [adoptionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e, he, Or.inr rfl⟩
  · exact absurd rfl htA

private lemma spinVec_adoptOne_coord {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.adoptOne e) i = if i ∈ e then 1 else spinVec s i := by
  unfold spinVec State.adoptOne
  by_cases hi : i ∈ e <;> simp [hi, Sym2.mem_toFinset]

private lemma spinVec_adoptZero_coord {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.adoptZero e) i = if i ∈ e then -1 else spinVec s i := by
  unfold spinVec State.adoptZero
  by_cases hi : i ∈ e <;> simp [hi, Sym2.mem_toFinset]

private lemma massOf_pure_le_one {α : Type*} [Fintype α] (a : α) (A : Finset α) :
    OffendedVoterModel.Foundations.Probability.massOf (PMF.pure a) A ≤ 1 := by
  unfold OffendedVoterModel.Foundations.Probability.massOf
  simp only [PMF.pure_apply]
  by_cases hmem : a ∈ A
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro b hb
      have hne : b ≠ a := fun h => hmem (h ▸ hb)
      simp [hne]

private lemma massOf_pure_eq_zero_of_not_mem {α : Type*} [Fintype α] {a : α} {A : Finset α}
    (hnot : a ∉ A) :
    OffendedVoterModel.Foundations.Probability.massOf (PMF.pure a) A = 0 := by
  unfold OffendedVoterModel.Foundations.Probability.massOf
  refine Finset.sum_eq_zero fun b hb => ?_
  have hne : b ≠ a := fun h => hnot (h ▸ hb)
  simp [PMF.pure_apply, hne]

private lemma discDeg_le_N {N : ℕ} (s : State N) (i : Fin N) :
    discDeg s i ≤ (N : ℝ) := by
  unfold discDeg
  have hsub : s.discordantEdges.filter (fun e => i ∈ e) ⊆
      (Finset.univ : Finset (Fin N)).image (fun j => s(i, j)) := by
    intro e he
    have hi : i ∈ e := (Finset.mem_filter.mp he).2
    rcases Sym2.mem_iff_exists.mp hi with ⟨j, rfl⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hcard : (s.discordantEdges.filter (fun e => i ∈ e)).card ≤ N := by
    calc (s.discordantEdges.filter (fun e => i ∈ e)).card
        ≤ ((Finset.univ : Finset (Fin N)).image (fun j => s(i, j))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := by simp
  exact_mod_cast hcard

/-- **A fixed vertex flips with probability `O(1/N)`.** -/
theorem massOf_spinChangedAt_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η : ℝ} {s : State N} (hN : 2 ≤ N) (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1)
    (hd : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤ (s.discordantEdges.card : ℝ))
    (i : Fin N) :
    OffendedVoterModel.Foundations.Probability.massOf (stepPMF q hq0 hq1 s) (spinChangedAt s i) ≤
      q * (4 / (ε * (N : ℝ) * η * (1 - η))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1mη : 0 < 1 - η := sub_pos.mpr hη1
  have hfloor_pos : 0 < ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
  have hd_pos : 0 < (s.discordantEdges.card : ℝ) := lt_of_lt_of_le hfloor_pos hd
  have hne : s.discordantEdges.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp] at hd_pos
    simp at hd_pos
  unfold stepPMF
  rw [dite_eq_left hne, OffendedVoterModel.Foundations.Probability.massOf_uniformOfFinset_bind]
  have hbranch : ∀ e ∈ s.discordantEdges,
      OffendedVoterModel.Foundations.Probability.massOf
        ((outcomePMF q hq0 hq1).bind (fun k =>
          PMF.pure (match k with
          | 0 => s.adoptOne e
          | 1 => s.adoptZero e
          | _ => s.deleteEdge e)))
        (spinChangedAt s i) ≤ if i ∈ e then q else 0 := by
    intro e _
    rw [OffendedVoterModel.Foundations.Probability.massOf_bind, Fin.sum_univ_three]
    change (outcomePMF q hq0 hq1 0).toReal *
        OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.adoptOne e)) (spinChangedAt s i) +
      (outcomePMF q hq0 hq1 1).toReal *
        OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.adoptZero e)) (spinChangedAt s i) +
      (outcomePMF q hq0 hq1 2).toReal *
        OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.deleteEdge e)) (spinChangedAt s i) ≤
      if i ∈ e then q else 0
    have hdel : OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.deleteEdge e)) (spinChangedAt s i) = 0 :=
      massOf_pure_eq_zero_of_not_mem (by
        intro h
        simp only [spinChangedAt, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h rfl)
    rw [hdel, mul_zero, add_zero, outcomePMF_zero, outcomePMF_one]
    by_cases hi : i ∈ e
    · simp only [hi, ↓reduceIte]
      have h0 := massOf_pure_le_one (s.adoptOne e) (spinChangedAt s i)
      have h1 := massOf_pure_le_one (s.adoptZero e) (spinChangedAt s i)
      nlinarith
    · simp only [hi, ↓reduceIte]
      have h0 : OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.adoptOne e)) (spinChangedAt s i) = 0 :=
        massOf_pure_eq_zero_of_not_mem (by simp [spinChangedAt, spinVec_adoptOne_coord, hi])
      have h1 : OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.adoptZero e)) (spinChangedAt s i) = 0 :=
        massOf_pure_eq_zero_of_not_mem (by simp [spinChangedAt, spinVec_adoptZero_coord, hi])
      rw [h0, h1]
      norm_num
  calc ∑ e ∈ s.discordantEdges,
        (s.discordantEdges.card : ℝ)⁻¹ *
          OffendedVoterModel.Foundations.Probability.massOf
            ((outcomePMF q hq0 hq1).bind (fun k =>
              PMF.pure (match k with
              | 0 => s.adoptOne e
              | 1 => s.adoptZero e
              | _ => s.deleteEdge e)))
            (spinChangedAt s i)
      ≤ ∑ e ∈ s.discordantEdges,
          (s.discordantEdges.card : ℝ)⁻¹ * (if i ∈ e then q else 0) :=
        Finset.sum_le_sum fun e he =>
          mul_le_mul_of_nonneg_left (hbranch e he) (by positivity)
    _ = (s.discordantEdges.card : ℝ)⁻¹ * ∑ e ∈ s.discordantEdges, (if i ∈ e then q else 0) := by
        rw [← Finset.mul_sum]
    _ = (s.discordantEdges.card : ℝ)⁻¹ * (discDeg s i * q) := by
        congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ = q * (discDeg s i / (s.discordantEdges.card : ℝ)) := by ring
    _ ≤ q * ((N : ℝ) / (s.discordantEdges.card : ℝ)) := by
        gcongr
        exact discDeg_le_N s i
    _ ≤ q * ((N : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4)) := by
        gcongr
    _ = q * (4 / (ε * (N : ℝ) * η * (1 - η))) := by
        field_simp

/-- `|A i| ≤ 4` always. -/
theorem abs_A_le {N : ℕ} (hN : 1 ≤ N) (s t : State N) (i : Fin N) :
    |stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i| ≤ 4 := by
  have hNpos : 0 < N := by omega
  have hmt : |stateMeanSpin t| ≤ 1 := abs_stateMeanSpin_le t hNpos
  have hms : |stateMeanSpin s| ≤ 1 := abs_stateMeanSpin_le s hNpos
  have hpt : |statePhiVec t i| ≤ 2 := abs_statePhiVec_le t hNpos i
  have hps : |statePhiVec s i| ≤ 2 := abs_statePhiVec_le s hNpos i
  calc |stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i|
      ≤ |stateMeanSpin t * statePhiVec t i| + |stateMeanSpin s * statePhiVec s i| :=
        abs_sub _ _
    _ = |stateMeanSpin t| * |statePhiVec t i| + |stateMeanSpin s| * |statePhiVec s i| := by
        rw [abs_mul, abs_mul]
    _ ≤ 1 * 2 + 1 * 2 := by
        gcongr
    _ = 4 := by norm_num

/-- `A i = 0` when no spin changes. -/
theorem A_eq_zero_of_spinVec_eq {N : ℕ} (s t : State N) (h : spinVec t = spinVec s) (i : Fin N) :
    stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i = 0 := by
  have hμ : stateMeanSpin t = stateMeanSpin s := by
    simp [stateMeanSpin, h]
  have hφ : statePhiVec t i = statePhiVec s i := by
    simp [statePhiVec, h]
  rw [hμ, hφ, sub_self]

/-- Away from a spin change at `i`, `|A i| ≤ 16/N`. -/
theorem abs_A_le_of_spin_eq {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s t : State N} (hN : 2 ≤ N) (ht : t ∈ (stepPMF q hq0 hq1 s).support)
    (i : Fin N) (h : spinVec t i = spinVec s i) :
    |stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i| ≤ 16 / (N : ℝ) := by
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hsum_abs : ∑ j : Fin N, |spinVec t j - spinVec s j| ≤ 4 := by
    have hpt : ∀ j : Fin N, |spinVec t j - spinVec s j| = (spinVec t j - spinVec s j) ^ 2 / 2 := by
      intro j
      unfold spinVec
      split_ifs <;> norm_num
    calc ∑ j : Fin N, |spinVec t j - spinVec s j|
        = ∑ j : Fin N, (spinVec t j - spinVec s j) ^ 2 / 2 :=
          Finset.sum_congr rfl fun j _ => hpt j
      _ = (∑ j : Fin N, (spinVec t j - spinVec s j) ^ 2) / 2 := by
          rw [Finset.sum_div]
      _ ≤ 8 / 2 := by
          gcongr
          exact sum_spinVec_sub_sq_le q hq0 hq1 s t ht
      _ = 4 := by norm_num
  have hΔμ : |stateMeanSpin t - stateMeanSpin s| ≤ 4 / (N : ℝ) := by
    have hsub : stateMeanSpin t - stateMeanSpin s =
        (N : ℝ)⁻¹ * ∑ j : Fin N, (spinVec t j - spinVec s j) := by
      simp only [stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin, ← mul_sub,
        Finset.sum_sub_distrib]
    rw [hsub, abs_mul, abs_inv, abs_of_pos hNposR]
    calc (N : ℝ)⁻¹ * |∑ j : Fin N, (spinVec t j - spinVec s j)|
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |spinVec t j - spinVec s j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * 4 :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = 4 / (N : ℝ) := by ring
  have hΔφ : statePhiVec t i - statePhiVec s i = -(stateMeanSpin t - stateMeanSpin s) := by
    simp only [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
      OffendedVoterModel.Proof.SpinProduct.onesVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, h]
    ring
  have hdecomp : stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i =
      stateMeanSpin t * (statePhiVec t i - statePhiVec s i) +
        (stateMeanSpin t - stateMeanSpin s) * statePhiVec s i := by ring
  have hmt : |stateMeanSpin t| ≤ 1 := abs_stateMeanSpin_le t hNpos
  have hps : |statePhiVec s i| ≤ 2 := abs_statePhiVec_le s hNpos i
  rw [hdecomp, hΔφ]
  calc |stateMeanSpin t * -(stateMeanSpin t - stateMeanSpin s) +
          (stateMeanSpin t - stateMeanSpin s) * statePhiVec s i|
      ≤ |stateMeanSpin t * -(stateMeanSpin t - stateMeanSpin s)| +
          |(stateMeanSpin t - stateMeanSpin s) * statePhiVec s i| := abs_add_le _ _
    _ = |stateMeanSpin t| * |stateMeanSpin t - stateMeanSpin s| +
          |stateMeanSpin t - stateMeanSpin s| * |statePhiVec s i| := by
        rw [abs_mul, abs_neg, abs_mul]
    _ ≤ 1 * (4 / (N : ℝ)) + (4 / (N : ℝ)) * 2 := by
        gcongr
    _ = 12 / (N : ℝ) := by ring
    _ ≤ 16 / (N : ℝ) := by
        gcongr
        norm_num

private lemma expectMatrix_const_smul_coord {α : Type*} [Fintype α] {m : ℕ} (μ : PMF α) (c : ℝ)
    (f : α → Matrix (Fin m) (Fin m) ℝ) :
    OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun a => c • f a) =
      c • OffendedVoterModel.Foundations.Probability.expectMatrix μ f := by
  ext a b
  simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 800000 in
/-- **Per-coordinate conditional second moment.** `E[incMuPhi_i^2 | s] = O(q/N)`. -/
theorem norm_expectMatrix_incMuPhi_sq_le_coord {N : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s : State N) (hs : ¬ bootstrapStop q ε η γ γt N s) (i : Fin N) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => incMuPhi q i s t * incMuPhi q i s t)‖ ≤
      (q / (N : ℝ)) * muPhiCoordConst ε η := by
  have hnotSparse : ¬ Sparse N ε s := fun h => hs (Or.inr (Or.inl h))
  have hnotNear : ¬ NearBoundary N η s := fun h => hs (Or.inr (Or.inr (Or.inl h)))
  have hgood : GoodGraph N γ γt s := by
    by_contra hng
    exact hs (Or.inr (Or.inr (Or.inr hng)))
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1mη : (0 : ℝ) < 1 - η := by linarith
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
  have hp_ge : ε ≤ edgeDensity N s := by
    have h1 : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hnotSparse
    unfold edgeDensity
    rwa [le_div_iff₀ hCpos]
  have hp_le_one : edgeDensity N s ≤ 1 := by
    unfold edgeDensity
    rw [div_le_one hCpos]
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
  have hε_le_one : ε ≤ 1 := hp_ge.trans hp_le_one
  have hd_ge_p := discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ hN hNbig
  have hfac_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
  have hd_ge : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤ (s.discordantEdges.card : ℝ) := by
    calc ε * (N : ℝ) ^ 2 * η * (1 - η) / 4
        = ε * ((N : ℝ) ^ 2 * η * (1 - η) / 4) := by ring
      _ ≤ edgeDensity N s * ((N : ℝ) ^ 2 * η * (1 - η) / 4) :=
          mul_le_mul_of_nonneg_right hp_ge hfac_nonneg
      _ = edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by ring
      _ ≤ (s.discordantEdges.card : ℝ) := hd_ge_p
  have hd_pos : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    have hpos : (0 : ℝ) < ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
    linarith
  set μ := stepPMF q hq0 hq1 s
  set A : State N → ℝ := fun t =>
    stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
  set B : ℝ :=
    (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
  set C : ℝ :=
    ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
      (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))
  have hmul_eq : ∀ t : State N,
      incMuPhi q i s t * incMuPhi q i s t = scalarMatrix ((A t + B - C) ^ 2) := by
    intro t
    ext a b
    fin_cases a; fin_cases b
    simp only [incMuPhi, scalarMatrix, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, A, B, C]
    ring
  have hexp_eq :
      OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun t => incMuPhi q i s t * incMuPhi q i s t) =
        scalarMatrix (∑ t : State N, (μ t).toReal * (A t + B - C) ^ 2) := by
    ext a b
    fin_cases a; fin_cases b
    simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect, hmul_eq,
      scalarMatrix, Matrix.of_apply]
  have hsum_nonneg : 0 ≤ ∑ t : State N, (μ t).toReal * (A t + B - C) ^ 2 :=
    Finset.sum_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hnorm_le :
      ‖OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun t => incMuPhi q i s t * incMuPhi q i s t)‖ ≤
        ∑ t : State N, (μ t).toReal * (A t + B - C) ^ 2 := by
    rw [hexp_eq]
    exact (norm_scalarMatrix_le _).trans (le_of_eq (abs_of_nonneg hsum_nonneg))
  have hsum_one : ∑ t : State N, (μ t).toReal = 1 := by
    have h := OffendedVoterModel.Foundations.Probability.expect_const μ (1 : ℝ)
    simpa [OffendedVoterModel.Foundations.Probability.expect] using h
  have hsplit : ∑ t : State N, (μ t).toReal * (A t + B - C) ^ 2 ≤
      3 * (∑ t : State N, (μ t).toReal * (A t) ^ 2) + 3 * B ^ 2 + 3 * C ^ 2 := by
    have hpt : ∀ t : State N, (A t + B - C) ^ 2 ≤ 3 * (A t) ^ 2 + 3 * B ^ 2 + 3 * C ^ 2 := by
      intro t
      nlinarith [sq_nonneg (A t - B), sq_nonneg (A t + C), sq_nonneg (B + C)]
    calc ∑ t : State N, (μ t).toReal * (A t + B - C) ^ 2
        ≤ ∑ t : State N, (μ t).toReal * (3 * (A t) ^ 2 + 3 * B ^ 2 + 3 * C ^ 2) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) ENNReal.toReal_nonneg
      _ = 3 * (∑ t : State N, (μ t).toReal * (A t) ^ 2) +
            (3 * B ^ 2) * (∑ t : State N, (μ t).toReal) +
            (3 * C ^ 2) * (∑ t : State N, (μ t).toReal) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun t _ => by ring
            · refine Finset.sum_congr rfl fun t _ => by ring
          · refine Finset.sum_congr rfl fun t _ => by ring
      _ = 3 * (∑ t : State N, (μ t).toReal * (A t) ^ 2) + 3 * B ^ 2 + 3 * C ^ 2 := by
          rw [hsum_one]; ring
  -- Bound E[A^2]
  have hEA2 : ∑ t : State N, (μ t).toReal * (A t) ^ 2 ≤
      (q / (N : ℝ)) * (64 / (ε * η * (1 - η)) + 256 / (N : ℝ)) := by
    have hpt : ∀ t : State N, (μ t).toReal * (A t) ^ 2 ≤
        (if t ∈ spinChangedAt s i then (μ t).toReal * 16 else 0) +
          (if t ∈ spinChangedSet s then (μ t).toReal * (256 / (N : ℝ) ^ 2) else 0) := by
      intro t
      by_cases htS : t ∈ μ.support
      · by_cases hti : t ∈ spinChangedAt s i
        · have hA4 : (A t) ^ 2 ≤ 16 := by
            have h1 := abs_A_le (by omega : 1 ≤ N) s t i
            rw [← sq_abs]
            nlinarith [abs_nonneg (A t)]
          have h2 : 0 ≤ if t ∈ spinChangedSet s then (μ t).toReal * (256 / (N : ℝ) ^ 2) else 0 := by
            split_ifs
            · exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
            · exact le_refl 0
          simp only [hti, ↓reduceIte]
          linarith [mul_le_mul_of_nonneg_left hA4 (ENNReal.toReal_nonneg (a := μ t))]
        · by_cases hts : t ∈ spinChangedSet s
          · have hspin_eq : spinVec t i = spinVec s i := by
              simpa [spinChangedAt] using hti
            have hA16 : (A t) ^ 2 ≤ 256 / (N : ℝ) ^ 2 := by
              have h1 := abs_A_le_of_spin_eq q hq0 hq1 hN htS i hspin_eq
              rw [← sq_abs]
              calc |A t| ^ 2 ≤ (16 / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
                _ = 256 / (N : ℝ) ^ 2 := by ring
            simp only [hti, hts, ↓reduceIte, zero_add]
            exact mul_le_mul_of_nonneg_left hA16 ENNReal.toReal_nonneg
          · have hspin_eq : spinVec t = spinVec s := by
              simpa [spinChangedSet] using hts
            have hA0 : A t = 0 := A_eq_zero_of_spinVec_eq s t hspin_eq i
            simp [hti, hts, hA0]
      · have hzero : (μ t).toReal = 0 := by
          rw [PMF.mem_support_iff, not_not] at htS
          simp [htS]
        simp [hzero]
    calc ∑ t : State N, (μ t).toReal * (A t) ^ 2
        ≤ ∑ t : State N,
            ((if t ∈ spinChangedAt s i then (μ t).toReal * 16 else 0) +
              (if t ∈ spinChangedSet s then (μ t).toReal * (256 / (N : ℝ) ^ 2) else 0)) :=
          Finset.sum_le_sum fun t _ => hpt t
      _ = (∑ t ∈ spinChangedAt s i, (μ t).toReal) * 16 +
            (∑ t ∈ spinChangedSet s, (μ t).toReal) * (256 / (N : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = OffendedVoterModel.Foundations.Probability.massOf μ (spinChangedAt s i) * 16 +
            OffendedVoterModel.Foundations.Probability.massOf μ (spinChangedSet s) * (256 / (N : ℝ) ^ 2) := rfl
      _ ≤ (q * (4 / (ε * (N : ℝ) * η * (1 - η)))) * 16 + q * (256 / (N : ℝ) ^ 2) := by
          have hm1 := massOf_spinChangedAt_le q hq0 hq1 hN hε0 hη0 hη1 hd_ge i
          have hm2 := massOf_spinChangedSet_le q hq0 hq1 s
          gcongr
      _ = (q / (N : ℝ)) * (64 / (ε * η * (1 - η)) + 256 / (N : ℝ)) := by
          field_simp
          ring
  -- Bound |B| and |C|
  set u : ℝ := q / (ε * η * (1 - η))
  have hB : |B| ≤ 8 * u / (N : ℝ) := by
    have hmu_s : |stateMeanSpin s| ≤ 1 := abs_stateMeanSpin_le s hNpos
    have hlap := abs_laplacian_mulVec_statePhiVec_le s hNpos i
    have hcoef0 : 0 ≤ q / (2 * (s.discordantEdges.card : ℝ)) := by positivity
    simp only [B, abs_mul, abs_of_nonneg hcoef0]
    have h1 : q / (2 * (s.discordantEdges.card : ℝ)) * |stateMeanSpin s| *
        |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤
        q / (2 * (s.discordantEdges.card : ℝ)) * 1 * (4 * (N : ℝ)) := by
      have hstep1 : q / (2 * (s.discordantEdges.card : ℝ)) * |stateMeanSpin s| ≤
          q / (2 * (s.discordantEdges.card : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hmu_s hcoef0
      exact mul_le_mul hstep1 hlap (abs_nonneg _) (by positivity)
    refine h1.trans ?_
    have hden : 2 * (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4) ≤ 2 * (s.discordantEdges.card : ℝ) := by
      linarith
    have hdiv : q / (2 * (s.discordantEdges.card : ℝ)) ≤
        q / (2 * (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4)) :=
      div_le_div_of_nonneg_left hq0 (by positivity) hden
    calc q / (2 * (s.discordantEdges.card : ℝ)) * 1 * (4 * (N : ℝ))
        ≤ q / (2 * (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4)) * 1 * (4 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv zero_le_one) (by positivity)
      _ = 8 * u / (N : ℝ) := by
          simp only [u]
          field_simp
          ring
  have hC : |C| ≤ 2 * q / (N : ℝ) := by
    have hdd : discDeg s i ≤ (s.discordantEdges.card : ℝ) := discDeg_le_discCard s i
    have hdd0 : 0 ≤ discDeg s i := by unfold discDeg; positivity
    have h2d0 : 0 ≤ 2 * (s.discordantEdges.card : ℝ) / (N : ℝ) := by positivity
    have h2d_le : 2 * (s.discordantEdges.card : ℝ) / (N : ℝ) ≤ (s.discordantEdges.card : ℝ) := by
      rw [div_le_iff₀ hNposR]
      nlinarith [hd_pos, hN2]
    have hdiff : |discDeg s i - 2 * (s.discordantEdges.card : ℝ) / (N : ℝ)| ≤
        (s.discordantEdges.card : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have hcoef0 : 0 ≤ (2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ)) := by positivity
    simp only [C, abs_mul, abs_of_nonneg hcoef0]
    calc (2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ)) *
          |discDeg s i - 2 * (s.discordantEdges.card : ℝ) / (N : ℝ)|
        ≤ (2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ)) * (s.discordantEdges.card : ℝ) :=
          mul_le_mul_of_nonneg_left hdiff hcoef0
      _ = 2 * q / (N : ℝ) := by field_simp
  -- Combine all three terms
  set D : ℝ := ε * η * (1 - η)
  have hD_pos : 0 < D := by positivity
  have hD_le_one : D ≤ 1 := by
    have hη_le : η * (1 - η) ≤ 1 := by nlinarith [sq_nonneg (η - 1 / 2)]
    have hD_eq : D = ε * (η * (1 - η)) := by ring
    rw [hD_eq]
    nlinarith
  have hD_sq_le_D : D ^ 2 ≤ D := by nlinarith
  have hD_sq_le_one : D ^ 2 ≤ 1 := by nlinarith
  have hinv_D : 1 / D ≤ 1 / D ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hD_pos) hD_sq_le_D
  have hone_le_invD2 : 1 ≤ 1 / D ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hD_pos)]
    linarith
  have hinvN_le : 1 / (N : ℝ) ≤ 1 / D ^ 2 := by
    have h1 : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNposR]
      exact hN1
    exact h1.trans hone_le_invD2
  have hB2 : 3 * B ^ 2 ≤ (q / (N : ℝ)) * (192 / D ^ 2) := by
    have hsq : B ^ 2 ≤ (8 * u / (N : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have hqN : q / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNposR]
      linarith
    calc 3 * B ^ 2
        ≤ 3 * (8 * u / (N : ℝ)) ^ 2 := by linarith
      _ = (q / (N : ℝ)) * (q / (N : ℝ)) * (192 / D ^ 2) := by
          simp only [u, D]
          field_simp
          ring
      _ ≤ (q / (N : ℝ)) * 1 * (192 / D ^ 2) := by
          gcongr
      _ = (q / (N : ℝ)) * (192 / D ^ 2) := by ring
  have hC2 : 3 * C ^ 2 ≤ (q / (N : ℝ)) * (12 / D ^ 2) := by
    have hsq : C ^ 2 ≤ (2 * q / (N : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hC 2
    have hqN : q / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNposR]
      linarith
    calc 3 * C ^ 2
        ≤ 3 * (2 * q / (N : ℝ)) ^ 2 := by linarith
      _ = (q / (N : ℝ)) * (q / (N : ℝ)) * 12 := by ring
      _ ≤ (q / (N : ℝ)) * 1 * (12 * (1 / D ^ 2)) := by
          gcongr
          linarith
      _ = (q / (N : ℝ)) * (12 / D ^ 2) := by ring
  have hA2_comb : 3 * (∑ t : State N, (μ t).toReal * (A t) ^ 2) ≤
      (q / (N : ℝ)) * (960 / D ^ 2) := by
    calc 3 * (∑ t : State N, (μ t).toReal * (A t) ^ 2)
        ≤ 3 * ((q / (N : ℝ)) * (64 / D + 256 / (N : ℝ))) := by
          gcongr
      _ = (q / (N : ℝ)) * (192 * (1 / D) + 768 * (1 / (N : ℝ))) := by ring
      _ ≤ (q / (N : ℝ)) * (192 * (1 / D ^ 2) + 768 * (1 / D ^ 2)) := by
          gcongr
      _ = (q / (N : ℝ)) * (960 / D ^ 2) := by ring
  calc ‖OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun t => incMuPhi q i s t * incMuPhi q i s t)‖
      ≤ ∑ t : State N, (μ t).toReal * (A t + B - C) ^ 2 := hnorm_le
    _ ≤ 3 * (∑ t : State N, (μ t).toReal * (A t) ^ 2) + 3 * B ^ 2 + 3 * C ^ 2 := hsplit
    _ ≤ (q / (N : ℝ)) * (960 / D ^ 2) + (q / (N : ℝ)) * (192 / D ^ 2) +
          (q / (N : ℝ)) * (12 / D ^ 2) := by linarith
    _ = (q / (N : ℝ)) * (1164 / D ^ 2) := by ring
    _ ≤ (q / (N : ℝ)) * (4096 / D ^ 2) := by
        gcongr
        norm_num
    _ = (q / (N : ℝ)) * muPhiCoordConst ε η := by
        simp only [muPhiCoordConst, D]

/-- **Path-level sharpened `V_μφ`.** -/
theorem norm_sum_scaled_incMuPhi_sq_le_coord {N : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 0) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (ω : Fin (L + 1) → State N) (i : Fin N)
    (hact : ∀ n : Fin L, ¬ bootstrapStop q ε η γ γt N (ω n.castSucc)) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
      (fun t' =>
        (((1 - q) / (q * (N : ℝ))) • incMuPhi q i (ω n.castSucc) t') *
        (((1 - q) / (q * (N : ℝ))) • incMuPhi q i (ω n.castSucc) t'))‖ ≤
      (L : ℝ) * ((1 - q) / (q * (N : ℝ))) ^ 2 * ((q / (N : ℝ)) * muPhiCoordConst ε η) := by
  let _ := hq
  set c : ℝ := (1 - q) / (q * (N : ℝ))
  calc
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
        (fun t' =>
          (c • incMuPhi q i (ω n.castSucc) t') *
          (c • incMuPhi q i (ω n.castSucc) t'))‖
      ≤ ∑ n : Fin L,
          ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
            (fun t' =>
              (c • incMuPhi q i (ω n.castSucc) t') *
              (c • incMuPhi q i (ω n.castSucc) t'))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n : Fin L,
          c ^ 2 * ((q / (N : ℝ)) * muPhiCoordConst ε η) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hmul :
            (fun t' =>
              (c • incMuPhi q i (ω n.castSucc) t') *
              (c • incMuPhi q i (ω n.castSucc) t')) =
            (fun t' =>
              (c * c) • (incMuPhi q i (ω n.castSucc) t' *
                incMuPhi q i (ω n.castSucc) t')) := by
          funext t'
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hmul, expectMatrix_const_smul_coord, norm_smul, Real.norm_eq_abs, abs_mul_self, ← sq]
        exact mul_le_mul_of_nonneg_left
          (norm_expectMatrix_incMuPhi_sq_le_coord hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig
            (ω n.castSucc) (hact n) i)
          (sq_nonneg c)
    _ = (L : ℝ) * c ^ 2 * ((q / (N : ℝ)) * muPhiCoordConst ε η) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **`V_μφ = O((1−q)²L/(qN³))`.** -/
theorem norm_sum_scaled_incMuPhi_sq_le_cubic {N : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 0) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (ω : Fin (L + 1) → State N) (i : Fin N)
    (hact : ∀ n : Fin L, ¬ bootstrapStop q ε η γ γt N (ω n.castSucc)) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
      (fun t' =>
        (((1 - q) / (q * (N : ℝ))) • incMuPhi q i (ω n.castSucc) t') *
        (((1 - q) / (q * (N : ℝ))) • incMuPhi q i (ω n.castSucc) t'))‖ ≤
      muPhiCoordConst ε η * (1 - q) ^ 2 * (L : ℝ) / (q * (N : ℝ) ^ 3) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h := norm_sum_scaled_incMuPhi_sq_le_coord hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγ hNbig L ω i hact
  refine h.trans_eq ?_
  field_simp

end OffendedVoterModel.Proof
