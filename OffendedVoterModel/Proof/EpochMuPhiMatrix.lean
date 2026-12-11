module

public import OffendedVoterModel.Proof.EpochDriftAssembly

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Matrix-valued `μφ` Freedman tail

Proves the symmetric rank-two operator-norm bound, the sharp L2 jump bound for the
`μφ` increment vector `incMuPhiVec`, and the matrix Freedman tail for the stopped
rank-two `μφ` martingale.
-/

/-- The absolute jump constant for the whole vector `incMuPhiVec`. -/
@[expose] noncomputable def muPhiJumpConst (q ε η : ℝ) : ℝ :=
  64 * (1 + 4 * q / (ε * η * (1 - η)))

private lemma rankOne_apply_eq {N : ℕ} (u v : Fin N → ℝ) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.rankOne u v i j = u i * v j := by
  have h := congrFun (congrFun
    (OffendedVoterModel.Proof.SpinProduct.hadamard_rankOne (Matrix.of fun _ _ : Fin N => (1 : ℝ)) u v) i) j
  simpa [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h

/-- `rankTwo` is symmetric. -/
theorem rankTwo_isSymm {N : ℕ} (v : Fin N → ℝ) : (rankTwo v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, rankTwo, Matrix.add_apply, rankOne_apply_eq,
    OffendedVoterModel.Proof.SpinProduct.onesVec]
  ring

/-- **Operator-norm bound for `rankTwo`.** `‖rankTwo v‖ ≤ 2√N ‖v‖₂`. -/
theorem norm_rankTwo_le_sqrt {N : ℕ} (v : Fin N → ℝ) :
    ‖rankTwo v‖ ≤ 2 * Real.sqrt (N : ℝ) *
      Real.sqrt (∑ i : Fin N, (v i) ^ 2) := by
  have h := norm_rankTwo_le_sqrt_mul_l2 v
  have hnorm : ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : Fin N, (v i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rwa [hnorm] at h

/-- Every state has spin vector with squared norm `N`. -/
theorem sum_spinVec_sq {N : ℕ} (s : State N) : ∑ i : Fin N, (spinVec s i) ^ 2 = (N : ℝ) := by
  have hterm : ∀ i : Fin N, (spinVec s i) ^ 2 = 1 := by
    intro i
    unfold spinVec
    split_ifs <;> norm_num
  simp [hterm]

private lemma spinVec_adoptOne_eq {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.adoptOne e) i = if i ∈ e then 1 else spinVec s i := by
  unfold spinVec State.adoptOne
  by_cases hi : i ∈ e <;> simp [hi, Sym2.mem_toFinset]

private lemma spinVec_adoptZero_eq {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.adoptZero e) i = if i ∈ e then -1 else spinVec s i := by
  unfold spinVec State.adoptZero
  by_cases hi : i ∈ e <;> simp [hi, Sym2.mem_toFinset]

private lemma spinVec_deleteEdge_eq {N : ℕ} (s : State N) (e : Sym2 (Fin N)) (i : Fin N) :
    spinVec (s.deleteEdge e) i = spinVec s i := by
  rfl

private lemma abs_spinVec_le_one {N : ℕ} (s : State N) (i : Fin N) :
    |spinVec s i| ≤ 1 := by
  unfold spinVec
  split_ifs <;> norm_num

lemma sum_abs_spinVec_sub_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ∑ i : Fin N, |spinVec t i - spinVec s i| ≤ 4 := by
  rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, _, rfl | rfl | rfl⟩
  · simp
  · refine Sym2.ind (fun u v => ?_) e
    have hle : ∀ i : Fin N, |spinVec (s.adoptOne s(u, v)) i - spinVec s i| ≤
        (if i = u then (2 : ℝ) else 0) + (if i = v then (2 : ℝ) else 0) := by
      intro i
      rw [spinVec_adoptOne_eq]
      by_cases hu : i = u
      · subst hu
        have hs : |spinVec s i| ≤ 1 := abs_spinVec_le_one s i
        simp only [Sym2.mem_iff, true_or, ↓reduceIte]
        have hsub : |1 - spinVec s i| ≤ 2 := by
          have := abs_sub (1 : ℝ) (spinVec s i)
          norm_num at this
          linarith
        split_ifs <;> linarith
      · by_cases hv : i = v
        · subst hv
          have hs : |spinVec s i| ≤ 1 := abs_spinVec_le_one s i
          simp only [Sym2.mem_iff, or_true, ↓reduceIte, hu]
          have hsub : |1 - spinVec s i| ≤ 2 := by
            have := abs_sub (1 : ℝ) (spinVec s i)
            norm_num at this
            linarith
          linarith
        · simp [Sym2.mem_iff, hu, hv]
    calc ∑ i : Fin N, |spinVec (s.adoptOne s(u, v)) i - spinVec s i|
        ≤ ∑ i : Fin N, ((if i = u then (2 : ℝ) else 0) + (if i = v then (2 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => hle i
      _ = 4 := by simp [Finset.sum_add_distrib]; norm_num
  · refine Sym2.ind (fun u v => ?_) e
    have hle : ∀ i : Fin N, |spinVec (s.adoptZero s(u, v)) i - spinVec s i| ≤
        (if i = u then (2 : ℝ) else 0) + (if i = v then (2 : ℝ) else 0) := by
      intro i
      rw [spinVec_adoptZero_eq]
      by_cases hu : i = u
      · subst hu
        have hs : |spinVec s i| ≤ 1 := abs_spinVec_le_one s i
        simp only [Sym2.mem_iff, true_or, ↓reduceIte]
        have hsub : |-1 - spinVec s i| ≤ 2 := by
          have := abs_sub (-1 : ℝ) (spinVec s i)
          norm_num at this
          linarith
        split_ifs <;> linarith
      · by_cases hv : i = v
        · subst hv
          have hs : |spinVec s i| ≤ 1 := abs_spinVec_le_one s i
          simp only [Sym2.mem_iff, or_true, ↓reduceIte, hu]
          have hsub : |-1 - spinVec s i| ≤ 2 := by
            have := abs_sub (-1 : ℝ) (spinVec s i)
            norm_num at this
            linarith
          linarith
        · simp [Sym2.mem_iff, hu, hv]
    calc ∑ i : Fin N, |spinVec (s.adoptZero s(u, v)) i - spinVec s i|
        ≤ ∑ i : Fin N, ((if i = u then (2 : ℝ) else 0) + (if i = v then (2 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => hle i
      _ = 4 := by simp [Finset.sum_add_distrib]; norm_num
  · simp [spinVec_deleteEdge_eq]

/-- Along a supported step, the spin vector changes in at most two coordinates, each by
at most `2` in absolute value. Hence `∑ i, (spinVec t i - spinVec s i)^2 ≤ 8`. -/
theorem sum_spinVec_sub_sq_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ∑ i : Fin N, (spinVec t i - spinVec s i) ^ 2 ≤ 8 := by
  have hterm : ∀ i : Fin N, (spinVec t i - spinVec s i) ^ 2 ≤
      2 * |spinVec t i - spinVec s i| := by
    intro i
    have ht1 : |spinVec t i| ≤ 1 := abs_spinVec_le_one t i
    have hs1 : |spinVec s i| ≤ 1 := abs_spinVec_le_one s i
    have hdiff : |spinVec t i - spinVec s i| ≤ 2 := by
      have := abs_sub (spinVec t i) (spinVec s i)
      linarith
    rw [← sq_abs]
    nlinarith [abs_nonneg (spinVec t i - spinVec s i)]
  calc ∑ i : Fin N, (spinVec t i - spinVec s i) ^ 2
      ≤ ∑ i : Fin N, 2 * |spinVec t i - spinVec s i| :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * ∑ i : Fin N, |spinVec t i - spinVec s i| := by rw [← Finset.mul_sum]
    _ ≤ 2 * 4 := by linarith [sum_abs_spinVec_sub_le q hq0 hq1 s t ht]
    _ = 8 := by norm_num

set_option maxHeartbeats 4000000 in
/-- **Sharp joint jump bound for the `μφ` increment vector.** Off the stopping region,
`‖incMuPhiVec q s t‖₂ ≤ muPhiJumpConst q ε η`. -/
theorem norm_incMuPhiVec_le {N : ℕ} {q γ γt ε η : ℝ} {s t : State N}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hs : ¬ bootstrapStop q ε η γ γt N s)
    (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    Real.sqrt (∑ i : Fin N, (incMuPhiVec q s t i) ^ 2) ≤ muPhiJumpConst q ε η := by
  have hnotSparse : ¬ Sparse N ε s := fun h => hs (Or.inr (Or.inl h))
  have hnotNear : ¬ NearBoundary N η s := fun h => hs (Or.inr (Or.inr (Or.inl h)))
  have hgood : GoodGraph N γ γt s := by
    by_contra hng
    exact hs (Or.inr (Or.inr (Or.inr hng)))
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1mη : (0 : ℝ) < 1 - η := by linarith
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hp_ge : ε ≤ edgeDensity N s := by
    have h1 : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hnotSparse
    unfold edgeDensity
    rwa [le_div_iff₀ hCpos]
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
  set u : ℝ := q / (ε * η * (1 - η))
  have hu0 : 0 ≤ u := by positivity
  have hconst0 : 0 ≤ muPhiJumpConst q ε η := by
    unfold muPhiJumpConst
    have : 0 ≤ 4 * q / (ε * η * (1 - η)) := by positivity
    linarith
  rw [Real.sqrt_le_left hconst0]
  set A : Fin N → ℝ := fun i =>
    stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
  set B : Fin N → ℝ := fun i =>
    (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
  set C : Fin N → ℝ := fun i =>
    ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
      (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))
  have hdecomp : ∀ i : Fin N, incMuPhiVec q s t i = A i + B i - C i := by
    intro i
    simp [incMuPhiVec, incMuPhi, scalarMatrix, A, B, C]
  have hsq_split : ∑ i : Fin N, (incMuPhiVec q s t i) ^ 2 ≤
      3 * ∑ i : Fin N, (A i) ^ 2 + 3 * ∑ i : Fin N, (B i) ^ 2 + 3 * ∑ i : Fin N, (C i) ^ 2 := by
    have hpt : ∀ i : Fin N, (incMuPhiVec q s t i) ^ 2 ≤
        3 * (A i) ^ 2 + 3 * (B i) ^ 2 + 3 * (C i) ^ 2 := by
      intro i
      rw [hdecomp i]
      nlinarith [sq_nonneg (A i - B i), sq_nonneg (A i + C i), sq_nonneg (B i + C i)]
    calc ∑ i : Fin N, (incMuPhiVec q s t i) ^ 2
        ≤ ∑ i : Fin N, (3 * (A i) ^ 2 + 3 * (B i) ^ 2 + 3 * (C i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 3 * ∑ i : Fin N, (A i) ^ 2 + 3 * ∑ i : Fin N, (B i) ^ 2 + 3 * ∑ i : Fin N, (C i) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Bound ∑ (A i)^2 ≤ 128
  have hsumA : ∑ i : Fin N, (A i) ^ 2 ≤ 128 := by
    have hmu_t : |stateMeanSpin t| ≤ 1 := abs_stateMeanSpin_le t hNpos
    have hmu_t_sq : (stateMeanSpin t) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (stateMeanSpin t)]
    have hΔμ : |stateMeanSpin t - stateMeanSpin s| ≤ 4 / (N : ℝ) := by
      have hsub : stateMeanSpin t - stateMeanSpin s =
          (N : ℝ)⁻¹ * ∑ i : Fin N, (spinVec t i - spinVec s i) := by
        simp only [stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin, ← mul_sub,
          Finset.sum_sub_distrib]
      rw [hsub, abs_mul, abs_inv, abs_of_pos hNposR]
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, (spinVec t i - spinVec s i)|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |spinVec t i - spinVec s i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * 4 :=
            mul_le_mul_of_nonneg_left (sum_abs_spinVec_sub_le q hq0 hq1 s t ht) (by positivity)
        _ = 4 / (N : ℝ) := by ring
    have hΔμ_sq : (stateMeanSpin t - stateMeanSpin s) ^ 2 ≤ 16 / (N : ℝ) ^ 2 := by
      rw [← sq_abs]
      have h0 : 0 ≤ |stateMeanSpin t - stateMeanSpin s| := abs_nonneg _
      have h1 : |stateMeanSpin t - stateMeanSpin s| ^ 2 ≤ (4 / (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h0 hΔμ 2
      calc |stateMeanSpin t - stateMeanSpin s| ^ 2
          ≤ (4 / (N : ℝ)) ^ 2 := h1
        _ = 16 / (N : ℝ) ^ 2 := by ring
    have hN_Δμ_sq : (N : ℝ) * (stateMeanSpin t - stateMeanSpin s) ^ 2 ≤ 8 := by
      calc (N : ℝ) * (stateMeanSpin t - stateMeanSpin s) ^ 2
          ≤ (N : ℝ) * (16 / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hΔμ_sq (by positivity)
        _ = 16 / (N : ℝ) := by field_simp
        _ ≤ 16 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
        _ = 8 := by norm_num
    have hphi_sub_sq : ∑ i : Fin N, (statePhiVec t i - statePhiVec s i) ^ 2 ≤ 32 := by
      have hpt : ∀ i : Fin N, (statePhiVec t i - statePhiVec s i) ^ 2 ≤
          2 * (spinVec t i - spinVec s i) ^ 2 + 2 * (stateMeanSpin t - stateMeanSpin s) ^ 2 := by
        intro i
        have hphi_t : statePhiVec t i = spinVec t i - stateMeanSpin t := by
          simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
            OffendedVoterModel.Proof.SpinProduct.onesVec]
        have hphi_s : statePhiVec s i = spinVec s i - stateMeanSpin s := by
          simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
            OffendedVoterModel.Proof.SpinProduct.onesVec]
        rw [hphi_t, hphi_s]
        nlinarith [sq_nonneg ((spinVec t i - spinVec s i) + (stateMeanSpin t - stateMeanSpin s))]
      calc ∑ i : Fin N, (statePhiVec t i - statePhiVec s i) ^ 2
          ≤ ∑ i : Fin N, (2 * (spinVec t i - spinVec s i) ^ 2 +
              2 * (stateMeanSpin t - stateMeanSpin s) ^ 2) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = 2 * ∑ i : Fin N, (spinVec t i - spinVec s i) ^ 2 +
              2 * ((N : ℝ) * (stateMeanSpin t - stateMeanSpin s) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 2 * 8 + 2 * 8 := by
            linarith [sum_spinVec_sub_sq_le q hq0 hq1 s t ht, hN_Δμ_sq]
        _ = 32 := by norm_num
    have hphi_s_sq : ∑ i : Fin N, (statePhiVec s i) ^ 2 ≤ 4 * (N : ℝ) := by
      have hpt : ∀ i : Fin N, (statePhiVec s i) ^ 2 ≤ 4 := by
        intro i
        have h1 := abs_statePhiVec_le s hNpos i
        rw [← sq_abs]
        nlinarith [abs_nonneg (statePhiVec s i)]
      calc ∑ i : Fin N, (statePhiVec s i) ^ 2
          ≤ ∑ _i : Fin N, (4 : ℝ) := Finset.sum_le_sum fun i _ => hpt i
        _ = 4 * (N : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hptA : ∀ i : Fin N, (A i) ^ 2 ≤
        2 * (stateMeanSpin t) ^ 2 * (statePhiVec t i - statePhiVec s i) ^ 2 +
          2 * (stateMeanSpin t - stateMeanSpin s) ^ 2 * (statePhiVec s i) ^ 2 := by
      intro i
      set x : ℝ := stateMeanSpin t * (statePhiVec t i - statePhiVec s i)
      set y : ℝ := (stateMeanSpin t - stateMeanSpin s) * statePhiVec s i
      have hAe : A i = x + y := by simp only [A, x, y]; ring
      have hxy : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
        have h0 : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
        linarith
      calc (A i) ^ 2 = (x + y) ^ 2 := by rw [hAe]
        _ ≤ 2 * x ^ 2 + 2 * y ^ 2 := hxy
        _ = 2 * (stateMeanSpin t) ^ 2 * (statePhiVec t i - statePhiVec s i) ^ 2 +
            2 * (stateMeanSpin t - stateMeanSpin s) ^ 2 * (statePhiVec s i) ^ 2 := by
            simp only [x, y]; ring
    calc ∑ i : Fin N, (A i) ^ 2
        ≤ ∑ i : Fin N, (2 * (stateMeanSpin t) ^ 2 * (statePhiVec t i - statePhiVec s i) ^ 2 +
            2 * (stateMeanSpin t - stateMeanSpin s) ^ 2 * (statePhiVec s i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hptA i
      _ = 2 * (stateMeanSpin t) ^ 2 * ∑ i : Fin N, (statePhiVec t i - statePhiVec s i) ^ 2 +
            2 * (stateMeanSpin t - stateMeanSpin s) ^ 2 * ∑ i : Fin N, (statePhiVec s i) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * 1 * 32 + 2 * (stateMeanSpin t - stateMeanSpin s) ^ 2 * (4 * (N : ℝ)) := by
          have h1 : 2 * (stateMeanSpin t) ^ 2 * ∑ i : Fin N, (statePhiVec t i - statePhiVec s i) ^ 2 ≤
              2 * 1 * 32 := by
            have hsum0 : 0 ≤ ∑ i : Fin N, (statePhiVec t i - statePhiVec s i) ^ 2 :=
              Finset.sum_nonneg fun i _ => sq_nonneg _
            nlinarith [hmu_t_sq, hphi_sub_sq, sq_nonneg (stateMeanSpin t)]
          have h2 : 2 * (stateMeanSpin t - stateMeanSpin s) ^ 2 * ∑ i : Fin N, (statePhiVec s i) ^ 2 ≤
              2 * (stateMeanSpin t - stateMeanSpin s) ^ 2 * (4 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hphi_s_sq (by positivity)
          linarith
      _ = 64 + 8 * ((N : ℝ) * (stateMeanSpin t - stateMeanSpin s) ^ 2) := by ring
      _ ≤ 64 + 8 * 8 := by linarith [hN_Δμ_sq]
      _ = 128 := by norm_num
  -- Bound ∑ (B i)^2 ≤ 64 * u^2
  have hsumB : ∑ i : Fin N, (B i) ^ 2 ≤ 64 * u ^ 2 := by
    have hmu_s : |stateMeanSpin s| ≤ 1 := abs_stateMeanSpin_le s hNpos
    have hB_pt : ∀ i : Fin N, |B i| ≤ 8 * u / (N : ℝ) := by
      intro i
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
    have hB_sq : ∀ i : Fin N, (B i) ^ 2 ≤ (8 * u / (N : ℝ)) ^ 2 := by
      intro i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB_pt i) 2
    calc ∑ i : Fin N, (B i) ^ 2
        ≤ ∑ _i : Fin N, (8 * u / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hB_sq i
      _ = (N : ℝ) * (8 * u / (N : ℝ)) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 64 * u ^ 2 / (N : ℝ) := by field_simp; ring
      _ ≤ 64 * u ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
      _ = 64 * u ^ 2 := by ring
  -- Bound ∑ (C i)^2 ≤ 4
  have hsumC : ∑ i : Fin N, (C i) ^ 2 ≤ 4 := by
    have hC_pt : ∀ i : Fin N, |C i| ≤ 2 * q / (N : ℝ) := by
      intro i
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
    have hC_sq : ∀ i : Fin N, (C i) ^ 2 ≤ (2 * q / (N : ℝ)) ^ 2 := by
      intro i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC_pt i) 2
    calc ∑ i : Fin N, (C i) ^ 2
        ≤ ∑ _i : Fin N, (2 * q / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hC_sq i
      _ = (N : ℝ) * (2 * q / (N : ℝ)) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 4 * q ^ 2 / (N : ℝ) := by field_simp; ring
      _ ≤ 4 * 1 / 1 := by
          have hq2 : q ^ 2 ≤ 1 := by nlinarith
          exact div_le_div₀ (by norm_num) (by linarith) zero_lt_one (by linarith)
      _ = 4 := by norm_num
  have hmu_eq : muPhiJumpConst q ε η = 64 * (1 + 4 * u) := by
    simp only [muPhiJumpConst, u]
    ring
  rw [hmu_eq]
  nlinarith [hsq_split, hsumA, hsumB, hsumC, hu0]

/-- **Matrix Freedman tail for the rank-two mean-phi martingale.** -/
theorem mass_muPhiMatrix_tail_le {N : ℕ} {q : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hN : 2 ≤ N)
    {ε η γ γt : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => ((1 - q) / (q * (N : ℝ))) • rankTwo (incMuPhiVec q s t'))
            (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * (((1 - q) / (q * (N : ℝ))) *
              (2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η)) ^ 2 +
            (((1 - q) / (q * (N : ℝ))) *
              (2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η)) * t / 3))) := by
  set c : ℝ := (1 - q) / (q * (N : ℝ))
  have hc0 : 0 ≤ c := by
    have h1mq : 0 ≤ 1 - q := by linarith
    positivity
  have h1mη : 0 < 1 - η := by linarith
  have hNpos : 0 < N := by omega
  have hK0 : 0 ≤ muPhiJumpConst q ε η := by
    unfold muPhiJumpConst
    have : 0 ≤ 4 * q / (ε * η * (1 - η)) := by positivity
    linarith
  set R : ℝ := c * (2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η)
  have hR0 : 0 ≤ R := by positivity
  set W : FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 N := {
    Y := fun s t' => c • rankTwo (incMuPhiVec q s t')
    R := R
    hR := hR0
    hsym := fun s t' => (rankTwo_isSymm (incMuPhiVec q s t')).smul c
    hmean := fun s hs => by
      rw [expectMatrix_const_smul]
      have hzero : OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
          (fun t' => rankTwo (incMuPhiVec q s t')) = 0 := by
        have hne := discordantEdges_nonempty_of_not_bootstrapStop hs
        ext i j
        simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect,
          Matrix.of_apply, Matrix.zero_apply, rankTwo, Matrix.add_apply, rankOne_apply_eq,
          OffendedVoterModel.Proof.SpinProduct.onesVec, one_mul, mul_one, mul_add, Finset.sum_add_distrib]
        have hi : ∑ a : State N, ((stepPMF q hq0 hq1 s) a).toReal * incMuPhiVec q s a i = 0 := by
          have hm := congrFun (congrFun (expectMatrix_incMuPhi q hq0 hq1 s hne hNpos i) 0) 0
          simpa [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect, incMuPhiVec] using hm
        have hj : ∑ a : State N, ((stepPMF q hq0 hq1 s) a).toReal * incMuPhiVec q s a j = 0 := by
          have hm := congrFun (congrFun (expectMatrix_incMuPhi q hq0 hq1 s hne hNpos j) 0) 0
          simpa [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect, incMuPhiVec] using hm
        linarith
      rw [hzero, smul_zero]
    hjump := fun s t' hs ht' => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      have h1 := norm_rankTwo_le_sqrt (incMuPhiVec q s t')
      have h2 := norm_incMuPhiVec_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig hs ht'
      have h3 : ‖rankTwo (incMuPhiVec q s t')‖ ≤
          2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      exact mul_le_mul_of_nonneg_left h3 hc0
  }
  have hV : 0 ≤ (L : ℝ) * R ^ 2 := by positivity
  have hvar : ∀ ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
        (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t' *
          stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t')‖ ≤
        (L : ℝ) * R ^ 2 := by
    intro ω _
    calc ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
            (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t' *
              stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t')‖
        ≤ ∑ n : Fin L, ‖OffendedVoterModel.Foundations.Probability.expectMatrix
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
            (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t' *
              stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y (ω (Fin.castSucc n)) t')‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n : Fin L, R ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact norm_expectMatrix_mul_self_le_of_bound
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N))
            (stoppedIncrement (bootstrapStop q ε η γ γt N) W.Y)
            (fun _ => R ^ 2)
            (fun s t' ht' => by
              by_cases hs : bootstrapStop q ε η γ γt N s
              · simp only [stoppedIncrement, hs, ↓reduceIte, mul_zero, norm_zero]
                positivity
              · rw [stoppedStep_of_not_stop q hq0 hq1 hs] at ht'
                simp only [stoppedIncrement, hs, ↓reduceIte]
                have hj := W.hjump s t' hs ht'
                calc ‖W.Y s t' * W.Y s t'‖
                    ≤ ‖W.Y s t'‖ * ‖W.Y s t'‖ := norm_mul_le _ _
                  _ ≤ R * R := mul_le_mul hj hj (norm_nonneg _) hR0
                  _ = R ^ 2 := by ring)
            (ω (Fin.castSucc n))
      _ = (L : ℝ) * R ^ 2 := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simpa [W, R, c] using mass_freedman_stopped_tail_le_var hF W L s0 hV ht hvar

end OffendedVoterModel.Proof
