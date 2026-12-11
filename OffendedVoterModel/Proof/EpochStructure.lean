module

public import OffendedVoterModel.Proof.EpochSharp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

private theorem sum_indicator_sym2_eq_two_mul_card {N : ℕ} (E : Finset (Sym2 (Fin N)))
    (hloopless : ∀ e ∈ E, ¬ e.IsDiag) :
    (∑ i : Fin N, ∑ j : Fin N, (if s(i, j) ∈ E then (1 : ℝ) else 0)) = 2 * (E.card : ℝ) := by
  have h1 : ∀ i j : Fin N,
      (if s(i, j) ∈ E then (1 : ℝ) else 0) =
        ∑ e ∈ E, (if s(i, j) = e then (1 : ℝ) else 0) := by
    intro i j
    rw [Finset.sum_ite_eq]
  simp_rw [h1]
  trans ∑ e ∈ E, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)
  · calc ∑ i : Fin N, ∑ j : Fin N, ∑ e ∈ E, (if s(i, j) = e then (1 : ℝ) else 0)
        = ∑ i : Fin N, ∑ e ∈ E, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e ∈ E, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
            Finset.sum_comm
  · have h2 : ∀ e ∈ E,
        (∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)) = 2 := by
      intro e he
      have hnd := hloopless e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          intro h
          exact hnd (Sym2.mk_isDiag_iff.mpr h)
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

/-- Double counting: s^T A s = 2|E| - 4|D|. -/
theorem sum_adjMatrix_spinProd {N : ℕ} (s : State N) :
    (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j * (spinVec s i * spinVec s j)) =
      2 * (s.edges.card : ℝ) - 4 * (s.discordantEdges.card : ℝ) := by
  have hentry : ∀ i j : Fin N,
      adjMatrix s i j * (spinVec s i * spinVec s j) =
        adjMatrix s i j - 2 * discAdjMatrix s i j := by
    intro i j
    unfold adjMatrix discAdjMatrix spinVec
    by_cases he : s(i, j) ∈ s.edges
    · have hdisc : s(i, j) ∈ s.discordantEdges ↔ s.isDiscordant s(i, j) := by
        simp [State.discordantEdges, he]
      simp only [he, ite_true, hdisc, State.isDiscordant_mk]
      by_cases hi : i ∈ s.ones <;> by_cases hj : j ∈ s.ones <;> simp [hi, hj] <;> norm_num
    · have hnd : s(i, j) ∉ s.discordantEdges := by
        simp [State.discordantEdges, he]
      simp [he, hnd]
  simp_rw [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hA : (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) = 2 * (s.edges.card : ℝ) := by
    unfold adjMatrix
    exact sum_indicator_sym2_eq_two_mul_card s.edges s.loopless
  have hD : (∑ i : Fin N, ∑ j : Fin N, discAdjMatrix s i j) = 2 * (s.discordantEdges.card : ℝ) := by
    unfold discAdjMatrix
    exact sum_indicator_sym2_eq_two_mul_card s.discordantEdges
      (fun e he => s.loopless e (Finset.mem_filter.mp he).1)
  rw [hA, hD]
  ring

private theorem edges_card_eq_edgeDensity_mul_choose {N : ℕ} (s : State N) :
    (s.edges.card : ℝ) = edgeDensity N s * (Nat.choose N 2 : ℝ) := by
  by_cases hN : 2 ≤ N
  · have hC : (Nat.choose N 2 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hN).ne'
    unfold edgeDensity
    exact (div_mul_cancel₀ _ hC).symm
  · have hE : s.edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hnd := s.loopless e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
        exact hab (Fin.ext (by omega))
    have hC : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hE, hC, edgeDensity]

private theorem sum_spinVec_eq_mul_stateMeanSpin {N : ℕ} (s : State N) :
    (∑ i : Fin N, spinVec s i) = (N : ℝ) * stateMeanSpin s := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
    rw [← mul_assoc, mul_inv_cancel₀ hNR, one_mul]

private theorem abs_quadForm_spinVec_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (s : State N) :
    |∑ i : Fin N, ∑ j : Fin N, M i j * (spinVec s i * spinVec s j)| ≤ ‖M‖ * (N : ℝ) := by
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (spinVec s)
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (M *ᵥ x.ofLp)
  have hinner :
      ∑ i : Fin N, ∑ j : Fin N, M i j * (spinVec s i * spinVec s j) =
        @inner ℝ _ _ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, y, x, Matrix.mulVec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hinner]
  have hcs : |@inner ℝ _ _ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have hop : ‖y‖ ≤ ‖M‖ * ‖x‖ := Matrix.l2_opNorm_mulVec M x
  have hnorm_sq : ‖x‖ ^ 2 = (N : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : Fin N, ‖x.ofLp i‖ ^ 2 = 1 := by
      intro i
      change |spinVec s i| ^ 2 = 1
      unfold spinVec
      split_ifs <;> norm_num
    simp_rw [h1]
    simp
  calc |@inner ℝ _ _ x y|
      ≤ ‖x‖ * ‖y‖ := hcs
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring
    _ = ‖M‖ * (N : ℝ) := by rw [hnorm_sq]

/-- The discordant-edge count lower bound in terms of the density, the mean spin and the
good-graph constant. -/
theorem discCard_lower_of_goodGraph {N : ℕ} {γ γt : ℝ} {s : State N}
    (hg : GoodGraph N γ γt s) (_hγ : 0 ≤ γ) :
    2 * (s.discordantEdges.card : ℝ) ≥
      edgeDensity N s * (Nat.choose N 2 : ℝ) -
        edgeDensity N s * (N : ℝ) ^ 2 * (stateMeanSpin s) ^ 2 / 2 -
        γ * edgeDensity N s * (N : ℝ) ^ 2 / 2 := by
  set p := edgeDensity N s
  set J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  set M : Matrix (Fin N) (Fin N) ℝ := adjMatrix s - p • J
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j * (spinVec s i * spinVec s j)) =
        p * (∑ i : Fin N, spinVec s i) ^ 2 +
          ∑ i : Fin N, ∑ j : Fin N, M i j * (spinVec s i * spinVec s j) := by
    have hpt : ∀ i j : Fin N,
        adjMatrix s i j * (spinVec s i * spinVec s j) =
          p * (spinVec s i * spinVec s j) + M i j * (spinVec s i * spinVec s j) := by
      intro i j
      simp only [M, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hquad :
      |∑ i : Fin N, ∑ j : Fin N, M i j * (spinVec s i * spinVec s j)| ≤
        γ * p * (N : ℝ) ^ 2 := by
    have h1 := abs_quadForm_spinVec_le M s
    have h2 : ‖M‖ ≤ γ * p * (N : ℝ) := hg.2
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc |∑ i : Fin N, ∑ j : Fin N, M i j * (spinVec s i * spinVec s j)|
        ≤ ‖M‖ * (N : ℝ) := h1
      _ ≤ (γ * p * (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_right h2 hN0
      _ = γ * p * (N : ℝ) ^ 2 := by ring
  have hquad_le :
      (∑ i : Fin N, ∑ j : Fin N, M i j * (spinVec s i * spinVec s j)) ≤
        γ * p * (N : ℝ) ^ 2 := (le_abs_self _).trans hquad
  have hdc := sum_adjMatrix_spinProd s
  have hE := edges_card_eq_edgeDensity_mul_choose s
  have hmean := sum_spinVec_eq_mul_stateMeanSpin s
  rw [hmean] at hsplit
  have hmain :
      2 * (s.edges.card : ℝ) - 4 * (s.discordantEdges.card : ℝ) ≤
        p * ((N : ℝ) * stateMeanSpin s) ^ 2 + γ * p * (N : ℝ) ^ 2 := by
    linarith
  have hE' : (s.edges.card : ℝ) = p * (Nat.choose N 2 : ℝ) := hE
  linarith

/-- The spin sum is `2|Z| - N`. -/
theorem sum_spinVec_eq (s : State N) :
    (∑ i : Fin N, spinVec s i) = 2 * (s.zCount : ℝ) - (N : ℝ) := by
  have hterm : ∀ i : Fin N, spinVec s i = 2 * (if i ∈ s.ones then (1 : ℝ) else 0) - 1 := by
    intro i
    unfold spinVec
    by_cases hi : i ∈ s.ones
    · simp [hi]
      norm_num
    · simp [hi]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h2 : (∑ i : Fin N, (if i ∈ s.ones then (1 : ℝ) else 0)) = (s.ones.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [h2]
  simp [State.zCount]

/-- The mean spin is `2 zCount / N - 1`. -/
theorem stateMeanSpin_eq_zCount (s : State N) (hN : 0 < N) :
    stateMeanSpin s = 2 * (s.zCount : ℝ) / (N : ℝ) - 1 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
  rw [sum_spinVec_eq s]
  field_simp

/-- Outside the near-boundary region the mean spin is at most `1 - 2η` in absolute value. -/
theorem abs_stateMeanSpin_le_of_not_nearBoundary {N : ℕ} {η : ℝ} {s : State N}
    (hη : ¬ NearBoundary N η s) (_hη0 : 0 ≤ η) (hN : 0 < N) :
    |stateMeanSpin s| ≤ 1 - 2 * η := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hzle : s.ones.card ≤ N := by
    simpa using Finset.card_le_univ s.ones
  have hzmin : η * (N : ℝ) < (s.zMin : ℝ) := not_le.mp hη
  have hzcast : (s.zMin : ℝ) = min (s.ones.card : ℝ) ((N : ℝ) - (s.ones.card : ℝ)) := by
    unfold State.zMin
    rw [Nat.cast_min, Nat.cast_sub hzle]
  have hz1 : η * (N : ℝ) < (s.ones.card : ℝ) := by
    rw [hzcast] at hzmin
    exact lt_of_lt_of_le hzmin (min_le_left _ _)
  have hz2 : η * (N : ℝ) < (N : ℝ) - (s.ones.card : ℝ) := by
    rw [hzcast] at hzmin
    exact lt_of_lt_of_le hzmin (min_le_right _ _)
  have he1 : 2 * (s.zCount : ℝ) / (N : ℝ) = 2 * ((s.ones.card : ℝ) / (N : ℝ)) := by
    simp [State.zCount]
    ring
  have h1 : η < (s.ones.card : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hNpos]; linarith
  have h2 : (s.ones.card : ℝ) / (N : ℝ) < 1 - η := by
    rw [div_lt_iff₀ hNpos]; linarith
  rw [stateMeanSpin_eq_zCount s hN, he1, abs_le]
  constructor <;> linarith

/-- **Structural lower bound.** Outside the near-boundary region and with a small
good-graph constant, the discordant edge count is `Ω(pN²)`. -/
theorem discCard_ge_of_goodGraph_not_nearBoundary {N : ℕ} {γ γt η : ℝ} {s : State N}
    (hg : GoodGraph N γ γt s) (hη : ¬ NearBoundary N η s) (hη0 : 0 ≤ η)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hN : 2 ≤ N) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) :
    (s.discordantEdges.card : ℝ) ≥
      edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcard0 : (0 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by positivity
  rcases eq_or_lt_of_le hη0 with hηeq | hηlt
  · subst hηeq
    have hrhs : edgeDensity N s * (N : ℝ) ^ 2 * 0 * (1 - 0) / 4 = 0 := by ring
    rw [hrhs]
    exact hcard0
  · have hN1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hz : (s.zMin : ℝ) > η * (N : ℝ) := not_le.mp hη
    have hzle : (s.zMin : ℝ) ≤ (N : ℝ) / 2 := by
      have h1 : s.ones.card ≤ N := by simpa using Finset.card_le_univ s.ones
      have hcast : (s.zMin : ℝ) =
          min (s.ones.card : ℝ) ((N : ℝ) - (s.ones.card : ℝ)) := by
        unfold State.zMin
        rw [Nat.cast_min, Nat.cast_sub h1]
      rw [hcast]
      rcases le_total (s.ones.card : ℝ) ((N : ℝ) - (s.ones.card : ℝ)) with hc | hc
      · rw [min_eq_left hc]
        nlinarith
      · rw [min_eq_right hc]
        nlinarith
    have heta : η < 1 / 2 := by nlinarith
    have hη1 : (0 : ℝ) < η * (1 - η) := by
      have h2 : (0 : ℝ) < 1 - η := by linarith
      positivity
    have hμ := abs_stateMeanSpin_le_of_not_nearBoundary hη hη0 (by omega : 0 < N)
    have hμ2 : (stateMeanSpin s) ^ 2 ≤ (1 - 2 * η) ^ 2 := by
      nlinarith [abs_nonneg (stateMeanSpin s), sq_abs (stateMeanSpin s), hμ]
    have hlow := discCard_lower_of_goodGraph (γ := γ) (γt := γt) hg hγ0
    have hCeq : edgeDensity N s * (Nat.choose N 2 : ℝ) =
        edgeDensity N s * (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      rw [Nat.cast_choose_two]
      ring
    have hNinv : 1 / (N : ℝ) ≤ η * (1 - η) := by
      rw [div_le_iff₀ hNpos]
      have h2 := (div_le_iff₀ hη1).mp hNbig
      nlinarith
    have hp0 : 0 ≤ edgeDensity N s := by
      unfold edgeDensity
      refine div_nonneg (Nat.cast_nonneg _) ?_
      have hpos : 0 < Nat.choose N 2 := Nat.choose_pos (by omega : 2 ≤ N)
      exact_mod_cast hpos.le
    have hNeta : 1 ≤ (N : ℝ) * (η * (1 - η)) := by
      have h2 := (div_le_iff₀ hη1).mp hNbig
      nlinarith
    have hmidN : ((N : ℝ) - 1) - (N : ℝ) * (stateMeanSpin s) ^ 2 ≥
        2 * ((N : ℝ) * (η * (1 - η))) := by
      nlinarith [hNeta, hμ2]
    have hkey : edgeDensity N s * (Nat.choose N 2 : ℝ) -
        edgeDensity N s * (N : ℝ) ^ 2 * (stateMeanSpin s) ^ 2 / 2 ≥
        edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) := by
      rw [hCeq]
      have hfac : (0 : ℝ) ≤ edgeDensity N s * (N : ℝ) / 2 :=
        div_nonneg (mul_nonneg hp0 hNpos.le) (by norm_num)
      have hprod := mul_le_mul_of_nonneg_left hmidN hfac
      nlinarith [hprod]
    have hγterm : γ * edgeDensity N s * (N : ℝ) ^ 2 / 2 ≤
        edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 2 := by
      have hfac : (0 : ℝ) ≤ edgeDensity N s * (N : ℝ) ^ 2 / 2 :=
        div_nonneg (mul_nonneg hp0 (sq_nonneg _)) (by norm_num)
      have hprod := mul_le_mul_of_nonneg_left hγ hfac
      nlinarith [hprod]
    nlinarith [hlow, hkey, hγterm]

end OffendedVoterModel.Proof
