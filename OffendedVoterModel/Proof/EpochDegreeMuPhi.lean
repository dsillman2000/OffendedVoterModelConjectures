module

public import OffendedVoterModel.Proof.EpochDegreeDecomp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Bounding the `μ φ` term of the discordant-degree drift

Bounds the gated `μ φ` term of the L8 row-sum decomposition using the exact telescoping
identity `sum_muPhi_drift_eq` and the rank-two `μ φ` martingale norm bound.
-/

private lemma sum_statePhiVec_eq_zero {N : ℕ} (s : State N) :
    (∑ i : Fin N, statePhiVec s i) = 0 := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hphi : ∀ i : Fin N, statePhiVec s i = spinVec s i - stateMeanSpin s := fun i => by
      simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
        OffendedVoterModel.Proof.SpinProduct.onesVec]
    simp_rw [hphi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
    rw [← mul_assoc, mul_inv_cancel₀ hNR, one_mul, sub_self]

private lemma sum_graphLaplacian_mulVec_eq_zero {N : ℕ} (s : State N) (v : Fin N → ℝ) :
    (∑ i : Fin N,
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ v) i) = 0 := by
  simp only [OffendedVoterModel.Proof.SpinProduct.graphLaplacian, Matrix.sub_mulVec, Pi.sub_apply,
    Finset.sum_sub_distrib, Matrix.mulVec_diagonal]
  have h1 : ∀ i : Fin N,
      (adjMatrix s *ᵥ v) i = ∑ j : Fin N, adjMatrix s i j * v j := fun _ => rfl
  simp_rw [h1]
  have hsymm : ∀ i j : Fin N, adjMatrix s i j = adjMatrix s j i := by
    intro i j
    simp [adjMatrix, Sym2.eq_swap]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j * v j) =
      ∑ i : Fin N, (∑ j : Fin N, adjMatrix s i j) * v i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsymm i j]
  rw [hswap, sub_self]

private lemma discDeg_eq_sum_discAdjMatrix {N : ℕ} (s : State N) (i : Fin N) :
    discDeg s i = ∑ j : Fin N, discAdjMatrix s i j := by
  unfold discDeg discAdjMatrix
  have hcard :
      (Finset.univ.filter (fun j : Fin N => s(i, j) ∈ s.discordantEdges)).card =
      (s.discordantEdges.filter (fun e => i ∈ e)).card := by
    refine Finset.card_bij (fun j _ => s(i, j)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj, Sym2.mem_mk_left i j⟩
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hnd := s.loopless s(i, j₁) (Finset.mem_filter.mp hj₁).1
      have hij₁ : i ≠ j₁ := fun heq => hnd (Sym2.mk_isDiag_iff.mpr heq)
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd rfl hij₁
    · intro e he
      simp only [Finset.mem_filter] at he
      rcases Sym2.mem_iff_exists.mp he.2 with ⟨j, rfl⟩
      exact ⟨j, by simp [he.1], rfl⟩
  rw [← hcard]
  simp [Finset.sum_boole]

private lemma sum_discDeg_eq {N : ℕ} (s : State N) :
    (∑ i : Fin N, discDeg s i) = 2 * (s.discordantEdges.card : ℝ) := by
  simp_rw [discDeg_eq_sum_discAdjMatrix]
  exact sum_discAdjMatrix_eq s

/-- The mean-phi increment vector is orthogonal to `1`. -/
theorem incMuPhiVec_dot_ones {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) :
    (∑ i : Fin N, incMuPhiVec q s t i) = 0 := by
  let _ := hq0; let _ := hq1
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hexpand : ∀ i : Fin N, incMuPhiVec q s t i =
        (stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i) +
        (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i -
        ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
          (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)) := by
      intro i
      simp only [incMuPhiVec, incMuPhi, scalarMatrix]
    simp_rw [hexpand]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [sum_statePhiVec_eq_zero t, sum_statePhiVec_eq_zero s,
      sum_graphLaplacian_mulVec_eq_zero s (statePhiVec s)]
    have hdisc :
        (∑ i : Fin N, (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))) = 0 := by
      rw [Finset.sum_sub_distrib, sum_discDeg_eq s, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hNR, sub_self]
    rw [hdisc]
    ring

private lemma rankOne_apply_local {N : ℕ} (u v : Fin N → ℝ) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.rankOne u v i j = u i * v j := by
  have h := congrFun (congrFun
    (OffendedVoterModel.Proof.SpinProduct.hadamard_rankOne (Matrix.of fun _ _ : Fin N => (1 : ℝ)) u v) i) j
  simpa [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h

private lemma rankTwo_mulVec_onesVec {N : ℕ} {w : Fin N → ℝ}
    (hw : ∑ i : Fin N, w i = 0) :
    rankTwo w *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N = (N : ℝ) • w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, rankTwo, Matrix.add_apply, rankOne_apply_local,
    OffendedVoterModel.Proof.SpinProduct.onesVec, one_mul, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, hw, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Coordinate vs rank-two bound.** If `w ⬝ 1 = 0`, then every coordinate of `w` is at
most `‖rankTwo w‖ / √N` in absolute value. -/
theorem abs_coord_le_rankTwo_div_sqrt {N : ℕ} {w : Fin N → ℝ} (hN : 0 < N)
    (hw : ∑ i : Fin N, w i = 0) (i : Fin N) :
    |w i| ≤ ‖rankTwo w‖ / Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hones_norm : ‖WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ =
      Real.sqrt (N : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [OffendedVoterModel.Proof.SpinProduct.onesVec]
  have hmul :
      ‖WithLp.toLp 2 (rankTwo w *ᵥ OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ ≤
        ‖rankTwo w‖ * ‖WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ :=
    Matrix.l2_opNorm_mulVec (rankTwo w)
      (WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.onesVec N))
  rw [rankTwo_mulVec_onesVec hw, hones_norm] at hmul
  have hcoord : (N : ℝ) * |w i| ≤ ‖WithLp.toLp 2 ((N : ℝ) • w)‖ := by
    have h1 : |((N : ℝ) • w) i| ≤ ‖WithLp.toLp 2 ((N : ℝ) • w)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ((N : ℝ) • w)) i
    simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hNpos] using h1
  have hle : (N : ℝ) * |w i| ≤ ‖rankTwo w‖ * Real.sqrt (N : ℝ) := hcoord.trans hmul
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  have hmul' : (|w i| * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) ≤ ‖rankTwo w‖ * Real.sqrt (N : ℝ) := by
    rw [mul_assoc, hsq, mul_comm]
    exact hle
  exact le_of_mul_le_mul_right hmul' hsqrt_pos

private lemma stoppedIncrement_const_smul_local {N d : ℕ} {stop : State N → Prop}
    [DecidablePred stop] (c : ℝ) (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ)
    (s t : State N) :
    stoppedIncrement stop (fun s' t' => c • Y s' t') s t =
      c • stoppedIncrement stop Y s t := by
  by_cases h : stop s <;> simp [stoppedIncrement, h]

private lemma rankTwo_zero_local {N : ℕ} : rankTwo (0 : Fin N → ℝ) = 0 := by
  ext i j
  simp [rankTwo, rankOne_apply_local]

private lemma rankTwo_add_local {N : ℕ} (u v : Fin N → ℝ) :
    rankTwo (u + v) = rankTwo u + rankTwo v := by
  ext i j
  simp [rankTwo, rankOne_apply_local, OffendedVoterModel.Proof.SpinProduct.onesVec]
  ring

private lemma rankTwo_sum_local {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin N → ℝ) :
    rankTwo (∑ k ∈ s, f k) = ∑ k ∈ s, rankTwo (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rankTwo_zero_local]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, rankTwo_add_local, ih]

private lemma eps_le_edgeDensity_of_not_sparse {N : ℕ} {ε : ℝ} {s : State N}
    (hN : 2 ≤ N) (hns : ¬ Sparse N ε s) :
    ε ≤ edgeDensity N s := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hns
  unfold edgeDensity
  exact (le_div_iff₀ hCpos).mpr hge

/-- **The gated `μφ` term of the discordant-degree drift.** On a supported stopped path,
if the scaled rank-two `μφ` martingale is bounded by `tμ`, then the `μφ` contribution to
the L8 row-sum decomposition is bounded. -/
theorem abs_sum_gated_muPhi_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (ω : Fin (L + 1) → State N) (i : Fin N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {tμ : ℝ}
    (hMμ : ‖∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => ((1 - q) / (q * (N : ℝ))) • rankTwo (incMuPhiVec q s t'))
          (ω n.castSucc) (ω n.succ)‖ ≤ tμ) :
    |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
          (stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)|
      ≤ 4 * (1 - q) / q + tμ * Real.sqrt (N : ℝ)
        + 4 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have htμ0 : 0 ≤ tμ := le_trans (norm_nonneg _) hMμ
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  by_cases hq1' : q = 1
  · subst hq1'
    simp only [sub_self, mul_zero, zero_mul, zero_div, ite_self, Finset.sum_const_zero, abs_zero,
      zero_add, add_zero]
    exact mul_nonneg htμ0 hsqrt_pos.le
  have h1q : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 hq1')
  set cμ : ℝ := (1 - q) / (q * (N : ℝ)) with hcμ_def
  have hcμ_pos : 0 < cμ := by positivity
  -- Step 1: exact telescoping identity.
  rw [sum_muPhi_drift_eq q hq0 hq1 hq.ne' s0 ω hNpos_nat i hsupp]
  rw [abs_mul, abs_of_pos hcμ_pos]
  -- Define the four pieces inside the bracket.
  set E_i : ℝ :=
    stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
      stateMeanSpin (ω 0) * statePhiVec (ω 0) i
  set Mvec : Fin N → ℝ := fun j =>
    ∑ n : Fin L,
      ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) j -
          stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) j) -
        OffendedVoterModel.Foundations.Probability.expect
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
          (fun t => stateMeanSpin t * statePhiVec t j -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) j))
  set R_i : ℝ :=
    ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
        (stateMeanSpin (ω n.castSucc) *
          (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
             (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)
  set Q_i : ℝ :=
    ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
        (discDeg (ω n.castSucc) i -
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))
  -- Triangle inequality on `-E_i + Mvec i - (q/2) * R_i + Q_i`.
  have htri : |-E_i + Mvec i - (q / 2) * R_i + Q_i| ≤
      |E_i| + |Mvec i| + (q / 2) * |R_i| + |Q_i| := by
    have h1 := abs_add_le (-E_i + Mvec i - (q / 2) * R_i) Q_i
    have h2 := abs_sub (-E_i + Mvec i) ((q / 2) * R_i)
    have h3 := abs_add_le (-E_i) (Mvec i)
    rw [abs_neg] at h3
    rw [abs_mul, abs_of_pos (by positivity : 0 < q / 2)] at h2
    linarith
  -- Step 2: endpoint bound `|E_i| ≤ 4`.
  have hE : |E_i| ≤ 4 := abs_muPhi_sub_le hNpos_nat (ω 0) (ω (Fin.last L)) i
  -- Step 3: martingale bound `cμ * |Mvec i| ≤ tμ / √N`.
  have hMvec_eq : Mvec = ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else incMuPhiVec q (ω n.castSucc) (ω n.succ) :=
    sum_incMuPhiVec_eq_stopped q hq0 hq1 s0 ω hsupp
  have hMvec_dot : ∑ j : Fin N, Mvec j = 0 := by
    rw [hMvec_eq]
    simp_rw [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      exact incMuPhiVec_dot_ones q hq0 hq1 (ω n.castSucc) (ω n.succ)
  have hrankTwo_Mvec :
      cμ • rankTwo Mvec =
        ∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => cμ • rankTwo (incMuPhiVec q s t'))
            (ω n.castSucc) (ω n.succ) := by
    rw [hMvec_eq, rankTwo_sum_local, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [stoppedIncrement_const_smul_local]
    by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
    · simp [hs, stoppedIncrement, rankTwo_zero_local]
    · simp [hs, stoppedIncrement]
  have hnorm_Mvec : cμ * ‖rankTwo Mvec‖ ≤ tμ := by
    have h := hMμ
    rw [← hrankTwo_Mvec, norm_smul, Real.norm_eq_abs, abs_of_pos hcμ_pos] at h
    exact h
  have hMi : cμ * |Mvec i| ≤ tμ / Real.sqrt (N : ℝ) := by
    have hcoord := abs_coord_le_rankTwo_div_sqrt hNpos_nat hMvec_dot i
    calc cμ * |Mvec i|
        ≤ cμ * (‖rankTwo Mvec‖ / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hcoord hcμ_pos.le
      _ = (cμ * ‖rankTwo Mvec‖) / Real.sqrt (N : ℝ) := by ring
      _ ≤ tμ / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_right hnorm_Mvec hsqrt_pos.le
  -- Step 4: `R_i` bound.
  have hRi : |R_i| ≤ (L : ℝ) * (8 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η))) := by
    have hterm : ∀ n : Fin L,
        |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
         else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
           (stateMeanSpin (ω n.castSucc) *
             (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)| ≤
          8 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η)) := by
      intro n
      by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
      · simp only [hs, ↓reduceIte, abs_zero]
        positivity
      · simp only [hs, ↓reduceIte]
        have hnotSparse : ¬ Sparse N ε (ω n.castSucc) := fun h => hs (Or.inr (Or.inl h))
        have hnotNear : ¬ NearBoundary N η (ω n.castSucc) := fun h => hs (Or.inr (Or.inr (Or.inl h)))
        have hgood : GoodGraph N γ γt (ω n.castSucc) :=
          not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
        have hp_ge : ε ≤ edgeDensity N (ω n.castSucc) :=
          eps_le_edgeDensity_of_not_sparse hN hnotSparse
        have hp_pos : 0 < edgeDensity N (ω n.castSucc) := lt_of_lt_of_le hε0 hp_ge
        have hd_ge : (ω n.castSucc).discordantEdges.card ≥
            edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
          discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ hN hNbig
        have hd_pos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hd_ge
        have hμ : |stateMeanSpin (ω n.castSucc)| ≤ 1 :=
          abs_stateMeanSpin_le (ω n.castSucc) hNpos_nat
        have hφ_norm : ‖WithLp.toLp 2 (statePhiVec (ω n.castSucc))‖ ≤ 2 * (N : ℝ) := by
          have h1 : ‖WithLp.toLp 2 (statePhiVec (ω n.castSucc))‖ ≤ 2 * Real.sqrt (N : ℝ) := by
            rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
            have hsq : ∀ j : Fin N, ‖statePhiVec (ω n.castSucc) j‖ ^ 2 ≤ 4 := by
              intro j
              rw [Real.norm_eq_abs]
              have hj := abs_statePhiVec_le (ω n.castSucc) hNpos_nat j
              nlinarith [abs_nonneg (statePhiVec (ω n.castSucc) j)]
            calc ∑ j : Fin N, ‖statePhiVec (ω n.castSucc) j‖ ^ 2
                ≤ ∑ _j : Fin N, (4 : ℝ) := Finset.sum_le_sum fun j _ => hsq j
              _ = 4 * (N : ℝ) := by simp [Finset.sum_const, Finset.card_univ]; ring
              _ = (2 * Real.sqrt (N : ℝ)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
          have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
            rw [Real.sqrt_le_left hNpos.le]
            nlinarith
          linarith
        have hdeltaL :
            ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
              (edgeDensity N (ω n.castSucc))‖ ≤
              (γ + γt + 1 / (N : ℝ)) * edgeDensity N (ω n.castSucc) * (N : ℝ) :=
          norm_deltaL_le hNpos_nat hgood hp_pos.le
        have hvec_i :
            |(OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i| ≤
              (γ + γt + 1 / (N : ℝ)) * edgeDensity N (ω n.castSucc) * (N : ℝ) * (2 * (N : ℝ)) := by
          have h1 :
              |(OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                  (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i| ≤
                ‖WithLp.toLp 2
                  (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le
                (WithLp.toLp 2
                  (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))) i
          have h2 :
              ‖WithLp.toLp 2
                  (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))‖ ≤
                ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc))‖ *
                  ‖WithLp.toLp 2 (statePhiVec (ω n.castSucc))‖ :=
            Matrix.l2_opNorm_mulVec
              (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                (edgeDensity N (ω n.castSucc)))
              (WithLp.toLp 2 (statePhiVec (ω n.castSucc)))
          exact h1.trans (h2.trans (mul_le_mul hdeltaL hφ_norm (norm_nonneg _)
            (le_trans (norm_nonneg _) hdeltaL)))
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hd_pos)]
        have hinv : 1 / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
            4 / (edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η)) := by
          rw [div_le_div_iff₀ hd_pos (by positivity)]
          linarith
        calc (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (|stateMeanSpin (ω n.castSucc)| *
                |(OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                  (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i|)
            ≤ (4 / (edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η))) *
                (1 * ((γ + γt + 1 / (N : ℝ)) * edgeDensity N (ω n.castSucc) *
                  (N : ℝ) * (2 * (N : ℝ)))) := by
              refine mul_le_mul hinv ?_ (by positivity) (by positivity)
              exact mul_le_mul hμ hvec_i (abs_nonneg _) zero_le_one
          _ = 8 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η)) := by
              field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
              ring
    calc |R_i|
        ≤ ∑ n : Fin L,
            |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
             else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
               (stateMeanSpin (ω n.castSucc) *
                 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin L, (8 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η))) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = (L : ℝ) * (8 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η))) := by
          simp [Finset.sum_const, Finset.card_univ]
  -- Step 5: `Q_i` bound.
  have hQi : |Q_i| ≤ (L : ℝ) *
      (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2) := by
    have hterm : ∀ n : Fin L,
        |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
         else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
           (discDeg (ω n.castSucc) i -
             (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))| ≤
          8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2 := by
      intro n
      by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
      · simp only [hs, ↓reduceIte, abs_zero]
        positivity
      · simp only [hs, ↓reduceIte]
        have hnotSparse : ¬ Sparse N ε (ω n.castSucc) := fun h => hs (Or.inr (Or.inl h))
        have hnotNear : ¬ NearBoundary N η (ω n.castSucc) := fun h => hs (Or.inr (Or.inr (Or.inl h)))
        have hgood : GoodGraph N γ γt (ω n.castSucc) :=
          not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
        have hp_ge : ε ≤ edgeDensity N (ω n.castSucc) :=
          eps_le_edgeDensity_of_not_sparse hN hnotSparse
        have hp_pos : 0 < edgeDensity N (ω n.castSucc) := lt_of_lt_of_le hε0 hp_ge
        have hγt0 : 0 ≤ γt := by
          have hb := le_trans (abs_nonneg _) (hgood.degree_bound ⟨0, hNpos_nat⟩)
          have hmul_pos : 0 < edgeDensity N (ω n.castSucc) * (N : ℝ) := by positivity
          nlinarith
        have hd_ge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
            edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
          discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ hN hNbig
        have hd_ge_eps : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
            ((ω n.castSucc).discordantEdges.card : ℝ) := by
          have : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
              edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by
            gcongr
          linarith
        have hd_pos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hd_ge_eps
        have hdrift := abs_muPhi_drift_le hNpos_nat hgood hp_pos.le hγt0 hq0 i
        have h1 : 2 * q * (1 + γt) / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
            8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) := by
          have hinv : 1 / ((ω n.castSucc).discordantEdges.card : ℝ) ≤
              4 / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
            rw [div_le_div_iff₀ hd_pos (by positivity)]
            linarith
          calc 2 * q * (1 + γt) / ((ω n.castSucc).discordantEdges.card : ℝ)
              = 2 * q * (1 + γt) * (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) := by ring
            _ ≤ 2 * q * (1 + γt) * (4 / (ε * (N : ℝ) ^ 2 * η * (1 - η))) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) := by ring
        linarith
    calc |Q_i|
        ≤ ∑ n : Fin L,
            |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
             else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
               (discDeg (ω n.castSucc) i -
                 (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin L,
            (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = (L : ℝ) *
            (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ]
          ring
  -- Step 6: combine all four bounds.
  have hE_scaled : cμ * |E_i| ≤ 4 * (1 - q) / q := by
    calc cμ * |E_i|
        ≤ cμ * 4 := mul_le_mul_of_nonneg_left hE hcμ_pos.le
      _ = (4 * (1 - q) / q) / (N : ℝ) := by rw [hcμ_def]; field_simp [hq.ne', hNpos.ne']
      _ ≤ 4 * (1 - q) / q := div_le_self (by positivity) hNge1
  have hM_scaled : cμ * |Mvec i| ≤ tμ * Real.sqrt (N : ℝ) := by
    calc cμ * |Mvec i|
        ≤ tμ / Real.sqrt (N : ℝ) := hMi
      _ ≤ tμ * Real.sqrt (N : ℝ) := by
          rw [div_le_iff₀ hsqrt_pos, mul_assoc, Real.mul_self_sqrt hNpos.le]
          nlinarith
  have hR_scaled : cμ * ((q / 2) * |R_i|) ≤
      4 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) := by
    calc cμ * ((q / 2) * |R_i|)
        ≤ cμ * ((q / 2) * ((L : ℝ) * (8 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η))))) := by
          gcongr
      _ = 4 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) := by
          rw [hcμ_def]
          field_simp [hq.ne', hNpos.ne', hη0.ne', h1η.ne']
          ring
  have hQ_scaled : cμ * |Q_i| ≤
      8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2) +
        4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
    calc cμ * |Q_i|
        ≤ cμ * ((L : ℝ) *
            (8 * q * (1 + γt) / (ε * η * (1 - η) * (N : ℝ) ^ 2) + 4 * q / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hQi hcμ_pos.le
      _ = (8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)) / (N : ℝ) +
            (4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2) / (N : ℝ) := by
          rw [hcμ_def]
          field_simp [hq.ne', hNpos.ne', hε0.ne', hη0.ne', h1η.ne']
      _ ≤ 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2) +
            4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 :=
          add_le_add (div_le_self (by positivity) hNge1) (div_le_self (by positivity) hNge1)
  calc cμ * |-E_i + Mvec i - (q / 2) * R_i + Q_i|
      ≤ cμ * (|E_i| + |Mvec i| + (q / 2) * |R_i| + |Q_i|) :=
        mul_le_mul_of_nonneg_left htri hcμ_pos.le
    _ = cμ * |E_i| + cμ * |Mvec i| + cμ * ((q / 2) * |R_i|) + cμ * |Q_i| := by ring
    _ ≤ 4 * (1 - q) / q + tμ * Real.sqrt (N : ℝ)
        + 4 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + (8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
          + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2) := by
        linarith
    _ = 4 * (1 - q) / q + tμ * Real.sqrt (N : ℝ)
        + 4 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by ring

end OffendedVoterModel.Proof
