module

public import OffendedVoterModel.Proof.EpochDriftBoundary
public import OffendedVoterModel.Proof.EpochFreedmanPhi
public import OffendedVoterModel.Proof.EpochMuPhiTelescoping

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Deterministic epoch drift assembly (L7)

Substitutes the `φφᵀ` and `μ φ` telescoping drift equations into `sum_epochDrift_eq_decomp`
and bounds every summand deterministically on a supported stopped path.
-/

/-- The mean-phi martingale increment as a plain vector (the `1×1` matrix entry). -/
@[expose] noncomputable def incMuPhiVec {N : ℕ} (q : ℝ) (s t : State N) : Fin N → ℝ :=
  fun i => incMuPhi q i s t 0 0

/-- The symmetric rank-two matrix `1 vᵀ + v 1ᵀ`. -/
@[expose] noncomputable def rankTwo {N : ℕ} (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  OffendedVoterModel.Proof.SpinProduct.rankOne (OffendedVoterModel.Proof.SpinProduct.onesVec N) v +
    OffendedVoterModel.Proof.SpinProduct.rankOne v (OffendedVoterModel.Proof.SpinProduct.onesVec N)

private theorem rankOne_apply {N : ℕ} (u v : Fin N → ℝ) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.rankOne u v i j = u i * v j := by
  have h := congrFun (congrFun
    (OffendedVoterModel.Proof.SpinProduct.hadamard_rankOne (Matrix.of fun _ _ : Fin N => (1 : ℝ)) u v) i) j
  simpa [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h

private theorem norm_rankOne_le_of_bound {N : ℕ} (u v : Fin N → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ i, |u i| ≤ a) (hv : ∀ j, |v j| ≤ b) :
    ‖OffendedVoterModel.Proof.SpinProduct.rankOne u v‖ ≤ a * b * (N : ℝ) := by
  refine (l2_opNorm_le_frobenius _).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have hentry : ∀ i j : Fin N,
      (OffendedVoterModel.Proof.SpinProduct.rankOne u v i j) ^ 2 ≤ (a * b) ^ 2 := by
    intro i j
    rw [rankOne_apply, ← sq_abs (u i * v j), abs_mul]
    have hmul : |u i| * |v j| ≤ a * b :=
      mul_le_mul (hu i) (hv j) (abs_nonneg _) ha
    nlinarith [mul_nonneg (abs_nonneg (u i)) (abs_nonneg (v j)), mul_nonneg ha hb]
  calc ∑ i : Fin N, ∑ j : Fin N, (OffendedVoterModel.Proof.SpinProduct.rankOne u v i j) ^ 2
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, (a * b) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (a * b * (N : ℝ)) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

/-- **Entrywise operator-norm bound for `rankTwo`.** If `|v i| ≤ b` for all `i`, then
`‖rankTwo v‖ ≤ 2 N b`. -/
theorem norm_rankTwo_le {N : ℕ} {v : Fin N → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ i, |v i| ≤ b) : ‖rankTwo v‖ ≤ 2 * (N : ℝ) * b := by
  have h1 : ∀ i : Fin N, |OffendedVoterModel.Proof.SpinProduct.onesVec N i| ≤ 1 := by
    intro i
    simp [OffendedVoterModel.Proof.SpinProduct.onesVec]
  have hA : ‖OffendedVoterModel.Proof.SpinProduct.rankOne
      (OffendedVoterModel.Proof.SpinProduct.onesVec N) v‖ ≤ 1 * b * (N : ℝ) :=
    norm_rankOne_le_of_bound _ _ zero_le_one hb h1 hv
  have hB : ‖OffendedVoterModel.Proof.SpinProduct.rankOne v
      (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ ≤ b * 1 * (N : ℝ) :=
    norm_rankOne_le_of_bound _ _ hb zero_le_one hv h1
  unfold rankTwo
  calc ‖OffendedVoterModel.Proof.SpinProduct.rankOne (OffendedVoterModel.Proof.SpinProduct.onesVec N) v +
          OffendedVoterModel.Proof.SpinProduct.rankOne v (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖
      ≤ ‖OffendedVoterModel.Proof.SpinProduct.rankOne (OffendedVoterModel.Proof.SpinProduct.onesVec N) v‖ +
          ‖OffendedVoterModel.Proof.SpinProduct.rankOne v (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ :=
        norm_add_le _ _
    _ ≤ 1 * b * (N : ℝ) + b * 1 * (N : ℝ) := add_le_add hA hB
    _ = 2 * (N : ℝ) * b := by ring

/-- **The `φφᵀ` martingale sum is the stopped sum of `phiMartingale`.** On a supported
stopped path the ungated centered increments equal the gated martingale increments. -/
theorem sum_phiMartingale_eq_stopped {N L : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support) :
    (∑ n : Fin L, ((phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) -
        OffendedVoterModel.Foundations.Probability.expectMatrix
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
          (fun t => phiMatrix t - phiMatrix (ω n.castSucc))))
      = ∑ n : Fin L,
          stoppedIncrement (bootstrapStop q ε η γ γt N)
            (fun s t' => phiMartingale q hq0 hq1 s t')
            (ω n.castSucc) (ω n.succ) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
  · have hstep := pathPMF_step_mem_support
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) hsupp n
    rw [stoppedStep_of_stop q hq0 hq1 hs] at hstep ⊢
    have heq : ω n.succ = ω n.castSucc := by
      simpa [PMF.support_pure] using hstep
    rw [heq, sub_self, stoppedIncrement_of_stop hs]
    ext i j
    simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect, Matrix.of_apply,
      Matrix.sub_apply, Matrix.zero_apply, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = ω n.castSucc <;> simp [ha]
  · rw [stoppedStep_of_not_stop q hq0 hq1 hs, stoppedIncrement_of_not_stop hs]
    rfl

/-- **The `μφ` martingale vector is the stopped sum of `incMuPhiVec`.** -/
theorem sum_incMuPhiVec_eq_stopped {N L : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support) :
    (fun i : Fin N => ∑ n : Fin L,
        ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) -
          OffendedVoterModel.Foundations.Probability.expect
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
            (fun t => stateMeanSpin t * statePhiVec t i -
              stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)))
      = ∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else incMuPhiVec q (ω n.castSucc) (ω n.succ) := by
  funext i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hs : bootstrapStop q ε η γ γt N (ω n.castSucc)
  · have hstep := pathPMF_step_mem_support
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) hsupp n
    rw [stoppedStep_of_stop q hq0 hq1 hs] at hstep ⊢
    have heq : ω n.succ = ω n.castSucc := by
      simpa [PMF.support_pure] using hstep
    simp only [hs, ↓reduceIte, heq, sub_self, zero_sub, neg_eq_zero,
      OffendedVoterModel.Foundations.Probability.expect, Pi.zero_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = ω n.castSucc <;> simp [ha]
  · rw [stoppedStep_of_not_stop q hq0 hq1 hs]
    simp only [hs, ↓reduceIte]
    have hN : 0 < N := Fin.pos i
    have hne := discordantEdges_nonempty_of_not_bootstrapStop hs
    have hmean := congrFun (congrFun (expectMatrix_incMuPhi q hq0 hq1 (ω n.castSucc) hne hN i) 0) 0
    have hsum : ∑ a : State N, ((stepPMF q hq0 hq1 (ω n.castSucc)) a).toReal = 1 := by
      simpa [OffendedVoterModel.Foundations.Probability.massOf] using
        OffendedVoterModel.Foundations.Probability.massOf_univ (stepPMF q hq0 hq1 (ω n.castSucc))
    set s := ω n.castSucc
    set t' := ω n.succ
    set c : ℝ :=
      (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
      - ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
        (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))
    have hinc : ∀ u : State N, incMuPhi q i s u 0 0 =
        (stateMeanSpin u * statePhiVec u i - stateMeanSpin s * statePhiVec s i) + c := by
      intro u
      simp only [incMuPhi, scalarMatrix, c]
      ring
    have hexp : OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
        (fun u => stateMeanSpin u * statePhiVec u i - stateMeanSpin s * statePhiVec s i) + c = 0 := by
      have h0 : OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
          (fun u => (stateMeanSpin u * statePhiVec u i - stateMeanSpin s * statePhiVec s i) + c) = 0 := by
        simpa [OffendedVoterModel.Foundations.Probability.expectMatrix, hinc] using hmean
      rw [OffendedVoterModel.Foundations.Probability.expect] at h0 ⊢
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at h0
      exact h0
    change (stateMeanSpin t' * statePhiVec t' i - stateMeanSpin s * statePhiVec s i) -
        OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
          (fun u => stateMeanSpin u * statePhiVec u i - stateMeanSpin s * statePhiVec s i) =
      incMuPhi q i s t' 0 0
    rw [hinc t']
    linarith

private lemma stoppedIncrement_const_smul {N d : ℕ} {stop : State N → Prop} [DecidablePred stop]
    (c : ℝ) (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ) (s t : State N) :
    stoppedIncrement stop (fun s' t' => c • Y s' t') s t =
      c • stoppedIncrement stop Y s t := by
  by_cases h : stop s
  · simp [stoppedIncrement, h]
  · simp [stoppedIncrement, h]

private lemma rankTwo_zero {N : ℕ} : rankTwo (0 : Fin N → ℝ) = 0 := by
  ext i j
  simp [rankTwo, rankOne_apply]

private lemma rankTwo_add {N : ℕ} (u v : Fin N → ℝ) :
    rankTwo (u + v) = rankTwo u + rankTwo v := by
  ext i j
  simp [rankTwo, rankOne_apply, OffendedVoterModel.Proof.SpinProduct.onesVec]
  ring

private lemma rankTwo_sub {N : ℕ} (u v : Fin N → ℝ) :
    rankTwo (u - v) = rankTwo u - rankTwo v := by
  ext i j
  simp [rankTwo, rankOne_apply, OffendedVoterModel.Proof.SpinProduct.onesVec]
  ring

private lemma rankTwo_neg {N : ℕ} (u : Fin N → ℝ) :
    rankTwo (-u) = -rankTwo u := by
  ext i j
  simp [rankTwo, rankOne_apply, OffendedVoterModel.Proof.SpinProduct.onesVec]
  ring

private lemma rankTwo_smul {N : ℕ} (c : ℝ) (u : Fin N → ℝ) :
    rankTwo (c • u) = c • rankTwo u := by
  ext i j
  simp [rankTwo, rankOne_apply, OffendedVoterModel.Proof.SpinProduct.onesVec]
  ring

private lemma rankTwo_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin N → ℝ) :
    rankTwo (∑ k ∈ s, f k) = ∑ k ∈ s, rankTwo (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rankTwo_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, rankTwo_add, ih]

theorem norm_rankTwo_le_sqrt_mul_l2 {N : ℕ} (v : Fin N → ℝ) :
    ‖rankTwo v‖ ≤ 2 * Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 v‖ := by
  have hnorm_sq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin N, (v j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hA : ‖OffendedVoterModel.Proof.SpinProduct.rankOne
      (OffendedVoterModel.Proof.SpinProduct.onesVec N) v‖ ≤
      Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 v‖ := by
    refine (l2_opNorm_le_frobenius _).trans ?_
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hnorm_sq]
    have hsum :
        ∑ i : Fin N, ∑ j : Fin N,
          (OffendedVoterModel.Proof.SpinProduct.rankOne
            (OffendedVoterModel.Proof.SpinProduct.onesVec N) v i j) ^ 2 =
          (N : ℝ) * ∑ j : Fin N, (v j) ^ 2 := by
      simp [rankOne_apply, OffendedVoterModel.Proof.SpinProduct.onesVec,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum]
  have hB : ‖OffendedVoterModel.Proof.SpinProduct.rankOne v
      (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ ≤
      Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 v‖ := by
    refine (l2_opNorm_le_frobenius _).trans ?_
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hnorm_sq]
    have hsum :
        ∑ i : Fin N, ∑ j : Fin N,
          (OffendedVoterModel.Proof.SpinProduct.rankOne v
            (OffendedVoterModel.Proof.SpinProduct.onesVec N) i j) ^ 2 =
          (N : ℝ) * ∑ i : Fin N, (v i) ^ 2 := by
      simp [rankOne_apply, OffendedVoterModel.Proof.SpinProduct.onesVec,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsum]
  unfold rankTwo
  calc ‖OffendedVoterModel.Proof.SpinProduct.rankOne (OffendedVoterModel.Proof.SpinProduct.onesVec N) v +
          OffendedVoterModel.Proof.SpinProduct.rankOne v (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖
      ≤ ‖OffendedVoterModel.Proof.SpinProduct.rankOne (OffendedVoterModel.Proof.SpinProduct.onesVec N) v‖ +
          ‖OffendedVoterModel.Proof.SpinProduct.rankOne v (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 v‖ + Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 v‖ :=
        add_le_add hA hB
    _ = 2 * Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 v‖ := by ring

private theorem edgeDensity_le_one_local {N : ℕ} (s : State N) :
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

private theorem eps_le_edgeDensity_of_not_sparse_local {N : ℕ} {ε : ℝ} {s : State N}
    (hN : 2 ≤ N) (hns : ¬ Sparse N ε s) :
    ε ≤ edgeDensity N s := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hns
  unfold edgeDensity
  exact (le_div_iff₀ hCpos).mpr hge

private theorem norm_sum_driftEgood_gated_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (ω : Fin (L + 1) → State N) :
    ‖∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
          driftEgood (ω n.castSucc)‖ ≤
      16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) /
        (ε * η * (1 - η) * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hB : 0 ≤ 16 * (1 - q) * (γ + 1 / (N : ℝ)) / (ε * η * (1 - η) * (N : ℝ)) := by
    positivity
  calc ‖∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            driftEgood (ω n.castSucc)‖
      ≤ ∑ n : Fin L,
          ‖if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
           else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
             driftEgood (ω n.castSucc)‖ := norm_sum_le _ _
    _ ≤ ∑ _n : Fin L,
          16 * (1 - q) * (γ + 1 / (N : ℝ)) / (ε * η * (1 - η) * (N : ℝ)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
        · simp only [hstop, ↓reduceIte, norm_zero]
          exact hB
        · simp only [hstop, ↓reduceIte]
          set s := ω n.castSucc
          have hns : ¬ Sparse N ε s := fun h => hstop (Or.inr (Or.inl h))
          have hnb : ¬ NearBoundary N η s := fun h => hstop (Or.inr (Or.inr (Or.inl h)))
          have hgood : GoodGraph N γ γt s :=
            not_not.mp fun h => hstop (Or.inr (Or.inr (Or.inr h)))
          have hp_ge : ε ≤ edgeDensity N s := eps_le_edgeDensity_of_not_sparse_local hN hns
          have hp_le : edgeDensity N s ≤ 1 := edgeDensity_le_one_local s
          have hd_ge_p : edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
              (s.discordantEdges.card : ℝ) :=
            discCard_ge_of_goodGraph_not_nearBoundary hgood hnb hη.le hγ0 hγ hN hNbig
          have hd_ge : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤ (s.discordantEdges.card : ℝ) := by
            have hpos : 0 ≤ (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
            have h1 : ε * ((N : ℝ) ^ 2 * η * (1 - η) / 4) ≤
                edgeDensity N s * ((N : ℝ) ^ 2 * η * (1 - η) / 4) :=
              mul_le_mul_of_nonneg_right hp_ge hpos
            linarith
          have hlb_pos : 0 < ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
          have hd_pos : (0 : ℝ) < (s.discordantEdges.card : ℝ) := hlb_pos.trans_le hd_ge
          have hcoeff_nonneg : 0 ≤ (1 - q) / (s.discordantEdges.card : ℝ) :=
            div_nonneg h1q hd_pos.le
          have hE_le : ‖driftEgood s‖ ≤ 4 * (γ + 1 / (N : ℝ)) * (N : ℝ) := by
            have h1 := norm_driftEgood_le hN hgood hγ0
            have hpos : 0 ≤ 4 * (γ + 1 / (N : ℝ)) := by positivity
            have h2 : 4 * (γ + 1 / (N : ℝ)) * edgeDensity N s ≤
                4 * (γ + 1 / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hp_le hpos
            have h3 : 4 * (γ + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) ≤
                4 * (γ + 1 / (N : ℝ)) * 1 * (N : ℝ) :=
              mul_le_mul_of_nonneg_right h2 hNpos.le
            linarith
          have hcoeff_le : (1 - q) / (s.discordantEdges.card : ℝ) ≤
              4 * (1 - q) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
            have h1 : (1 - q) / (s.discordantEdges.card : ℝ) ≤
                (1 - q) / (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4) :=
              div_le_div_of_nonneg_left h1q hlb_pos hd_ge
            have h2 : (1 - q) / (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4) =
                4 * (1 - q) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
              field_simp [hNpos.ne', hε.ne', hη.ne', h1η.ne']
            linarith
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nonneg]
          calc ((1 - q) / (s.discordantEdges.card : ℝ)) * ‖driftEgood s‖
              ≤ (4 * (1 - q) / (ε * (N : ℝ) ^ 2 * η * (1 - η))) *
                  (4 * (γ + 1 / (N : ℝ)) * (N : ℝ)) :=
                mul_le_mul hcoeff_le hE_le (norm_nonneg _) (by positivity)
            _ = 16 * (1 - q) * (γ + 1 / (N : ℝ)) / (ε * η * (1 - η) * (N : ℝ)) := by
                field_simp [hNpos.ne', hε.ne', hη.ne', h1η.ne']
                ring
    _ = 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) /
          (ε * η * (1 - η) * (N : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem norm_sum_phiMatrix_drift_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q)
    (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) (hγt0 : 0 ≤ γt)
    (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {tφ : ℝ}
    (hMφ : ‖∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => ((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 s t')
          (ω n.castSucc) (ω n.succ)‖ ≤ tφ) :
    ‖∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) • phiMatrix (ω n.castSucc)‖ ≤
      4 * (1 - q) / q + tφ
        + 8 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η)) := by
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos_nat
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  set cφ : ℝ := (1 - q) / (2 * q * (N : ℝ))
  have hcφ0 : 0 ≤ cφ := by positivity
  rw [sum_phiMatrix_drift_eq q hq0 hq1 hq.ne' s0 ω hNpos_nat hsupp]
  set Bφ := phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0)
  set Mφ := ∑ n : Fin L, ((phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) -
      OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
        (fun t => phiMatrix t - phiMatrix (ω n.castSucc)))
  set Rφ := ∑ n : Fin L,
      (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
       else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) •
         (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
              (edgeDensity N (ω n.castSucc)) * phiMatrix (ω n.castSucc) +
           phiMatrix (ω n.castSucc) *
             OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
              (edgeDensity N (ω n.castSucc))))
  set Qφ := ∑ n : Fin L,
      (if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
       else ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
         (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N))
  have hsplit : cφ • (-Bφ + Mφ - (q / 2) • Rφ + Qφ) =
      cφ • (-Bφ) + cφ • Mφ - cφ • ((q / 2) • Rφ) + cφ • Qφ := by
    simp only [smul_add, smul_sub]
  rw [hsplit]
  have hB_bound : ‖cφ • (-Bφ)‖ ≤ 4 * (1 - q) / q := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcφ0, norm_neg]
    calc cφ * ‖Bφ‖ ≤ cφ * (8 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_phiMatrix_sub_le hNpos_nat (ω 0) (ω (Fin.last L))) hcφ0
      _ = 4 * (1 - q) / q := by
          dsimp only [cφ]
          field_simp [hq.ne', hNpos.ne']
          ring
  have hM_bound : ‖cφ • Mφ‖ ≤ tφ := by
    have hMeq : cφ • Mφ = ∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => cφ • phiMartingale q hq0 hq1 s t')
          (ω n.castSucc) (ω n.succ) := by
      dsimp only [Mφ]
      rw [sum_phiMartingale_eq_stopped q hq0 hq1 s0 ω hsupp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [stoppedIncrement_const_smul]
    rw [hMeq]
    exact hMφ
  have hR_bound : ‖Rφ‖ ≤ (L : ℝ) * (32 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η))) := by
    have hBR : 0 ≤ 32 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η)) := by positivity
    calc ‖Rφ‖ ≤ ∑ n : Fin L,
            ‖if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
             else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) •
               (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc)) * phiMatrix (ω n.castSucc) +
                 phiMatrix (ω n.castSucc) *
                   OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                    (edgeDensity N (ω n.castSucc)))‖ := norm_sum_le _ _
      _ ≤ ∑ _n : Fin L, 32 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
          · simp only [hstop, ↓reduceIte, norm_zero]
            exact hBR
          · simp only [hstop, ↓reduceIte]
            set s := ω n.castSucc
            have hns : ¬ Sparse N ε s := fun h => hstop (Or.inr (Or.inl h))
            have hnb : ¬ NearBoundary N η s := fun h => hstop (Or.inr (Or.inr (Or.inl h)))
            have hgood : GoodGraph N γ γt s :=
              not_not.mp fun h => hstop (Or.inr (Or.inr (Or.inr h)))
            have hp_pos : 0 < edgeDensity N s :=
              hε0.trans_le (eps_le_edgeDensity_of_not_sparse_local hN hns)
            have hd_ge : edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
                (s.discordantEdges.card : ℝ) :=
              discCard_ge_of_goodGraph_not_nearBoundary hgood hnb hη0.le hγ0 hγ hN hNbig
            have hlb_pos : 0 < edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
            have hd_pos : 0 < (s.discordantEdges.card : ℝ) := hlb_pos.trans_le hd_ge
            have hinv_le : 1 / (s.discordantEdges.card : ℝ) ≤
                4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η)) := by
              have h1 := div_le_div_of_nonneg_left zero_le_one hlb_pos hd_ge
              have h2 : 1 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4) =
                  4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η)) := by
                field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
              linarith
            have hdL := norm_deltaL_le hNpos_nat hgood hp_pos.le
            have hphi := norm_phiMatrix_le s hNpos_nat
            have hmul1 : ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) *
                phiMatrix s‖ ≤ (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) * (4 * (N : ℝ)) :=
              (norm_mul_le _ _).trans (mul_le_mul hdL hphi (norm_nonneg _) (by positivity))
            have hmul2 : ‖phiMatrix s *
                OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ ≤
                (4 * (N : ℝ)) * ((γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ)) :=
              (norm_mul_le _ _).trans (mul_le_mul hphi hdL (norm_nonneg _) (by positivity))
            have hsum_norm :
                ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
                  phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ ≤
                8 * (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) ^ 2 := by
              calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
                _ ≤ (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) * (4 * (N : ℝ)) +
                    (4 * (N : ℝ)) * ((γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ)) :=
                  add_le_add hmul1 hmul2
                _ = 8 * (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) ^ 2 := by ring
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            calc (1 / (s.discordantEdges.card : ℝ)) * ‖_‖
                ≤ (4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η))) *
                    (8 * (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) ^ 2) :=
                  mul_le_mul hinv_le hsum_norm (norm_nonneg _) (by positivity)
              _ = 32 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η)) := by
                  field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
                  ring
      _ = (L : ℝ) * (32 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hQ_bound : ‖Qφ‖ ≤ (L : ℝ) * (32 * q * (1 + γt) / ((N : ℝ) * η * (1 - η))) := by
    have hBQ : 0 ≤ 32 * q * (1 + γt) / ((N : ℝ) * η * (1 - η)) := by positivity
    calc ‖Qφ‖ ≤ ∑ n : Fin L,
            ‖if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
             else ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
               (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)‖ := norm_sum_le _ _
      _ ≤ ∑ _n : Fin L, 32 * q * (1 + γt) / ((N : ℝ) * η * (1 - η)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
          · simp only [hstop, ↓reduceIte, norm_zero]
            exact hBQ
          · simp only [hstop, ↓reduceIte]
            set s := ω n.castSucc
            have hns : ¬ Sparse N ε s := fun h => hstop (Or.inr (Or.inl h))
            have hnb : ¬ NearBoundary N η s := fun h => hstop (Or.inr (Or.inr (Or.inl h)))
            have hgood : GoodGraph N γ γt s :=
              not_not.mp fun h => hstop (Or.inr (Or.inr (Or.inr h)))
            have hp_pos : 0 < edgeDensity N s :=
              hε0.trans_le (eps_le_edgeDensity_of_not_sparse_local hN hns)
            have hd_ge : edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
                (s.discordantEdges.card : ℝ) :=
              discCard_ge_of_goodGraph_not_nearBoundary hgood hnb hη0.le hγ0 hγ hN hNbig
            have hlb_pos : 0 < edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
            have hd_pos : 0 < (s.discordantEdges.card : ℝ) := hlb_pos.trans_le hd_ge
            have hcoeff_le : (2 * q) / (s.discordantEdges.card : ℝ) ≤
                8 * q / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η)) := by
              have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * q) hlb_pos hd_ge
              have h2 : (2 * q) / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4) =
                  8 * q / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η)) := by
                field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
                ring
              linarith
            have hpi := norm_piPerp_diagonal_discDeg_piPerp_le hNpos_nat hgood hp_pos.le hγt0
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            calc ((2 * q) / (s.discordantEdges.card : ℝ)) *
                    ‖piPerp N * Matrix.diagonal (discDeg s) * piPerp N‖
                ≤ (8 * q / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η))) *
                    (4 * (1 + γt) * edgeDensity N s * (N : ℝ)) :=
                  mul_le_mul hcoeff_le hpi (norm_nonneg _) (by positivity)
              _ = 32 * q * (1 + γt) / ((N : ℝ) * η * (1 - η)) := by
                  field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
                  ring
      _ = (L : ℝ) * (32 * q * (1 + γt) / ((N : ℝ) * η * (1 - η))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR_scaled : ‖cφ • ((q / 2) • Rφ)‖ ≤
      8 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hcφ0, abs_of_nonneg (by positivity : 0 ≤ q / 2)]
    calc cφ * (q / 2 * ‖Rφ‖)
        ≤ cφ * (q / 2 * ((L : ℝ) * (32 * (γ + γt + 1 / (N : ℝ)) / (η * (1 - η))))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hR_bound (by positivity)) hcφ0
      _ = 8 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) := by
          dsimp only [cφ]
          field_simp [hq.ne', hNpos.ne', hη0.ne', h1η.ne']
          ring
  have hQ_scaled : ‖cφ • Qφ‖ ≤
      16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcφ0]
    calc cφ * ‖Qφ‖
        ≤ cφ * ((L : ℝ) * (32 * q * (1 + γt) / ((N : ℝ) * η * (1 - η)))) :=
          mul_le_mul_of_nonneg_left hQ_bound hcφ0
      _ = 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η)) := by
          dsimp only [cφ]
          field_simp [hq.ne', hNpos.ne', hη0.ne', h1η.ne']
          ring
  have htri1 := norm_add_le (cφ • (-Bφ) + cφ • Mφ - cφ • ((q / 2) • Rφ)) (cφ • Qφ)
  have htri2 := norm_sub_le (cφ • (-Bφ) + cφ • Mφ) (cφ • ((q / 2) • Rφ))
  have htri3 := norm_add_le (cφ • (-Bφ)) (cφ • Mφ)
  linarith

private theorem norm_sum_muPhi_drift_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q)
    (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) (hγt0 : 0 ≤ γt)
    (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {tμ : ℝ}
    (hMμ : ‖∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => ((1 - q) / (q * (N : ℝ))) • rankTwo (incMuPhiVec q s t'))
          (ω n.castSucc) (ω n.succ)‖ ≤ tμ) :
    ‖∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
          (stateMeanSpin (ω n.castSucc) • rankTwo (statePhiVec (ω n.castSucc)))‖ ≤
      8 * (1 - q) / q + 2 * tμ
        + 8 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos_nat
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  set cμ : ℝ := (1 - q) / (q * (N : ℝ))
  have hcμ0 : 0 ≤ cμ := by positivity
  set S : Fin N → ℝ := fun i =>
    ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else ((1 - q) * edgeDensity N (ω n.castSucc) /
        (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
        (stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i)
  have hS_mat :
      (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) * edgeDensity N (ω n.castSucc) /
            (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
            (stateMeanSpin (ω n.castSucc) • rankTwo (statePhiVec (ω n.castSucc))))
        = rankTwo S := by
    have hS_eq : S = ∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : Fin N → ℝ)
        else (((1 - q) * edgeDensity N (ω n.castSucc) /
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
          stateMeanSpin (ω n.castSucc)) • statePhiVec (ω n.castSucc) := by
      funext i
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
      · simp [hstop]
      · simp only [hstop, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        ring
    rw [hS_eq, rankTwo_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
    · simp [hstop, rankTwo_zero]
    · simp only [hstop, ↓reduceIte, rankTwo_smul, smul_smul]
  rw [hS_mat]
  set Bμ : Fin N → ℝ := fun i =>
    stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
      stateMeanSpin (ω 0) * statePhiVec (ω 0) i
  set Mμ : Fin N → ℝ := fun i =>
    ∑ n : Fin L,
      ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
          stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) -
        OffendedVoterModel.Foundations.Probability.expect
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω n.castSucc))
          (fun t => stateMeanSpin t * statePhiVec t i -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i))
  set Rμ : Fin N → ℝ := fun i =>
    ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else (1 / ((ω n.castSucc).discordantEdges.card : ℝ)) *
        (stateMeanSpin (ω n.castSucc) *
          (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
             (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) i)
  set Qμ : Fin N → ℝ := fun i =>
    ∑ n : Fin L,
      if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
      else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
        (discDeg (ω n.castSucc) i -
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))
  have hS_decomp : S = cμ • (-Bμ + Mμ - (q / 2) • Rμ + Qμ) := by
    funext i
    simpa [S, cμ, Bμ, Mμ, Rμ, Qμ] using
      sum_muPhi_drift_eq q hq0 hq1 hq.ne' s0 ω hNpos_nat i hsupp
  rw [hS_decomp, rankTwo_smul, rankTwo_add, rankTwo_sub, rankTwo_add, rankTwo_neg, rankTwo_smul]
  simp only [smul_add, smul_sub]
  have hB_bound : ‖cμ • (-rankTwo Bμ)‖ ≤ 8 * (1 - q) / q := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcμ0, norm_neg]
    have hB : ‖rankTwo Bμ‖ ≤ 2 * (N : ℝ) * 4 :=
      norm_rankTwo_le (by positivity) (fun i => abs_muPhi_sub_le hNpos_nat (ω 0) (ω (Fin.last L)) i)
    calc cμ * ‖rankTwo Bμ‖ ≤ cμ * (2 * (N : ℝ) * 4) :=
          mul_le_mul_of_nonneg_left hB hcμ0
      _ = 8 * (1 - q) / q := by
          dsimp only [cμ]
          field_simp [hq.ne', hNpos.ne']
          ring
  have hM_bound : ‖cμ • rankTwo Mμ‖ ≤ 2 * tμ := by
    have hMeq : cμ • rankTwo Mμ = ∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => cμ • rankTwo (incMuPhiVec q s t'))
          (ω n.castSucc) (ω n.succ) := by
      have hMvec : Mμ = ∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else incMuPhiVec q (ω n.castSucc) (ω n.succ) :=
        sum_incMuPhiVec_eq_stopped q hq0 hq1 s0 ω hsupp
      rw [hMvec, rankTwo_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
      · simp [hstop, rankTwo_zero, stoppedIncrement_of_stop]
      · simp [hstop, stoppedIncrement_of_not_stop]
    rw [hMeq]
    have htμ0 : 0 ≤ tμ := (norm_nonneg _).trans hMμ
    linarith
  have hR_l2 : ‖WithLp.toLp 2 Rμ‖ ≤
      (L : ℝ) * (8 * (γ + γt + 1 / (N : ℝ)) * Real.sqrt (N : ℝ) / ((N : ℝ) * η * (1 - η))) := by
    have hBR : 0 ≤ 8 * (γ + γt + 1 / (N : ℝ)) * Real.sqrt (N : ℝ) / ((N : ℝ) * η * (1 - η)) := by
      positivity
    have hR_eq : WithLp.toLp 2 Rμ = ∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : EuclideanSpace ℝ (Fin N))
        else ((1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * stateMeanSpin (ω n.castSucc)) •
          WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
             (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)) := by
      ext i
      simp only [WithLp.ofLp_sum, Finset.sum_apply, Rμ]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
      · simp [hstop]
      · simp only [hstop, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        ring
    rw [hR_eq]
    calc ‖∑ n : Fin L,
            if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : EuclideanSpace ℝ (Fin N))
            else ((1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * stateMeanSpin (ω n.castSucc)) •
              WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                 (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))‖
        ≤ ∑ n : Fin L,
            ‖if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : EuclideanSpace ℝ (Fin N))
             else ((1 / ((ω n.castSucc).discordantEdges.card : ℝ)) * stateMeanSpin (ω n.castSucc)) •
               WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix (ω n.castSucc))
                  (edgeDensity N (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n : Fin L,
            8 * (γ + γt + 1 / (N : ℝ)) * Real.sqrt (N : ℝ) / ((N : ℝ) * η * (1 - η)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
          · simp only [hstop, ↓reduceIte, norm_zero]
            exact hBR
          · simp only [hstop, ↓reduceIte]
            set s := ω n.castSucc
            have hns : ¬ Sparse N ε s := fun h => hstop (Or.inr (Or.inl h))
            have hnb : ¬ NearBoundary N η s := fun h => hstop (Or.inr (Or.inr (Or.inl h)))
            have hgood : GoodGraph N γ γt s :=
              not_not.mp fun h => hstop (Or.inr (Or.inr (Or.inr h)))
            have hp_pos : 0 < edgeDensity N s :=
              hε0.trans_le (eps_le_edgeDensity_of_not_sparse_local hN hns)
            have hd_ge : edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
                (s.discordantEdges.card : ℝ) :=
              discCard_ge_of_goodGraph_not_nearBoundary hgood hnb hη0.le hγ0 hγ hN hNbig
            have hlb_pos : 0 < edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
            have hd_pos : 0 < (s.discordantEdges.card : ℝ) := hlb_pos.trans_le hd_ge
            have hinv_le : 1 / (s.discordantEdges.card : ℝ) ≤
                4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η)) := by
              have h1 := div_le_div_of_nonneg_left zero_le_one hlb_pos hd_ge
              have h2 : 1 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4) =
                  4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η)) := by
                field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
              linarith
            have hμ_le : |stateMeanSpin s| ≤ 1 := abs_stateMeanSpin_le s hNpos_nat
            have hφ_l2 : ‖WithLp.toLp 2 (statePhiVec s)‖ ≤ 2 * Real.sqrt (N : ℝ) := by
              rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
              calc ∑ j : Fin N, ‖statePhiVec s j‖ ^ 2
                  ≤ ∑ _j : Fin N, (2 : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [Real.norm_eq_abs]
                    have hj := abs_statePhiVec_le s hNpos_nat j
                    nlinarith [abs_nonneg (statePhiVec s j)]
                _ = (2 * Real.sqrt (N : ℝ)) ^ 2 := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
                    ring
            have hmulVec :
                ‖WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) *ᵥ
                    statePhiVec s)‖ ≤
                  ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ *
                    ‖WithLp.toLp 2 (statePhiVec s)‖ :=
              Matrix.l2_opNorm_mulVec
                (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s))
                (WithLp.toLp 2 (statePhiVec s))
            have hdL := norm_deltaL_le hNpos_nat hgood hp_pos.le
            have hvec_le :
                ‖WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) *ᵥ
                    statePhiVec s)‖ ≤
                  (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
              hmulVec.trans (mul_le_mul hdL hφ_l2 (norm_nonneg _) (by positivity))
            have hcoeff_abs : |(1 / (s.discordantEdges.card : ℝ)) * stateMeanSpin s| ≤
                4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η)) := by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (s.discordantEdges.card : ℝ))]
              calc (1 / (s.discordantEdges.card : ℝ)) * |stateMeanSpin s|
                  ≤ (4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η))) * 1 :=
                    mul_le_mul hinv_le hμ_le (abs_nonneg _) (by positivity)
                _ = 4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η)) := mul_one _
            rw [norm_smul, Real.norm_eq_abs]
            calc |(1 / (s.discordantEdges.card : ℝ)) * stateMeanSpin s| *
                    ‖WithLp.toLp 2 (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) *ᵥ
                      statePhiVec s)‖
                ≤ (4 / (edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η))) *
                    ((γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) * (2 * Real.sqrt (N : ℝ))) :=
                  mul_le_mul hcoeff_abs hvec_le (norm_nonneg _) (by positivity)
              _ = 8 * (γ + γt + 1 / (N : ℝ)) * Real.sqrt (N : ℝ) / ((N : ℝ) * η * (1 - η)) := by
                  field_simp [hp_pos.ne', hNpos.ne', hη0.ne', h1η.ne']
                  ring
      _ = (L : ℝ) * (8 * (γ + γt + 1 / (N : ℝ)) * Real.sqrt (N : ℝ) / ((N : ℝ) * η * (1 - η))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR_scaled : ‖cμ • ((q / 2) • rankTwo Rμ)‖ ≤
      8 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hcμ0, abs_of_nonneg (by positivity : 0 ≤ q / 2)]
    have hRmat : ‖rankTwo Rμ‖ ≤
        2 * Real.sqrt (N : ℝ) *
          ((L : ℝ) * (8 * (γ + γt + 1 / (N : ℝ)) * Real.sqrt (N : ℝ) / ((N : ℝ) * η * (1 - η)))) :=
      (norm_rankTwo_le_sqrt_mul_l2 Rμ).trans
        (mul_le_mul_of_nonneg_left hR_l2 (by positivity))
    calc cμ * (q / 2 * ‖rankTwo Rμ‖)
        ≤ cμ * (q / 2 * (2 * Real.sqrt (N : ℝ) *
            ((L : ℝ) * (8 * (γ + γt + 1 / (N : ℝ)) * Real.sqrt (N : ℝ) / ((N : ℝ) * η * (1 - η)))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRmat (by positivity)) hcμ0
      _ = 8 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) := by
          have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg N)
          dsimp only [cμ]
          field_simp [hq.ne', hNpos.ne', hη0.ne', h1η.ne']
          ring_nf
          rw [hsq]
          ring
  have hQ_coord : ∀ i : Fin N, |Qμ i| ≤
      (L : ℝ) * (8 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) + 4 * q / (N : ℝ) ^ 2) := by
    intro i
    have hBQ : 0 ≤ 8 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) + 4 * q / (N : ℝ) ^ 2 := by
      positivity
    calc |Qμ i|
        ≤ ∑ n : Fin L,
            |if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
             else ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
               (discDeg (ω n.castSucc) i -
                 (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin L,
            (8 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) + 4 * q / (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
          · simp only [hstop, ↓reduceIte, abs_zero]
            exact hBQ
          · simp only [hstop, ↓reduceIte]
            set s := ω n.castSucc
            have hns : ¬ Sparse N ε s := fun h => hstop (Or.inr (Or.inl h))
            have hnb : ¬ NearBoundary N η s := fun h => hstop (Or.inr (Or.inr (Or.inl h)))
            have hgood : GoodGraph N γ γt s :=
              not_not.mp fun h => hstop (Or.inr (Or.inr (Or.inr h)))
            have hp_ge : ε ≤ edgeDensity N s := eps_le_edgeDensity_of_not_sparse_local hN hns
            have hp_pos : 0 < edgeDensity N s := hε0.trans_le hp_ge
            have hd_ge_p : edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
                (s.discordantEdges.card : ℝ) :=
              discCard_ge_of_goodGraph_not_nearBoundary hgood hnb hη0.le hγ0 hγ hN hNbig
            have hd_ge : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤ (s.discordantEdges.card : ℝ) := by
              have hpos : 0 ≤ (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
              have h1 : ε * ((N : ℝ) ^ 2 * η * (1 - η) / 4) ≤
                  edgeDensity N s * ((N : ℝ) ^ 2 * η * (1 - η) / 4) :=
                mul_le_mul_of_nonneg_right hp_ge hpos
              linarith
            have hlb_pos : 0 < ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
            have hdrift := abs_muPhi_drift_le hNpos_nat hgood hp_pos.le hγt0 hq0 i
            have hfirst : 2 * q * (1 + γt) / (s.discordantEdges.card : ℝ) ≤
                8 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
              have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * q * (1 + γt)) hlb_pos hd_ge
              have h2 : 2 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4) =
                  8 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) := by
                field_simp [hε0.ne', hNpos.ne', hη0.ne', h1η.ne']
                ring
              linarith
            linarith
      _ = (L : ℝ) * (8 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) + 4 * q / (N : ℝ) ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hQ_scaled : ‖cμ • rankTwo Qμ‖ ≤
      16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2) +
        8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcμ0]
    have hQmat : ‖rankTwo Qμ‖ ≤
        2 * (N : ℝ) *
          ((L : ℝ) * (8 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) + 4 * q / (N : ℝ) ^ 2)) :=
      norm_rankTwo_le (by positivity) hQ_coord
    calc cμ * ‖rankTwo Qμ‖
        ≤ cμ * (2 * (N : ℝ) *
            ((L : ℝ) * (8 * q * (1 + γt) / (ε * (N : ℝ) ^ 2 * η * (1 - η)) + 4 * q / (N : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hQmat hcμ0
      _ = 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2) +
            8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2 := by
          dsimp only [cμ]
          field_simp [hq.ne', hε0.ne', hNpos.ne', hη0.ne', h1η.ne']
          ring
  have htri1 := norm_add_le (cμ • (-rankTwo Bμ) + cμ • rankTwo Mμ - cμ • ((q / 2) • rankTwo Rμ)) (cμ • rankTwo Qμ)
  have htri2 := norm_sub_le (cμ • (-rankTwo Bμ) + cμ • rankTwo Mμ) (cμ • ((q / 2) • rankTwo Rμ))
  have htri3 := norm_add_le (cμ • (-rankTwo Bμ)) (cμ • rankTwo Mμ)
  linarith

/-- **Deterministic gated epoch drift bound (L7).** -/
theorem norm_sum_epochDrift_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1)
    (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) (hγt0 : 0 ≤ γt)
    (s0 : State N) (ω : Fin (L + 1) → State N)
    (hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    {tφ tμ : ℝ}
    (hMφ : ‖∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => ((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 s t')
          (ω n.castSucc) (ω n.succ)‖ ≤ tφ)
    (hMμ : ‖∑ n : Fin L,
        stoppedIncrement (bootstrapStop q ε η γ γt N)
          (fun s t' => ((1 - q) / (q * (N : ℝ))) • rankTwo (incMuPhiVec q s t'))
          (ω n.castSucc) (ω n.succ)‖ ≤ tμ) :
    ‖∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else epochDrift q (ω n.castSucc)‖ ≤
      12 * (1 - q) / q + tφ + 2 * tμ
        + 16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η))
        + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
        + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)) := by
  let _ := hq1lt
  rw [sum_epochDrift_eq_decomp q hq0 hq1 s0 ω]
  have hsplit :
      (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) * edgeDensity N (ω n.castSucc) /
              (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
            (phiMatrix (ω n.castSucc) + stateMeanSpin (ω n.castSucc) •
              (OffendedVoterModel.Proof.SpinProduct.rankOne
                  (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec (ω n.castSucc)) +
                OffendedVoterModel.Proof.SpinProduct.rankOne
                  (statePhiVec (ω n.castSucc)) (OffendedVoterModel.Proof.SpinProduct.onesVec N)))) =
      (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) * edgeDensity N (ω n.castSucc) /
              (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) • phiMatrix (ω n.castSucc)) +
      (∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else ((1 - q) * edgeDensity N (ω n.castSucc) /
              (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
            (stateMeanSpin (ω n.castSucc) • rankTwo (statePhiVec (ω n.castSucc)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hstop : bootstrapStop q ε η γ γt N (ω n.castSucc)
    · simp [hstop]
    · simp only [hstop, ↓reduceIte, rankTwo]
      rw [smul_add]
  have hphi := norm_sum_phiMatrix_drift_le hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγ hNbig hγt0 s0 ω hsupp hMφ
  have hmu := norm_sum_muPhi_drift_le hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγ hNbig hγt0 s0 ω hsupp hMμ
  have hegood := norm_sum_driftEgood_gated_le (γt := γt) hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig ω
  have htri1 := norm_add_le
    (-∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
            (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
          (phiMatrix (ω n.castSucc) + stateMeanSpin (ω n.castSucc) •
            (OffendedVoterModel.Proof.SpinProduct.rankOne
                (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec (ω n.castSucc)) +
              OffendedVoterModel.Proof.SpinProduct.rankOne
                (statePhiVec (ω n.castSucc)) (OffendedVoterModel.Proof.SpinProduct.onesVec N))))
    (∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
          driftEgood (ω n.castSucc))
  rw [norm_neg] at htri1
  rw [hsplit] at htri1 ⊢
  have htri2 := norm_add_le
    (∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
            (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) • phiMatrix (ω n.castSucc))
    (∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) * edgeDensity N (ω n.castSucc) /
            (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
          (stateMeanSpin (ω n.castSucc) • rankTwo (statePhiVec (ω n.castSucc))))
  have h1 : 4 * (1 - q) / q + 8 * (1 - q) / q = 12 * (1 - q) / q := by ring
  have h2 :
      8 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) +
        8 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) =
      16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η)) := by ring
  linarith

end OffendedVoterModel.Proof
