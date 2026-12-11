module

public import OffendedVoterModel.Proof.EpochScaledJumps

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Sharpened `V_φφ` without the extra `1/q`

An edge deletion leaves the spin vector (hence `phiMatrix`) unchanged, so only the two
opinion-adoption outcomes, of total mass `q`, contribute to the conditional second moment
of the centered `φφᵀ` increment.
-/

/-- The opinion-adoption outcomes of one voter step. -/
@[expose] noncomputable def adoptionSet {N : ℕ} (s : State N) : Finset (State N) :=
  Finset.univ.filter (fun t => ∃ e ∈ s.discordantEdges, t = s.adoptOne e ∨ t = s.adoptZero e)

/-- **The adoption outcomes have total mass at most `q`.** -/
theorem massOf_adoptionSet_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) :
    OffendedVoterModel.Foundations.Probability.massOf (stepPMF q hq0 hq1 s) (adoptionSet s) ≤ q := by
  unfold stepPMF
  by_cases hne : s.discordantEdges.Nonempty
  · rw [dite_eq_left hne]
    refine OffendedVoterModel.Foundations.Probability.massOf_uniformOfFinset_bind_le _ hne _ _ q (fun e he => ?_)
    rw [OffendedVoterModel.Foundations.Probability.massOf_bind, Fin.sum_univ_three]
    change (outcomePMF q hq0 hq1 0).toReal *
        OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.adoptOne e)) (adoptionSet s) +
      (outcomePMF q hq0 hq1 1).toReal *
        OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.adoptZero e)) (adoptionSet s) +
      (outcomePMF q hq0 hq1 2).toReal *
        OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.deleteEdge e)) (adoptionSet s) ≤ q
    have h0 : OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.adoptOne e)) (adoptionSet s) ≤ 1 := by
      unfold OffendedVoterModel.Foundations.Probability.massOf
      simp only [PMF.pure_apply]
      by_cases hmem : s.adoptOne e ∈ adoptionSet s
      · rw [Finset.sum_eq_single (s.adoptOne e)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro b hb
          have hne' : b ≠ s.adoptOne e := fun h => hmem (h ▸ hb)
          simp [hne']
    have h1 : OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.adoptZero e)) (adoptionSet s) ≤ 1 := by
      unfold OffendedVoterModel.Foundations.Probability.massOf
      simp only [PMF.pure_apply]
      by_cases hmem : s.adoptZero e ∈ adoptionSet s
      · rw [Finset.sum_eq_single (s.adoptZero e)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro b hb
          have hne' : b ≠ s.adoptZero e := fun h => hmem (h ▸ hb)
          simp [hne']
    have h2 : OffendedVoterModel.Foundations.Probability.massOf (PMF.pure (s.deleteEdge e)) (adoptionSet s) = 0 := by
      have hnot : s.deleteEdge e ∉ adoptionSet s := by
        intro hmem
        simp only [adoptionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨e', _, hEq | hEq⟩ := hmem
        · have hedge : (s.deleteEdge e).edges = (s.adoptOne e').edges :=
            congrArg State.edges hEq
          have hed : e ∈ s.edges := (Finset.mem_filter.mp he).1
          have hcard := congrArg Finset.card hedge
          rw [State.edges_card_deleteEdge s hed] at hcard
          simp only [State.adoptOne] at hcard
          have hpos : 0 < s.edges.card := Finset.card_pos.mpr ⟨e, hed⟩
          omega
        · have hedge : (s.deleteEdge e).edges = (s.adoptZero e').edges :=
            congrArg State.edges hEq
          have hed : e ∈ s.edges := (Finset.mem_filter.mp he).1
          have hcard := congrArg Finset.card hedge
          rw [State.edges_card_deleteEdge s hed] at hcard
          simp only [State.adoptZero] at hcard
          have hpos : 0 < s.edges.card := Finset.card_pos.mpr ⟨e, hed⟩
          omega
      unfold OffendedVoterModel.Foundations.Probability.massOf
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne' : b ≠ s.deleteEdge e := fun h => hnot (h ▸ hb)
      simp [PMF.pure_apply, hne']
    rw [outcomePMF_zero, outcomePMF_one, h2, mul_zero, add_zero]
    nlinarith
  · rw [dite_eq_right hne]
    have hnot : s ∉ adoptionSet s := by
      simp [adoptionSet, Finset.not_nonempty_iff_eq_empty.mp hne]
    have hzero : OffendedVoterModel.Foundations.Probability.massOf (PMF.pure s) (adoptionSet s) = 0 := by
      unfold OffendedVoterModel.Foundations.Probability.massOf
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne' : b ≠ s := fun h => hnot (h ▸ hb)
      simp [PMF.pure_apply, hne']
    rw [hzero]
    exact hq0

/-- **The `φφᵀ` increment vanishes off the adoption outcomes.** -/
theorem phiMatrix_eq_of_not_mem_adoptionSet {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) (hnot : t ∉ adoptionSet s) :
    phiMatrix t = phiMatrix s := by
  rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, he, rfl | rfl | rfl⟩
  · rfl
  · exfalso
    apply hnot
    simp only [adoptionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e, he, Or.inl rfl⟩
  · exfalso
    apply hnot
    simp only [adoptionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e, he, Or.inr rfl⟩
  · rfl

private lemma norm_expectMatrix_le_sum {α : Type*} [Fintype α] {N : ℕ} (μ : PMF α)
    (f : α → Matrix (Fin N) (Fin N) ℝ) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix μ f‖ ≤ ∑ a : α, (μ a).toReal * ‖f a‖ := by
  have heq : OffendedVoterModel.Foundations.Probability.expectMatrix μ f = ∑ a : α, (μ a).toReal • f a := by
    ext i j
    simp [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect, Matrix.sum_apply]
  rw [heq]
  calc
    ‖∑ a : α, (μ a).toReal • f a‖
        ≤ ∑ a : α, ‖(μ a).toReal • f a‖ := norm_sum_le _ _
    _ = ∑ a : α, (μ a).toReal * ‖f a‖ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]

private lemma expectMatrix_const_smul_q {α : Type*} [Fintype α] {N : ℕ} (μ : PMF α) (c : ℝ)
    (f : α → Matrix (Fin N) (Fin N) ℝ) :
    OffendedVoterModel.Foundations.Probability.expectMatrix μ (fun a => c • f a) =
      c • OffendedVoterModel.Foundations.Probability.expectMatrix μ f := by
  ext i j
  simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, OffendedVoterModel.Foundations.Probability.expect,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

private lemma norm_expectMatrix_phiMatrix_sub_le {N : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s : State N) (hs : ¬ bootstrapStop q ε η γ γt N s) :
    0 ≤ γt ∧
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => phiMatrix t - phiMatrix s)‖ ≤
      q * (64 * (1 + γt) / (η * (1 - η))) := by
  have hNpos : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNrpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hηprod : 0 < η * (1 - η) := mul_pos hη0 (sub_pos.mpr hη1)
  have hnotSparse : ¬ Sparse N ε s := fun h => hs (Or.inr (Or.inl h))
  have hnotNB : ¬ NearBoundary N η s := fun h => hs (Or.inr (Or.inr (Or.inl h)))
  have hg : GoodGraph N γ γt s := by
    by_contra hng
    exact hs (Or.inr (Or.inr (Or.inr hng)))
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hedge_ge : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hnotSparse
  have hp_pos : 0 < edgeDensity N s := by
    unfold edgeDensity
    exact div_pos (lt_of_lt_of_le (mul_pos hε0 hCpos) hedge_ge) hCpos
  have hp_nonneg : 0 ≤ edgeDensity N s := hp_pos.le
  have hγt0 : 0 ≤ γt := by
    have hb := le_trans (abs_nonneg _) (hg.degree_bound ⟨0, hNpos⟩)
    nlinarith [mul_pos hp_pos hNrpos]
  refine ⟨hγt0, ?_⟩
  have hd_ge : (s.discordantEdges.card : ℝ) ≥
      edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
    discCard_ge_of_goodGraph_not_nearBoundary hg hnotNB hη0.le hγ0 hγ hN hNbig
  have hd_pos : 0 < (s.discordantEdges.card : ℝ) := by
    have hpos : 0 < edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by
      have : edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 =
          edgeDensity N s * (N : ℝ) ^ 2 * (η * (1 - η)) / 4 := by ring
      rw [this]
      positivity
    linarith
  have hne : s.discordantEdges.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp] at hd_pos
    simp at hd_pos
  have hpN2d : edgeDensity N s * (N : ℝ) ^ 2 / (s.discordantEdges.card : ℝ) ≤
      4 / (η * (1 - η)) := by
    rw [div_le_div_iff₀ hd_pos hηprod]
    linarith
  have hpNd : edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ) ≤
      4 / (η * (1 - η)) := by
    have hle : edgeDensity N s * (N : ℝ) ≤ edgeDensity N s * (N : ℝ) ^ 2 := by
      calc
        edgeDensity N s * (N : ℝ) = edgeDensity N s * (N : ℝ) * 1 := by ring
        _ ≤ edgeDensity N s * (N : ℝ) * (N : ℝ) := by gcongr
        _ = edgeDensity N s * (N : ℝ) ^ 2 := by ring
    exact (div_le_div_of_nonneg_right hle hd_pos.le).trans hpN2d
  rw [expect_stepPMF_phiMatrix_contraction q hq0 hq1 s hne hNpos]
  have hphi : ‖phiMatrix s‖ ≤ 4 * (N : ℝ) := norm_phiMatrix_le s hNpos
  have hdeltaL :
      ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ ≤
        (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) :=
    norm_deltaL_le hNpos hg hp_nonneg
  have hquad :
      ‖piPerp N * Matrix.diagonal (discDeg s) * piPerp N‖ ≤
        4 * (1 + γt) * edgeDensity N s * (N : ℝ) :=
    norm_piPerp_diagonal_discDeg_piPerp_le hNpos hg hp_nonneg hγt0
  have hinvN : 1 / (N : ℝ) ≤ η * (1 - η) := by
    rw [div_le_iff₀ hNrpos]
    have := (div_le_iff₀ hηprod).mp hNbig
    linarith
  have hcoeff_sum : γ + γt + 1 / (N : ℝ) ≤ 1 + γt := by
    have hhalf : η * (1 - η) ≤ 1 / 4 := by nlinarith [sq_nonneg (η - 1 / 2)]
    linarith
  have hterm1 :
      ‖-((q * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ)) • phiMatrix s)‖ ≤
        q * (16 * (1 + γt) / (η * (1 - η))) := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      q * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ) * ‖phiMatrix s‖
          ≤ q * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ) * (4 * (N : ℝ)) := by
            gcongr
      _ = q * 4 * (edgeDensity N s * (N : ℝ) ^ 2 / (s.discordantEdges.card : ℝ)) := by ring
      _ ≤ q * 4 * (4 / (η * (1 - η))) := by gcongr
      _ = q * (16 / (η * (1 - η))) := by ring
      _ ≤ q * (16 * (1 + γt) / (η * (1 - η))) := by
            have h2 : 16 / (η * (1 - η)) ≤ 16 * (1 + γt) / (η * (1 - η)) := by
              gcongr
              linarith
            exact mul_le_mul_of_nonneg_left h2 hq0
  have hterm2 :
      ‖(q / (2 * (s.discordantEdges.card : ℝ))) •
        (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
          phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s))‖ ≤
        q * (16 * (1 + γt) / (η * (1 - η))) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcomm :
        ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
          phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ ≤
          8 * (1 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by
      calc
        ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
            phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖
            ≤ ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s‖ +
              ‖phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ :=
              norm_add_le _ _
        _ ≤ ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ * ‖phiMatrix s‖ +
            ‖phiMatrix s‖ * ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ ≤ ((γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ)) * (4 * (N : ℝ)) +
            (4 * (N : ℝ)) * ((γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ)) := by
              gcongr
        _ = 8 * (γ + γt + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) ^ 2 := by ring
        _ ≤ 8 * (1 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by gcongr
    calc
      q / (2 * (s.discordantEdges.card : ℝ)) *
          ‖OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
            phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s)‖
          ≤ q / (2 * (s.discordantEdges.card : ℝ)) *
              (8 * (1 + γt) * edgeDensity N s * (N : ℝ) ^ 2) := by gcongr
      _ = q * 4 * (1 + γt) * (edgeDensity N s * (N : ℝ) ^ 2 / (s.discordantEdges.card : ℝ)) := by
            ring
      _ ≤ q * 4 * (1 + γt) * (4 / (η * (1 - η))) := by gcongr
      _ = q * (16 * (1 + γt) / (η * (1 - η))) := by ring
  have hterm3 :
      ‖((2 * q) / (s.discordantEdges.card : ℝ)) •
        (piPerp N * Matrix.diagonal (discDeg s) * piPerp N)‖ ≤
        q * (32 * (1 + γt) / (η * (1 - η))) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      2 * q / (s.discordantEdges.card : ℝ) *
          ‖piPerp N * Matrix.diagonal (discDeg s) * piPerp N‖
          ≤ 2 * q / (s.discordantEdges.card : ℝ) *
              (4 * (1 + γt) * edgeDensity N s * (N : ℝ)) := by gcongr
      _ = q * 8 * (1 + γt) * (edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ)) := by
            ring
      _ ≤ q * 8 * (1 + γt) * (4 / (η * (1 - η))) := by gcongr
      _ = q * (32 * (1 + γt) / (η * (1 - η))) := by ring
  calc
    ‖-((q * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ)) • phiMatrix s)
        - (q / (2 * (s.discordantEdges.card : ℝ))) •
            (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
              phiMatrix s * OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s))
        + ((2 * q) / (s.discordantEdges.card : ℝ)) •
            (piPerp N * Matrix.diagonal (discDeg s) * piPerp N)‖
        ≤ ‖-((q * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ)) • phiMatrix s)
            - (q / (2 * (s.discordantEdges.card : ℝ))) •
                (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
                  phiMatrix s *
                    OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s))‖ +
          ‖((2 * q) / (s.discordantEdges.card : ℝ)) •
            (piPerp N * Matrix.diagonal (discDeg s) * piPerp N)‖ := norm_add_le _ _
    _ ≤ (‖-((q * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ)) • phiMatrix s)‖ +
          ‖(q / (2 * (s.discordantEdges.card : ℝ))) •
            (OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) * phiMatrix s +
              phiMatrix s *
                OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s))‖) +
        ‖((2 * q) / (s.discordantEdges.card : ℝ)) •
          (piPerp N * Matrix.diagonal (discDeg s) * piPerp N)‖ := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ (q * (16 * (1 + γt) / (η * (1 - η))) + q * (16 * (1 + γt) / (η * (1 - η)))) +
        q * (32 * (1 + γt) / (η * (1 - η))) := by gcongr
    _ = q * (64 * (1 + γt) / (η * (1 - η))) := by ring

/-- **Sharpened conditional second moment of the `φφᵀ` martingale.** The factor `q` comes
from the adoption probability; the deletion outcomes contribute nothing. -/
theorem norm_expectMatrix_phiMartingale_sq_le_q {N : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s : State N) (hs : ¬ bootstrapStop q ε η γ γt N s) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t)‖ ≤
      q * (65536 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hηprod : 0 < η * (1 - η) := mul_pos hη0 (sub_pos.mpr hη1)
  have hηle1 : η * (1 - η) ≤ 1 := by nlinarith
  obtain ⟨hγt0, hDmean⟩ :=
    norm_expectMatrix_phiMatrix_sub_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig s hs
  set Dmean : Matrix (Fin N) (Fin N) ℝ :=
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => phiMatrix t - phiMatrix s)
  set C : ℝ := 64 * (1 + γt) / (η * (1 - η))
  have hC0 : 0 ≤ C := by positivity
  -- Now bound the second moment using adoptionSet
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
    linarith
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsum_delta :
      ∑ t : State N, ((stepPMF q hq0 hq1 s t).toReal) * ‖phiMatrix t - phiMatrix s‖ ^ 2 ≤
        q * (1024 * (N : ℝ)) := by
    have hsplit :
        ∑ t : State N, ((stepPMF q hq0 hq1 s t).toReal) * ‖phiMatrix t - phiMatrix s‖ ^ 2 ≤
          ∑ t ∈ adoptionSet s, ((stepPMF q hq0 hq1 s t).toReal) * (1024 * (N : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => t ∈ adoptionSet s)]
      have hzero :
          ∑ t ∈ Finset.univ.filter (fun t => t ∉ adoptionSet s),
            ((stepPMF q hq0 hq1 s t).toReal) * ‖phiMatrix t - phiMatrix s‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hnot : t ∉ adoptionSet s := (Finset.mem_filter.mp ht).2
        by_cases hsup : t ∈ (stepPMF q hq0 hq1 s).support
        · rw [phiMatrix_eq_of_not_mem_adoptionSet q hq0 hq1 hsup hnot, sub_self, norm_zero]
          simp
        · rw [PMF.mem_support_iff, not_not] at hsup
          rw [hsup]
          simp
      rw [hzero, add_zero]
      have hfilt : Finset.univ.filter (fun t => t ∈ adoptionSet s) = adoptionSet s := by
        ext t; simp
      rw [hfilt]
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases hsup : t ∈ (stepPMF q hq0 hq1 s).support
      · have hdiff : ‖phiMatrix t - phiMatrix s‖ ≤ 32 * Real.sqrt (N : ℝ) := by
          have h1 := norm_phiMatrix_diff_le q hq0 hq1 s t hsup
          linarith
        have hsq : ‖phiMatrix t - phiMatrix s‖ ^ 2 ≤ 1024 * (N : ℝ) := by
          calc
            ‖phiMatrix t - phiMatrix s‖ ^ 2 ≤ (32 * Real.sqrt (N : ℝ)) ^ 2 := by gcongr
            _ = 1024 * Real.sqrt (N : ℝ) ^ 2 := by ring
            _ = 1024 * (N : ℝ) := by rw [hsqN]
        exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      · rw [PMF.mem_support_iff, not_not] at hsup
        rw [hsup]
        simp
    calc
      ∑ t : State N, ((stepPMF q hq0 hq1 s t).toReal) * ‖phiMatrix t - phiMatrix s‖ ^ 2
          ≤ ∑ t ∈ adoptionSet s, ((stepPMF q hq0 hq1 s t).toReal) * (1024 * (N : ℝ)) := hsplit
      _ = OffendedVoterModel.Foundations.Probability.massOf (stepPMF q hq0 hq1 s) (adoptionSet s) * (1024 * (N : ℝ)) := by
            rw [← Finset.sum_mul, OffendedVoterModel.Foundations.Probability.massOf]
      _ ≤ q * (1024 * (N : ℝ)) := by
            gcongr
            exact massOf_adoptionSet_le q hq0 hq1 s
  have hsum_one : ∑ t : State N, (stepPMF q hq0 hq1 s t).toReal = 1 := by
    simpa [OffendedVoterModel.Foundations.Probability.massOf] using OffendedVoterModel.Foundations.Probability.massOf_univ (stepPMF q hq0 hq1 s)
  have hmain :
      ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
        (fun t => phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t)‖ ≤
        2 * (q * (1024 * (N : ℝ))) + 2 * (q * C) ^ 2 := by
    calc
      ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
          (fun t => phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t)‖
          ≤ ∑ t : State N, (stepPMF q hq0 hq1 s t).toReal *
              ‖phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t‖ :=
            norm_expectMatrix_le_sum _ _
      _ ≤ ∑ t : State N, (stepPMF q hq0 hq1 s t).toReal *
            (2 * ‖phiMatrix t - phiMatrix s‖ ^ 2 + 2 * ‖Dmean‖ ^ 2) := by
            refine Finset.sum_le_sum fun t _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have h1 : ‖phiMartingale q hq0 hq1 s t * phiMartingale q hq0 hq1 s t‖ ≤
                ‖phiMartingale q hq0 hq1 s t‖ ^ 2 := by
              rw [sq]
              exact Matrix.l2_opNorm_mul _ _
            have h2 : ‖phiMartingale q hq0 hq1 s t‖ ≤
                ‖phiMatrix t - phiMatrix s‖ + ‖Dmean‖ := by
              unfold phiMartingale
              exact norm_sub_le _ _
            nlinarith [norm_nonneg (phiMartingale q hq0 hq1 s t),
              norm_nonneg (phiMatrix t - phiMatrix s), norm_nonneg Dmean,
              sq_nonneg (‖phiMatrix t - phiMatrix s‖ - ‖Dmean‖)]
      _ = 2 * (∑ t : State N, (stepPMF q hq0 hq1 s t).toReal * ‖phiMatrix t - phiMatrix s‖ ^ 2) +
          2 * ‖Dmean‖ ^ 2 * (∑ t : State N, (stepPMF q hq0 hq1 s t).toReal) := by
            have hrew : ∀ t : State N,
                (stepPMF q hq0 hq1 s t).toReal *
                  (2 * ‖phiMatrix t - phiMatrix s‖ ^ 2 + 2 * ‖Dmean‖ ^ 2) =
                2 * ((stepPMF q hq0 hq1 s t).toReal * ‖phiMatrix t - phiMatrix s‖ ^ 2) +
                (stepPMF q hq0 hq1 s t).toReal * (2 * ‖Dmean‖ ^ 2) := fun t => by ring
            simp_rw [hrew]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              mul_comm (∑ t : State N, (stepPMF q hq0 hq1 s t).toReal)]
      _ = 2 * (∑ t : State N, (stepPMF q hq0 hq1 s t).toReal * ‖phiMatrix t - phiMatrix s‖ ^ 2) +
          2 * ‖Dmean‖ ^ 2 := by rw [hsum_one, mul_one]
      _ ≤ 2 * (q * (1024 * (N : ℝ))) + 2 * (q * C) ^ 2 := by
            gcongr
  refine hmain.trans ?_
  have hqsq : q ^ 2 ≤ q := by nlinarith
  have h1g : (1 : ℝ) ≤ (1 + γt) ^ 2 := by nlinarith
  have hηsq : (η * (1 - η)) ^ 2 ≤ 1 := by nlinarith
  have hinv_ηsq : 1 ≤ 1 / (η * (1 - η)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hηprod)]
    linarith
  have htermA : 2 * (q * (1024 * (N : ℝ))) ≤
      q * (2048 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by
    have hfactor : 1 ≤ (1 + γt) ^ 2 / (η * (1 - η)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hηprod)]
      nlinarith
    calc
      2 * (q * (1024 * (N : ℝ))) = q * (2048 * (N : ℝ)) * 1 := by ring
      _ ≤ q * (2048 * (N : ℝ)) * ((1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by gcongr
      _ = q * (2048 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by ring
  have htermB : 2 * (q * C) ^ 2 ≤
      q * (8192 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by
    calc
      2 * (q * C) ^ 2 = q ^ 2 * (8192 * 1 * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by
        simp only [C, mul_pow, div_pow]; ring
      _ ≤ q * (8192 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by
        gcongr
  calc
    2 * (q * (1024 * (N : ℝ))) + 2 * (q * C) ^ 2
        ≤ q * (2048 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) +
          q * (8192 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := add_le_add htermA htermB
    _ = q * (10240 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by ring
    _ ≤ q * (65536 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2) := by gcongr; norm_num

/-- **Path-level sharpened `V_φφ`.** With `c = (1−q)/(2qN)` this is
`4096 (1−q)^2 L (1+γt)^2 / (q N (η(1−η))^2) = O((1−q)^2 L/(qN))`. -/
theorem norm_sum_scaled_phiMartingale_sq_le_q {N : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 0) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (ω : Fin (L + 1) → State N)
    (hact : ∀ n : Fin L, ¬ bootstrapStop q ε η γ γt N (ω n.castSucc)) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
      (fun t' =>
        (((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 (ω n.castSucc) t') *
        (((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 (ω n.castSucc) t'))‖ ≤
      (L : ℝ) * ((1 - q) / (2 * q * (N : ℝ))) ^ 2 *
        (q * (65536 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2)) := by
  let _ := hq
  set c : ℝ := (1 - q) / (2 * q * (N : ℝ))
  calc
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
        (fun t' =>
          (c • phiMartingale q hq0 hq1 (ω n.castSucc) t') *
          (c • phiMartingale q hq0 hq1 (ω n.castSucc) t'))‖
      ≤ ∑ n : Fin L,
          ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
            (fun t' =>
              (c • phiMartingale q hq0 hq1 (ω n.castSucc) t') *
              (c • phiMartingale q hq0 hq1 (ω n.castSucc) t'))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n : Fin L,
          c ^ 2 * (q * (65536 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hmul :
            (fun t' =>
              (c • phiMartingale q hq0 hq1 (ω n.castSucc) t') *
              (c • phiMartingale q hq0 hq1 (ω n.castSucc) t')) =
            (fun t' =>
              (c * c) • (phiMartingale q hq0 hq1 (ω n.castSucc) t' *
                phiMartingale q hq0 hq1 (ω n.castSucc) t')) := by
          funext t'
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hmul, expectMatrix_const_smul_q, norm_smul, Real.norm_eq_abs, abs_mul_self, ← sq]
        exact mul_le_mul_of_nonneg_left
          (norm_expectMatrix_phiMartingale_sq_le_q hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig
            (ω n.castSucc) (hact n))
          (sq_nonneg c)
    _ = (L : ℝ) * c ^ 2 * (q * (65536 * (N : ℝ) * (1 + γt) ^ 2 / (η * (1 - η)) ^ 2)) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end OffendedVoterModel.Proof
