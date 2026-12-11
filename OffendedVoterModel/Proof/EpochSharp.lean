module

public import OffendedVoterModel.Proof.EpochStopped

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-- The discordant row sum is at most the number of discordant edges. -/
theorem discRowSum_le_discCard {N : ℕ} (s : State N) (v : Fin N) :
    discRowSum s v ≤ (s.discordantEdges.card : ℝ) := by
  have hsum : discRowSum s v =
      ((Finset.univ.filter (fun j : Fin N => s(v, j) ∈ s.discordantEdges)).card : ℝ) := by
    unfold discRowSum discAdjMatrix
    simp [Finset.sum_boole]
  rw [hsum]
  exact_mod_cast Finset.card_le_card_of_injOn (fun j : Fin N => s(v, j))
    (fun j hj => (Finset.mem_filter.mp hj).2)
    (fun j₁ _ j₂ _ h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)

/-- Along one supported voter step the degree changes by at most one. -/
theorem abs_degree_sub_le_one {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (ht : t ∈ (stepPMF q hq0 hq1 s).support) (v : Fin N) :
    |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)| ≤ 1 := by
  rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, he, rfl | rfl | rfl⟩
  · simp
  · have h : (s.adoptOne e).toSimpleGraph.degree v = s.toSimpleGraph.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
    rw [h]; simp
  · have h : (s.adoptZero e).toSimpleGraph.degree v = s.toSimpleGraph.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
    rw [h]; simp
  · have hsub : (s.deleteEdge e).toSimpleGraph.neighborFinset v ⊆
        s.toSimpleGraph.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact (Finset.mem_erase.mp hw).2
    have hsdiff_le :
        (s.toSimpleGraph.neighborFinset v \
          (s.deleteEdge e).toSimpleGraph.neighborFinset v).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      have h1 : s(v, w₁) = e := by
        by_contra hne
        exact hw₁.2 (Finset.mem_erase.mpr ⟨hne, hw₁.1⟩)
      have h2 : s(v, w₂) = e := by
        by_contra hne
        exact hw₂.2 (Finset.mem_erase.mpr ⟨hne, hw₂.1⟩)
      have h12 : s(v, w₁) = s(v, w₂) := h1.trans h2.symm
      rw [Sym2.eq_iff] at h12
      rcases h12 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hle1 : (s.deleteEdge e).toSimpleGraph.degree v ≤ s.toSimpleGraph.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    have hle2 : s.toSimpleGraph.degree v ≤ (s.deleteEdge e).toSimpleGraph.degree v + 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have hle1' : ((s.deleteEdge e).toSimpleGraph.degree v : ℝ) ≤ (s.toSimpleGraph.degree v : ℝ) := by
      exact_mod_cast hle1
    have hle2' : (s.toSimpleGraph.degree v : ℝ) ≤ ((s.deleteEdge e).toSimpleGraph.degree v : ℝ) + 1 := by
      exact_mod_cast hle2
    rw [abs_le]
    constructor <;> linarith

/-- Along one supported voter step the adjacency matrix changes by at most two in
operator norm (it changes by at most one edge). -/
theorem norm_adjMatrix_sub_le_two {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖adjMatrix t - adjMatrix s‖ ≤ 2 := by
  rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, he, rfl | rfl | rfl⟩
  · simp
  · have h : adjMatrix (s.adoptOne e) = adjMatrix s := rfl
    rw [h, sub_self, norm_zero]; norm_num
  · have h : adjMatrix (s.adoptZero e) = adjMatrix s := rfl
    rw [h, sub_self, norm_zero]; norm_num
  · refine (l2_opNorm_le_sum_abs (adjMatrix (s.deleteEdge e) - adjMatrix s)).trans ?_
    have hentry : ∀ i j : Fin N,
        |(adjMatrix (s.deleteEdge e) - adjMatrix s) i j| ≤
          if s(i, j) = e then (1 : ℝ) else 0 := by
      intro i j
      simp only [Matrix.sub_apply, adjMatrix, State.deleteEdge]
      by_cases hij : s(i, j) = e
      · simp only [hij, ite_true, Finset.notMem_erase, ite_false]
        split_ifs <;> norm_num
      · simp [hij, Finset.mem_erase]
    calc ∑ i : Fin N, ∑ j : Fin N, |(adjMatrix (s.deleteEdge e) - adjMatrix s) i j|
        ≤ ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ ≤ 2 := by
          induction e using Sym2.ind with
          | _ a b =>
            calc ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = s(a, b) then (1 : ℝ) else 0)
                ≤ ∑ i : Fin N, ∑ j : Fin N,
                    ((if i = a ∧ j = b then (1 : ℝ) else 0) +
                      (if i = b ∧ j = a then (1 : ℝ) else 0)) := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                  simp only [Sym2.eq_iff]
                  split_ifs <;> first | linarith | tauto
              _ = (∑ i : Fin N, ∑ j : Fin N, (if i = a ∧ j = b then (1 : ℝ) else 0)) +
                  (∑ i : Fin N, ∑ j : Fin N, (if i = b ∧ j = a then (1 : ℝ) else 0)) := by
                  simp [Finset.sum_add_distrib]
              _ = 2 := by
                  simp [ite_and]
                  norm_num

/-- Along one supported voter step the density changes by at most `1 / C(N,2)`. -/
theorem abs_edgeDensity_sub_le' {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (ht : t ∈ (stepPMF q hq0 hq1 s).support) (hN : 2 ≤ N) :
    |edgeDensity N t - edgeDensity N s| ≤ 1 / (Nat.choose N 2 : ℝ) :=
  abs_edgeDensity_sub_le q hq0 hq1 s ht hN

set_option maxHeartbeats 4000000 in
/-- **Sharp jump bound for the degree increment.** Using the one-step degree and density
differences and `discRowSum ≤ |D|`, the jump is at most `4` (the paper's `R = 1` after
normalization). -/
theorem norm_incDegH_le_sharp {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N) (v : Fin N)
    {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incDegH q v s t‖ ≤ 4 := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hd1 : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  obtain ⟨hc0, hc1⟩ := deletionCoef_bounds q hq0 hq1 s hne
  set c : ℝ := (1 - q) / (s.discordantEdges.card : ℝ) with hcdef
  have hc0' : 0 ≤ c := by rw [hcdef]; exact hc0
  have hdeg : |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)| ≤ 1 :=
    abs_degree_sub_le_one q hq0 hq1 s t ht v
  have hdp := abs_edgeDensity_sub_le q hq0 hq1 s ht hN
  have hrow : discRowSum s v ≤ (s.discordantEdges.card : ℝ) := discRowSum_le_discCard s v
  have hrow0 : 0 ≤ discRowSum s v := (discRowSum_bounds s v).1
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hstep : ((N : ℝ) - 1) * |edgeDensity N t - edgeDensity N s| ≤ 1 := by
    have hle : ((N : ℝ) - 1) * (1 / (Nat.choose N 2 : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hC]
      nlinarith [hN2, hNposR.le]
    nlinarith [hdp, hle, hN1]
  have hratio : ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ) ≤ 1 := by
    rw [div_le_one hC]
    nlinarith [hCN, hN2]
  have hcrow : c * discRowSum s v ≤ 1 - q := by
    rw [hcdef]
    have h := mul_le_mul_of_nonneg_left hrow (div_nonneg (sub_nonneg.mpr hq1) hd.le)
    rwa [div_mul_cancel₀ _ (ne_of_gt hd)] at h
  have hcz : c * (((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)) =
      (1 - q) * (((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)) := by
    rw [hcdef]; field_simp
  have hz0 : 0 ≤ c * (((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)) := by
    rw [hcz]; positivity
  have hdrift : |c * (discRowSum s v -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1))| ≤ 2 := by
    have hsplit : |discRowSum s v -
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)| ≤
        |discRowSum s v| + |((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)| := by
      have h := abs_add_le (discRowSum s v)
        (-(((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)))
      simpa [sub_eq_add_neg] using h
    have hcz' : c * |((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)| ≤ 1 - q := by
      have hnn : 0 ≤ ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1) := by positivity
      rw [abs_of_nonneg hnn, hcz]
      have h1 : (0:ℝ) ≤ 1 - q := sub_nonneg.mpr hq1
      nlinarith [h1, hratio]
    rw [abs_mul, abs_of_nonneg hc0']
    have hmul := mul_le_mul_of_nonneg_left hsplit hc0'
    have h1 : c * |discRowSum s v| ≤ 1 - q := by
      rw [abs_of_nonneg hrow0]; exact hcrow
    nlinarith [hmul, h1, hcz', hq0, hq1]
  have hnorm : ‖incDegH q v s t‖ ≤ |incDegH q v s t 0 0| := by
    simpa only [incDegH, scalarMatrix] using norm_scalarMatrix_le
      ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
        - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)
        + c * (discRowSum s v -
            (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)))
  refine hnorm.trans ?_
  have hmain : |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
      - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)| ≤ 2 := by
    calc |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
          - (((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s))|
        ≤ |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)|
          + |((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)| := abs_sub _ _
      _ ≤ 1 + 1 := by
          rw [abs_mul, abs_of_nonneg hN1]
          linarith [hdeg, hstep]
      _ = 2 := by norm_num
  have hxdef : incDegH q v s t 0 0 =
      ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
        - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s))
      + c * (discRowSum s v -
          (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)) := by
    rw [hcdef]; simp [incDegH, scalarMatrix]
  rw [hxdef]
  calc |_ + c * _| ≤ _ + _ := abs_add_le _ _
    _ ≤ 2 + 2 := by linarith [hmain, hdrift]
    _ = 4 := by norm_num

set_option maxHeartbeats 4000000 in
/-- **Sharp jump bound for the centered-adjacency increment.** Using the one-step adjacency
and density differences and the gated `A`-drift bound, the jump is at most `8` (the
paper's `R = 2` after normalization). -/
theorem norm_incA_le_sharp {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε η γ γt : ℝ} (s : State N) (hs : ¬ bootstrapStop q ε η γ γt N s) (hN : 2 ≤ N)
    {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incA q s t‖ ≤ 8 := by
  have hne := discordantEdges_nonempty_of_not_bootstrapStop hs
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  obtain ⟨hc0, hc1⟩ := deletionCoef_bounds q hq0 hq1 s hne
  set c : ℝ := (1 - q) / (s.discordantEdges.card : ℝ) with hcdef
  have hc0' : 0 ≤ c := by rw [hcdef]; exact hc0
  have hdiff : ‖adjMatrix t - adjMatrix s‖ ≤ 2 := norm_adjMatrix_sub_le_two q hq0 hq1 s t ht
  have hdp := abs_edgeDensity_sub_le q hq0 hq1 s ht hN
  have hvar : ‖(edgeDensity N t - edgeDensity N s) • onesMatrix N‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hJ : ‖onesMatrix N‖ ≤ (N : ℝ) := l2_opNorm_onesMatrix_le
    have hNC : (N : ℝ) / (Nat.choose N 2 : ℝ) ≤ 2 := by
      rw [hCN]
      have hden : (0:ℝ) < (N:ℝ) * ((N:ℝ) - 1) / 2 := by
        have : (0:ℝ) < (N:ℝ) - 1 := by linarith
        positivity
      rw [div_le_iff₀ hden]
      nlinarith [hN2, hNposR.le]
    have hprod : |edgeDensity N t - edgeDensity N s| * ‖onesMatrix N‖ ≤
        (1 / (Nat.choose N 2 : ℝ)) * (N : ℝ) :=
      mul_le_mul hdp hJ (norm_nonneg _) (by positivity)
    calc |edgeDensity N t - edgeDensity N s| * ‖onesMatrix N‖
        ≤ (1 / (Nat.choose N 2 : ℝ)) * (N : ℝ) := hprod
      _ = (N : ℝ) / (Nat.choose N 2 : ℝ) := by ring
      _ ≤ 2 := hNC
  have hdrift : ‖c • (discAdjMatrix s -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)‖ ≤ 4 := by
    rw [hcdef]
    exact norm_gatedDriftA_step_le q hq0 hq1 hs hN
  have hdecomp : incA q s t = (adjMatrix t - adjMatrix s) -
      (edgeDensity N t - edgeDensity N s) • onesMatrix N +
      c • (discAdjMatrix s - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N) := by
    rw [hcdef]; rfl
  rw [hdecomp]
  calc ‖(adjMatrix t - adjMatrix s) - (edgeDensity N t - edgeDensity N s) • onesMatrix N
        + c • (discAdjMatrix s - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)‖
      ≤ ‖(adjMatrix t - adjMatrix s) - (edgeDensity N t - edgeDensity N s) • onesMatrix N‖
        + ‖c • (discAdjMatrix s - ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)‖ :=
        norm_add_le _ _
    _ ≤ (‖adjMatrix t - adjMatrix s‖ + ‖(edgeDensity N t - edgeDensity N s) • onesMatrix N‖) + 4 := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ (2 + 2) + 4 := by gcongr
    _ = 8 := by norm_num

/-- The degree increment with the sharp jump bound `4`. -/
noncomputable def witnessDegHSharp {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (v : Fin N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 :=
  witnessDegH v 4 (by norm_num)
    (fun s t' hs ht' => norm_incDegH_le_sharp q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN v ht')

/-- Freedman tail for the degree increment with `R = 4`. -/
theorem mass_eventDegH_le_sharp {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N)
    (v : Fin N) (L : ℕ) (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * 4 ^ 2 + 4 * t / 3))) := by
  exact mass_eventDegH_le (N := N) hF v L s0 (RD := 4) (by norm_num)
    (fun s t' hs ht' => norm_incDegH_le_sharp q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN v ht') ht

/-- The centered-adjacency increment with the sharp jump bound `8`. -/
noncomputable def witnessASharp {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 N :=
  witnessA 8 (by norm_num)
    (fun s t' hs ht' => norm_incA_le_sharp q hq0 hq1 s hs hN ht')

/-- Freedman tail for the centered-adjacency increment with `R = 8`. -/
theorem mass_eventA_le_sharp {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N)
    (L : ℕ) (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * 8 ^ 2 + 8 * t / 3))) := by
  exact mass_eventA_le (N := N) hF L s0 (RA := 8) (by norm_num)
    (fun s t' hs ht' => norm_incA_le_sharp q hq0 hq1 s hs hN ht') ht

set_option maxHeartbeats 4000000 in
/-- The degree increment has the sharp jump bound `2`. -/
theorem norm_incDegH_le_two {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N) (v : Fin N)
    {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incDegH q v s t‖ ≤ 2 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  obtain ⟨hc0, _⟩ := deletionCoef_bounds q hq0 hq1 s hne
  set c : ℝ := (1 - q) / (s.discordantEdges.card : ℝ) with hcdef
  have hc0' : 0 ≤ c := by rw [hcdef]; exact hc0
  have hrow : discRowSum s v ≤ (s.discordantEdges.card : ℝ) := discRowSum_le_discCard s v
  have hrow0 : 0 ≤ discRowSum s v := (discRowSum_bounds s v).1
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hratio : ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ) ≤ 1 := by
    rw [div_le_one hC]
    nlinarith [hCN, hN2]
  have hratio0 : 0 ≤ ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ) := div_nonneg hN1 hC.le
  have hcrow : c * discRowSum s v ≤ 1 - q := by
    rw [hcdef]
    have h := mul_le_mul_of_nonneg_left hrow (div_nonneg (sub_nonneg.mpr hq1) hd.le)
    rwa [div_mul_cancel₀ _ (ne_of_gt hd)] at h
  have hcz : c * (((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1)) =
      (1 - q) * (((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)) := by
    rw [hcdef]; field_simp
  have hdrift : |c * (discRowSum s v -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) * ((N : ℝ) - 1))| ≤ 1 := by
    rw [mul_sub, hcz, abs_le]
    have ha0 : 0 ≤ c * discRowSum s v := mul_nonneg hc0' hrow0
    have hb0 : 0 ≤ (1 - q) * (((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hq1) hratio0
    have hb1 : (1 - q) * (((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)) ≤ 1 - q := by
      nlinarith [hratio, sub_nonneg.mpr hq1]
    constructor <;> linarith
  have hmain : |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
      - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)| ≤ 1 := by
    rcases stepPMF_support q hq0 hq1 s ht with rfl | ⟨e, he, rfl | rfl | rfl⟩
    · simp
    · have hdeg : (s.adoptOne e).toSimpleGraph.degree v = s.toSimpleGraph.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
      have hden : edgeDensity N (s.adoptOne e) = edgeDensity N s := rfl
      rw [hdeg, hden]; simp
    · have hdeg : (s.adoptZero e).toSimpleGraph.degree v = s.toSimpleGraph.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
      have hden : edgeDensity N (s.adoptZero e) = edgeDensity N s := rfl
      rw [hdeg, hden]; simp
    · have hsub : (s.deleteEdge e).toSimpleGraph.neighborFinset v ⊆
          s.toSimpleGraph.neighborFinset v := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact (Finset.mem_erase.mp hw).2
      have hsdiff_le :
          (s.toSimpleGraph.neighborFinset v \
            (s.deleteEdge e).toSimpleGraph.neighborFinset v).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
        have h1 : s(v, w₁) = e := by
          by_contra hne
          exact hw₁.2 (Finset.mem_erase.mpr ⟨hne, hw₁.1⟩)
        have h2 : s(v, w₂) = e := by
          by_contra hne
          exact hw₂.2 (Finset.mem_erase.mpr ⟨hne, hw₂.1⟩)
        have h12 : s(v, w₁) = s(v, w₂) := h1.trans h2.symm
        rw [Sym2.eq_iff] at h12
        rcases h12 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hle1 : (s.deleteEdge e).toSimpleGraph.degree v ≤ s.toSimpleGraph.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      have hle2 : s.toSimpleGraph.degree v ≤ (s.deleteEdge e).toSimpleGraph.degree v + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hcard := Finset.card_sdiff_add_card_eq_card hsub
        omega
      have hle1' : ((s.deleteEdge e).toSimpleGraph.degree v : ℝ) ≤ (s.toSimpleGraph.degree v : ℝ) := by
        exact_mod_cast hle1
      have hle2' : (s.toSimpleGraph.degree v : ℝ) ≤ ((s.deleteEdge e).toSimpleGraph.degree v : ℝ) + 1 := by
        exact_mod_cast hle2
      have he_mem : e ∈ s.edges := (Finset.mem_filter.mp he).1
      have hcard_del : ((s.deleteEdge e).edges.card : ℝ) = (s.edges.card : ℝ) - 1 := by
        have hpos : 1 ≤ s.edges.card := Finset.one_le_card.mpr ⟨e, he_mem⟩
        have hnat : (s.deleteEdge e).edges.card + 1 = s.edges.card := by
          rw [State.edges_card_deleteEdge s he_mem]
          omega
        have hcast : ((s.deleteEdge e).edges.card : ℝ) + 1 = (s.edges.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hden_diff : edgeDensity N (s.deleteEdge e) - edgeDensity N s =
          -(1 / (Nat.choose N 2 : ℝ)) := by
        unfold edgeDensity
        rw [hcard_del]
        ring
      have hterm : -(((N : ℝ) - 1) * (edgeDensity N (s.deleteEdge e) - edgeDensity N s)) =
          ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ) := by
        rw [hden_diff]
        ring
      rw [abs_le]
      constructor <;> linarith
  have hnorm : ‖incDegH q v s t‖ ≤ |incDegH q v s t 0 0| := by
    simpa only [incDegH, scalarMatrix] using norm_scalarMatrix_le
      ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
        - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)
        + c * (discRowSum s v -
            (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)))
  refine hnorm.trans ?_
  have hxdef : incDegH q v s t 0 0 =
      ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
        - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s))
      + c * (discRowSum s v -
          (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)) := by
    rw [hcdef]; simp [incDegH, scalarMatrix]
  rw [hxdef]
  calc |_ + c * _| ≤ _ + _ := abs_add_le _ _
    _ ≤ 1 + 1 := by linarith [hmain, hdrift]
    _ = 2 := by norm_num

/-- The degree increment with the sharp jump bound `2`. -/
noncomputable def witnessDegHTwo {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (v : Fin N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 :=
  witnessDegH v 2 (by norm_num)
    (fun s t' hs ht' => norm_incDegH_le_two q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN v ht')

/-- Freedman tail for the degree increment with `R = 2`. -/
theorem mass_eventDegH_le_two {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N)
    (v : Fin N) (L : ℕ) (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) / (2 * ((L : ℝ) * 2 ^ 2 + 2 * t / 3))) := by
  exact mass_eventDegH_le (N := N) hF v L s0 (RD := 2) (by norm_num)
    (fun s t' hs ht' => norm_incDegH_le_two q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN v ht') ht

end OffendedVoterModel.Proof
