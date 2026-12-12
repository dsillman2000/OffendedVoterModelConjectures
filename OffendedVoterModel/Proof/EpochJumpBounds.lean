module

public import OffendedVoterModel.Proof.EpochFreedman

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-- Characterization of the support of one voter step. -/
theorem stepPMF_support {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    t = s ∨ ∃ e ∈ s.discordantEdges,
      t = s.adoptOne e ∨ t = s.adoptZero e ∨ t = s.deleteEdge e := by
  unfold stepPMF at ht
  by_cases hne : s.discordantEdges.Nonempty
  · rw [dite_eq_left hne] at ht
    rw [PMF.mem_support_bind_iff] at ht
    obtain ⟨e, he, ht⟩ := ht
    rw [PMF.mem_support_bind_iff] at ht
    obtain ⟨i, -, ht⟩ := ht
    rw [PMF.mem_support_pure_iff] at ht
    right
    refine ⟨e, ?_, ?_⟩
    · rwa [OffendedVoterModel.Foundations.Probability.mem_support_uniformOfFinset] at he
    · fin_cases i
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ht)
  · rw [dite_eq_right hne] at ht
    left
    simpa using ht

/-- Along one supported step the edge count changes by at most one. -/
theorem edges_card_support_bounds {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    t.edges.card ≤ s.edges.card ∧ s.edges.card ≤ t.edges.card + 1 := by
  rcases stepPMF_support q hq0 hq1 s ht with h | ⟨e, he, h | h | h⟩
  · subst h; omega
  · subst h; simp [State.adoptOne]
  · subst h; simp [State.adoptZero]
  · subst h
    have hed : e ∈ s.edges := (Finset.mem_filter.mp he).1
    rw [State.edges_card_deleteEdge s hed]
    omega

/-- Along one supported step the density changes by at most `1 / C(N,2)`. -/
theorem abs_edgeDensity_sub_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support)
    (hN : 2 ≤ N) :
    |edgeDensity N t - edgeDensity N s| ≤ 1 / (Nat.choose N 2 : ℝ) := by
  obtain ⟨h1, h2⟩ := edges_card_support_bounds q hq0 hq1 s ht
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  rw [edgeDensity_sub]
  rw [abs_div, abs_of_pos hC]
  apply div_le_div_of_nonneg_right _ hC.le
  have h1' : (t.edges.card : ℝ) ≤ (s.edges.card : ℝ) := by exact_mod_cast h1
  have h2' : (s.edges.card : ℝ) ≤ (t.edges.card : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- The all-ones matrix has spectral norm at most `N`. -/
theorem l2_opNorm_onesMatrix_le {N : ℕ} : ‖onesMatrix N‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius (onesMatrix N)).trans ?_
  rw [show (∑ i : Fin N, ∑ j : Fin N, (onesMatrix N i j) ^ 2) = (N : ℝ) ^ 2 by
    simp [onesMatrix, Matrix.of_apply, sq]]
  exact le_of_eq (Real.sqrt_sq (Nat.cast_nonneg N))

/-- A scalar matrix has spectral norm at most the absolute value of its entry. -/
theorem norm_scalarMatrix_le (x : ℝ) : ‖scalarMatrix x‖ ≤ |x| := by
  refine (l2_opNorm_le_frobenius (scalarMatrix x)).trans ?_
  rw [show (∑ i : Fin 1, ∑ j : Fin 1, (scalarMatrix x i j) ^ 2) = x ^ 2 by
    simp [scalarMatrix, sq]]
  exact le_of_eq (Real.sqrt_sq_eq_abs x)

/-- The discordant row sum is nonnegative and at most `N`. -/
theorem discRowSum_bounds {N : ℕ} (s : State N) (v : Fin N) :
    0 ≤ discRowSum s v ∧ discRowSum s v ≤ (N : ℝ) := by
  constructor
  · unfold discRowSum
    exact Finset.sum_nonneg fun j _ => by
      unfold discAdjMatrix; split_ifs <;> norm_num
  · unfold discRowSum
    calc ∑ j : Fin N, discAdjMatrix s v j ≤ ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold discAdjMatrix; split_ifs <;> norm_num
      _ = (N : ℝ) := by simp

/-- The deletion coefficient lies in `[0,1]` off absorption. -/
theorem deletionCoef_bounds {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    0 ≤ (1 - q) / (s.discordantEdges.card : ℝ) ∧
      (1 - q) / (s.discordantEdges.card : ℝ) ≤ 1 := by
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  constructor
  · exact div_nonneg (by linarith) hd.le
  · rw [div_le_one hd]
    have : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
    linarith

/-- The absolute degree difference is at most `N`. -/
theorem abs_degree_sub_le {N : ℕ} (s t : State N) (v : Fin N) :
    |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)| ≤ (N : ℝ) := by
  have ht : (t.toSimpleGraph.degree v : ℝ) < (N : ℝ) := by
    simpa using (show ((t.toSimpleGraph.degree v : ℕ) : ℝ) < ((Fintype.card (Fin N) : ℕ) : ℝ) from by
      exact_mod_cast t.toSimpleGraph.degree_lt_card_verts v)
  have hs : (s.toSimpleGraph.degree v : ℝ) < (N : ℝ) := by
    simpa using (show ((s.toSimpleGraph.degree v : ℕ) : ℝ) < ((Fintype.card (Fin N) : ℕ) : ℝ) from by
      exact_mod_cast s.toSimpleGraph.degree_lt_card_verts v)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t.toSimpleGraph.degree v),
    Nat.cast_nonneg (α := ℝ) (s.toSimpleGraph.degree v)]

/-- Jump bound for the degree increment. -/
theorem norm_incDegH_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (v : Fin N) (hN : 2 ≤ N)
    {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incDegH q v s t‖ ≤ 2 * (N : ℝ) + 2 := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  set c : ℝ := (1 - q) / (s.discordantEdges.card : ℝ) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; exact div_nonneg (by linarith) hd.le
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one hd]
    have : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
    linarith
  obtain ⟨hrow0, hrow1⟩ := discRowSum_bounds s v
  have hdeg := abs_degree_sub_le s t v
  have hdp := abs_edgeDensity_sub_le q hq0 hq1 s ht hN
  have hstep1 : ((N : ℝ) - 1) * |edgeDensity N t - edgeDensity N s| ≤ 1 := by
    have hle : ((N : ℝ) - 1) * (1 / (Nat.choose N 2 : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hC]
      nlinarith [hN', hNpos.le, hCN]
    nlinarith [hdp, Nat.cast_nonneg (α := ℝ) N, hNpos.le]
  have hdC : c * (s.discordantEdges.card : ℝ) = 1 - q := by
    rw [hcdef]; field_simp
  have hdrift : |c * (discRowSum s v -
      (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1))| ≤ (N : ℝ) + 1 := by
    have hsplit : |discRowSum s v -
        (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| ≤
        |discRowSum s v| + |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| := by
      have h := abs_add_le (discRowSum s v)
        (-((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)))
      simpa [sub_eq_add_neg] using h
    rw [abs_mul, abs_of_nonneg hc0]
    calc c * |discRowSum s v -
          (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)|
        = |discRowSum s v - (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| * c := by ring
      _ ≤ (|discRowSum s v| + |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)|) * c :=
          mul_le_mul_of_nonneg_right hsplit hc0
      _ = |discRowSum s v| * c + |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| * c := by ring
      _ ≤ (N : ℝ) + 1 := by
          have h1 : |discRowSum s v| * c ≤ (N : ℝ) := by
            rw [abs_of_nonneg hrow0]
            nlinarith [hc0, hc1, hrow0, hrow1, hNpos.le]
          have hz : |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| = 
              (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1) := by
            rw [abs_of_nonneg]
            have hNm1 : (0:ℝ) ≤ (N:ℝ) - 1 := by linarith
            positivity
          have h2 : |(s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)| * c ≤ 1 := by
            rw [hz, show (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1) * c =
                ((N : ℝ) - 1) * (c * (s.discordantEdges.card : ℝ)) / (Nat.choose N 2 : ℝ) by ring]
            rw [hdC, div_le_one hC]
            nlinarith [hN', hNpos.le]
          linarith
  have hnorm : ‖incDegH q v s t‖ ≤ |incDegH q v s t 0 0| := by
    simpa only [incDegH, scalarMatrix] using norm_scalarMatrix_le
      ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
        - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s) + _)
  refine hnorm.trans ?_
  have hmain : |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
      - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)| ≤ (N : ℝ) + 1 := by
    calc |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
          - (((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s))|
        ≤ |(t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)|
          + |((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s)| := abs_sub _ _
      _ ≤ (N : ℝ) + 1 := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ (N:ℝ) - 1)]
          nlinarith [hdeg, hstep1]
  have hxdef : incDegH q v s t 0 0 =
      ((t.toSimpleGraph.degree v : ℝ) - (s.toSimpleGraph.degree v : ℝ)
        - ((N : ℝ) - 1) * (edgeDensity N t - edgeDensity N s))
      + c * (discRowSum s v - (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1)) := by
    rw [hcdef]
    simp [incDegH, scalarMatrix]
  rw [hxdef]
  calc |_ + c * _| ≤ _ + _ := abs_add_le _ _
    _ ≤ ((N : ℝ) + 1) + ((N : ℝ) + 1) := by
        gcongr
    _ = 2 * (N : ℝ) + 2 := by ring

/-- Jump bound for the centered-adjacency increment. -/
theorem norm_incA_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N)
    {t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incA q s t‖ ≤ 2 * (N : ℝ) + 6 := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hC : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos hN
    exact_mod_cast this
  have hCN : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    Nat.cast_choose_two (K := ℝ) N
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  obtain ⟨hc0, hc1⟩ := deletionCoef_bounds q hq0 hq1 s hne
  have hdp := abs_edgeDensity_sub_le q hq0 hq1 s ht hN
  set c : ℝ := (1 - q) / (s.discordantEdges.card : ℝ) with hcdef
  have hc0' : 0 ≤ c := by rw [hcdef]; exact hc0
  have hc1' : c ≤ 1 := by rw [hcdef]; exact hc1
  have hdC : c * (s.discordantEdges.card : ℝ) = 1 - q := by
    rw [hcdef]; field_simp
  have hdiff : ‖adjMatrix t - adjMatrix s‖ ≤ 2 * (N : ℝ) := by
    calc ‖adjMatrix t - adjMatrix s‖ ≤ ‖adjMatrix t‖ + ‖adjMatrix s‖ := norm_sub_le _ _
      _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (l2_opNorm_adjMatrix_le t) (l2_opNorm_adjMatrix_le s)
      _ = 2 * (N : ℝ) := by ring
  have hNC : (N : ℝ) / (Nat.choose N 2 : ℝ) ≤ 2 := by
    rw [hCN]
    have hden : (0:ℝ) < (N:ℝ) * ((N:ℝ) - 1) / 2 := by
      have : (0:ℝ) < (N:ℝ) - 1 := by linarith
      positivity
    rw [div_le_iff₀ hden]
    nlinarith [hN', hNpos.le]
  have hvar : ‖(edgeDensity N t - edgeDensity N s) • onesMatrix N‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hprod : |edgeDensity N t - edgeDensity N s| * ‖onesMatrix N‖ ≤
        (1 / (Nat.choose N 2 : ℝ)) * (N : ℝ) :=
      mul_le_mul hdp l2_opNorm_onesMatrix_le (norm_nonneg _) (by positivity)
    calc |edgeDensity N t - edgeDensity N s| * ‖onesMatrix N‖
        ≤ (1 / (Nat.choose N 2 : ℝ)) * (N : ℝ) := hprod
      _ = (N : ℝ) / (Nat.choose N 2 : ℝ) := by ring
      _ ≤ 2 := hNC
  have hdrift : ‖c • (discAdjMatrix s -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)‖ ≤ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0']
    have hAd : ‖discAdjMatrix s‖ ≤ 2 * (s.discordantEdges.card : ℝ) :=
      l2_opNorm_discAdjMatrix_le s
    have hsplit : ‖discAdjMatrix s -
        ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ ≤
        ‖discAdjMatrix s‖ + ‖((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ :=
      norm_sub_le _ _
    have hJ2 : ‖((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖ ≤
        (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact l2_opNorm_onesMatrix_le
    have hkey : c * (2 * (s.discordantEdges.card : ℝ) +
        (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ)) ≤ 4 := by
      have h1 : c * (2 * (s.discordantEdges.card : ℝ)) ≤ 2 := by
        rw [show c * (2 * (s.discordantEdges.card : ℝ)) =
            2 * (c * (s.discordantEdges.card : ℝ)) by ring, hdC]
        linarith
      have h2 : c * ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ)) ≤ 2 := by
        rw [show c * ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ)) =
            (c * (s.discordantEdges.card : ℝ)) * (N : ℝ) / (Nat.choose N 2 : ℝ) by ring]
        rw [hdC, div_le_iff₀ hC]
        nlinarith [hN', hNpos.le, hCN]
      nlinarith [h1, h2]
    have hsum : ‖discAdjMatrix s‖ + ‖((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N‖
        ≤ 2 * (s.discordantEdges.card : ℝ) +
          (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * (N : ℝ) := by
      linarith [hAd, hJ2]
    nlinarith [hsplit, hsum, hkey, hc0']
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
    _ ≤ (2 * (N : ℝ) + 2) + 4 := by gcongr
    _ = 2 * (N : ℝ) + 6 := by ring

/-! ## Concrete Freedman witnesses and the mass-bound assembly -/

/-- The degree increment has a proved jump bound, so the Freedman witness needs no
external hypothesis. -/
noncomputable def witnessDegHProved {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (v : Fin N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 :=
  witnessDegH v (2 * (N : ℝ) + 2) (by positivity)
    (fun s t' hs ht' => norm_incDegH_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) v hN ht')

/-- The centered-adjacency increment has a proved jump bound. -/
noncomputable def witnessAProved {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 N :=
  witnessA (2 * (N : ℝ) + 6) (by positivity)
    (fun s t' hs ht' => norm_incA_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN ht')

set_option maxHeartbeats 1000000 in
/-- Freedman tail for the degree increment with the jump bound discharged. -/
theorem mass_eventDegH_le' {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N) (v : Fin N) (L : ℕ)
    (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * (2 * (N : ℝ) + 2) ^ 2 + (2 * (N : ℝ) + 2) * t / 3))) := by
  exact mass_eventDegH_le (N := N) hF v L s0 (RD := 2 * (N : ℝ) + 2) (by positivity)
    (fun s t' hs ht' => norm_incDegH_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) v hN ht') ht

set_option maxHeartbeats 1000000 in
/-- Freedman tail for the centered-adjacency increment with the jump bound discharged. -/
theorem mass_eventA_le' {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N) (L : ℕ)
    (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * (2 * (N : ℝ) + 6) ^ 2 + (2 * (N : ℝ) + 6) * t / 3))) := by
  exact mass_eventA_le (N := N) hF L s0 (RA := 2 * (N : ℝ) + 6) (by positivity)
    (fun s t' hs ht' => norm_incA_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN ht') ht

/-! ## The five bad events and the epoch mass-bound assembly -/

/-- The centered-adjacency bad event. -/
@[expose] def evA {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incA q)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The degree bad event. -/
@[expose] def evDegH {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (v : Fin N) (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The centered spin-product bad event. -/
@[expose] def evPhiPhi {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incPhiPhi q)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The mean-phi bad event. -/
@[expose] def evMuPhi {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (i : Fin N) (L : ℕ) (t : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incMuPhi q i)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The row-Z bad event. -/
@[expose] def evRowZ {N : ℕ} (q : ℝ) {ε η γ γt : ℝ} (a : Fin N → ℝ) (v : Fin N)
    (L : ℕ) (t : ℝ) (ω : Fin (L + 1) → State N) : Prop :=
  t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incRowZ q a v)
    (ω (Fin.castSucc n)) (ω n.succ)‖

/-- The `A` good event family. -/
@[expose] def bAOf (q : ℝ) (ε η γ γt : ℝ) (L : ℕ → ℕ) (tA : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evA (ε := ε) (η := η) (γ := γ) (γt := γt) q (L N) (tA N) ω

/-- The degree good event family. -/
@[expose] def bDOf (q : ℝ) (ε η γ γt : ℝ) (vD : (N : ℕ) → Fin N) (L : ℕ → ℕ) (tD : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evDegH (ε := ε) (η := η) (γ := γ) (γt := γt) q (vD N) (L N) (tD N) ω

/-- The `P` good event family. -/
@[expose] def bPOf (q : ℝ) (ε η γ γt : ℝ) (L : ℕ → ℕ) (tP : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evPhiPhi (ε := ε) (η := η) (γ := γ) (γt := γt) q (L N) (tP N) ω

/-- The `M` good event family. -/
@[expose] def bMOf (q : ℝ) (ε η γ γt : ℝ) (iM : (N : ℕ) → Fin N) (L : ℕ → ℕ) (tM : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evMuPhi (ε := ε) (η := η) (γ := γ) (γt := γt) q (iM N) (L N) (tM N) ω

/-- The `R` good event family. -/
@[expose] def bROf (q : ℝ) (ε η γ γt : ℝ) (aR : (N : ℕ) → Fin N → ℝ) (vR : (N : ℕ) → Fin N)
    (L : ℕ → ℕ) (tR : ℕ → ℝ) :
    ∀ N, (Fin (L N + 1) → State N) → Prop :=
  fun N ω => ¬ evRowZ (ε := ε) (η := η) (γ := γ) (γt := γt) q (aR N) (vR N) (L N) (tR N) ω

/-- **From five Freedman tail bounds to the epoch concentration mass bound.** The
deterministic teleology (`hTele`) is still an input; the five probabilistic bounds are
discharged. -/
theorem epochConcGoodMassBound_of_five_freedman
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD tP tM tR : ℕ → ℝ} {errA errD errP errM errR : ℕ → ℝ}
    {vD : (N : ℕ) → Fin N} {iM : (N : ℕ) → Fin N}
    {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    (hA : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evA (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tA N) ω)) ≤ errA N)
    (hD : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evDegH (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (vD N) (L N) (tD N) ω)) ≤ errD N)
    (hP : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evPhiPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tP N) ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evMuPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (iM N) (L N) (tM N) ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evRowZ (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (aR N) (vR N) (L N) (tR N) ω)) ≤ errR N)
    (hTele : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))) →
        ¬ EpochMartingaleGood
          (bAOf q ε η γmax γtmax L tA N)
          (bDOf q ε η γmax γtmax vD L tD N)
          (bPOf q ε η γmax γtmax L tP N)
          (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) ω) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => errA N + errD N + errP N + errM N + errR N) := by
  classical
  refine epochConcGoodMassBound_of_five
    (bA := bAOf q ε η γmax γtmax L tA)
    (bD := bDOf q ε η γmax γtmax vD L tD)
    (bP := bPOf q ε η γmax γtmax L tP)
    (bM := bMOf q ε η γmax γtmax iM L tM)
    (bR := bROf q ε η γmax γtmax aR vR L tR)
    hTele ?_
  intro k N s0 hgood hstop
  have hu := massOf_not_epochMartingaleGood_le
    (μ := OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
    (bAOf q ε η γmax γtmax L tA N) (bDOf q ε η γmax γtmax vD L tD N)
    (bPOf q ε η γmax γtmax L tP N) (bMOf q ε η γmax γtmax iM L tM N)
    (bROf q ε η γmax γtmax aR vR L tR N)
  have hsetA : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bAOf q ε η γmax γtmax L tA N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evA (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tA N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bAOf]
  have hsetD : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bDOf q ε η γmax γtmax vD L tD N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evDegH (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (vD N) (L N) (tD N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bDOf]
  have hsetP : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bPOf q ε η γmax γtmax L tP N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evPhiPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tP N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bPOf]
  have hsetM : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bMOf q ε η γmax γtmax iM L tM N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evMuPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (iM N) (L N) (tM N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bMOf]
  have hsetR : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ bROf q ε η γmax γtmax aR vR L tR N ω) =
      Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        evRowZ (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (aR N) (vR N) (L N) (tR N) ω) := by
    apply Finset.filter_congr; intro ω _; simp [bROf]
  rw [hsetA, hsetD, hsetP, hsetM, hsetR] at hu
  linarith [hu, hA N s0, hD N s0, hP N s0, hM N s0, hR N s0]

/-- **Assembly with the `A` and `D` tails discharged.** The two increments whose jump
bounds are proved (`incA` and `incDegH`) contribute their explicit Freedman tails; the
other three remain as mass-bound hypotheses. -/
theorem epochConcGoodMassBound_of_five_freedman_two_proved
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : ∀ N, 2 ≤ N)
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γmax γtmax : ℝ}
    {γs γts : ℕ → ℕ → ℝ} {δA δd : ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {tA tD : ℕ → ℝ} (htA : ∀ N, 0 < tA N) (htD : ∀ N, 0 < tD N)
    {errP errM errR : ℕ → ℝ}
    {vD : (N : ℕ) → Fin N} {iM : (N : ℕ) → Fin N}
    {aR : (N : ℕ) → Fin N → ℝ} {vR : (N : ℕ) → Fin N}
    (hP : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evPhiPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tP N) ω)) ≤ errP N)
    (hM : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evMuPhi (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (iM N) (L N) (tM N) ω)) ≤ errM N)
    (hR : ∀ (N : ℕ) (s0 : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evRowZ (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (aR N) (vR N) (L N) (tR N) ω)) ≤ errR N)
    (hTele : ∀ (k N : ℕ) (s0 : State N) (ω : Fin (L N + 1) → State N),
      ¬ EpochConcGood (δA N k) (δd N k) s0 (ω (Fin.last (L N))) →
        ¬ EpochMartingaleGood
          (bAOf q ε η γmax γtmax L tA N)
          (bDOf q ε η γmax γtmax vD L tD N)
          (bPOf q ε η γmax γtmax L tP N)
          (bMOf q ε η γmax γtmax iM L tM N)
          (bROf q ε η γmax γtmax aR vR L tR N) ω) :
    EpochConcGoodMassBound q hq0 hq1 ε η γmax γtmax γs γts δA δd L
      (fun N => 2 * (N : ℝ) * Real.exp (-(tA N ^ 2) /
          (2 * ((L N : ℝ) * (2 * (N : ℝ) + 6) ^ 2 + (2 * (N : ℝ) + 6) * tA N / 3)))
        + 2 * Real.exp (-(tD N ^ 2) /
          (2 * ((L N : ℝ) * (2 * (N : ℝ) + 2) ^ 2 + (2 * (N : ℝ) + 2) * tD N / 3)))
        + errP N + errM N + errR N) := by
  classical
  refine epochConcGoodMassBound_of_five_freedman
    (errA := fun N => 2 * (N : ℝ) * Real.exp (-(tA N ^ 2) /
      (2 * ((L N : ℝ) * (2 * (N : ℝ) + 6) ^ 2 + (2 * (N : ℝ) + 6) * tA N / 3))))
    (errD := fun N => 2 * Real.exp (-(tD N ^ 2) /
      (2 * ((L N : ℝ) * (2 * (N : ℝ) + 2) ^ 2 + (2 * (N : ℝ) + 2) * tD N / 3))))
    (vD := vD) (iM := iM) (aR := aR) (vR := vR) ?_ ?_ hP hM hR hTele
  · intro N s0
    have hset : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evA (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (L N) (tA N) ω) =
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          tA N ≤ ‖∑ n : Fin (L N),
            stoppedIncrement (bootstrapStop q ε η γmax γtmax N) (incA q)
              (ω (Fin.castSucc n)) (ω n.succ)‖) := by
      apply Finset.filter_congr
      intro ω _
      simp [evA]
    rw [hset]
    exact mass_eventA_le' (N := N) hF (hN N) (L N) s0 (htA N)
  · intro N s0
    have hset : Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          evDegH (ε := ε) (η := η) (γ := γmax) (γt := γtmax) q (vD N) (L N) (tD N) ω) =
        Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          tD N ≤ ‖∑ n : Fin (L N),
            stoppedIncrement (bootstrapStop q ε η γmax γtmax N) (incDegH q (vD N))
              (ω (Fin.castSucc n)) (ω n.succ)‖) := by
      apply Finset.filter_congr
      intro ω _
      simp [evDegH]
    rw [hset]
    exact mass_eventDegH_le' (N := N) hF (hN N) (vD N) (L N) s0 (htD N)

/-! ## Reachability along a path -/

/-- One step of the stopped kernel drops at most one edge. -/
theorem stoppedStep_edges_card_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] (s : State N) {t : State N}
    (ht : t ∈ (stoppedStep q hq0 hq1 stop s).support) :
    s.edges.card ≤ t.edges.card + 1 := by
  by_cases hs : stop s
  · rw [stoppedStep_of_stop q hq0 hq1 hs] at ht
    rw [PMF.mem_support_pure_iff] at ht
    subst ht
    omega
  · rw [stoppedStep_of_not_stop q hq0 hq1 hs] at ht
    exact (edges_card_support_bounds q hq0 hq1 s ht).2

/-- Along a supported path of `L` steps the edge count drops by at most `L`. -/
theorem pathPMF_edges_card_reachable {α : Type*} (K : α → PMF α) (L : ℕ) (s0 : α)
    (e : α → ℕ) (hstep : ∀ s t, t ∈ (K s).support → e s ≤ e t + 1)
    {ω : Fin (L + 1) → α} (hω : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF K L s0).support) :
    e s0 ≤ e (ω (Fin.last L)) + L := by
  induction L generalizing s0 with
  | zero =>
      rw [OffendedVoterModel.Foundations.Probability.pathPMF_zero] at hω
      rw [PMF.mem_support_pure_iff] at hω
      subst hω
      simp
  | succ L ih =>
      rw [OffendedVoterModel.Foundations.Probability.pathPMF_succ] at hω
      obtain ⟨s1, hs1, hω⟩ :=
        (PMF.mem_support_bind_iff (p := K s0)
          (f := fun s1 => (OffendedVoterModel.Foundations.Probability.pathPMF K L s1).map
            (fun ω => Fin.cons s0 ω)) (b := ω)).mp hω
      obtain ⟨ω', hω', hcons⟩ :=
        (PMF.mem_support_map_iff (f := fun ω => Fin.cons s0 ω)
          (p := OffendedVoterModel.Foundations.Probability.pathPMF K L s1) (b := ω)).mp hω
      rw [← hcons, Fin.cons_last]
      have h1 : e s0 ≤ e s1 + 1 := hstep s0 s1 hs1
      have h2 : e s1 ≤ e (ω' (Fin.last L)) + L := ih s1 hω'
      omega

/-- Paths that violate the edge-drop budget have zero mass. -/
theorem massOf_pathPMF_not_reachable_eq_zero {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] (L : ℕ) (s0 : State N) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0)
      (Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
        ¬ EpochReachable L s0 (ω (Fin.last L)))) = 0 := by
  unfold OffendedVoterModel.Foundations.Probability.massOf
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have hp : OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0 ω = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hsupp
    exact hω.2 (by
      unfold EpochReachable
      exact pathPMF_edges_card_reachable (stoppedStep q hq0 hq1 stop) L s0
        (fun s => s.edges.card)
        (fun s t ht => stoppedStep_edges_card_le q hq0 hq1 s ht) hsupp)
  rw [hp]
  simp

/-! ## Exact telescoping of the increments -/

/-- The finite telescope: consecutive differences over `Fin L` sum to the endpoint
difference. -/
theorem sum_sub_succ_castSucc {G : Type*} [AddCommGroup G] (L : ℕ)
    (f : Fin (L + 1) → G) :
    ∑ n : Fin L, (f n.succ - f n.castSucc) = f (Fin.last L) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ n : Fin L, f n.succ) = (∑ i : Fin (L + 1), f i) - f 0 := by
    rw [Fin.sum_univ_succ f]
    abel
  have h2 : (∑ n : Fin L, f n.castSucc) = (∑ i : Fin (L + 1), f i) - f (Fin.last L) := by
    rw [Fin.sum_univ_castSucc f]
    abel
  rw [h1, h2]
  abel

/-- The centered-adjacency increment telescopes to the endpoint perturbation plus the
discordant-edge drift. -/
theorem sum_incA_eq {N : ℕ} (q : ℝ) (L : ℕ) (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ) =
      ((adjMatrix (ω (Fin.last L)) - edgeDensity N (ω (Fin.last L)) • onesMatrix N) -
        (adjMatrix (ω 0) - edgeDensity N (ω 0) • onesMatrix N)) +
      ∑ n : Fin L,
        ((1 - q) / ((ω (Fin.castSucc n)).discordantEdges.card : ℝ)) •
          (discAdjMatrix (ω (Fin.castSucc n)) -
            (((ω (Fin.castSucc n)).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
              onesMatrix N) := by
  have hterm : ∀ n : Fin L, incA q (ω n.castSucc) (ω n.succ) =
      ((adjMatrix (ω n.succ) - edgeDensity N (ω n.succ) • onesMatrix N) -
        (adjMatrix (ω n.castSucc) - edgeDensity N (ω n.castSucc) • onesMatrix N)) +
      ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (discAdjMatrix (ω n.castSucc) -
          (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
            onesMatrix N) := by
    intro n
    simp only [incA]
    module
  calc ∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L,
          (((adjMatrix (ω n.succ) - edgeDensity N (ω n.succ) • onesMatrix N) -
            (adjMatrix (ω n.castSucc) - edgeDensity N (ω n.castSucc) • onesMatrix N)) +
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (discAdjMatrix (ω n.castSucc) -
              (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                onesMatrix N)) := by
        exact Finset.sum_congr rfl (fun n _ => hterm n)
    _ = (∑ n : Fin L,
          ((adjMatrix (ω n.succ) - edgeDensity N (ω n.succ) • onesMatrix N) -
            (adjMatrix (ω n.castSucc) - edgeDensity N (ω n.castSucc) • onesMatrix N))) +
        ∑ n : Fin L,
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (discAdjMatrix (ω n.castSucc) -
              (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                onesMatrix N) := Finset.sum_add_distrib
    _ = _ := by
        let F : Fin (L + 1) → Matrix (Fin N) (Fin N) ℝ :=
          fun k => adjMatrix (ω k) - edgeDensity N (ω k) • onesMatrix N
        have hfun : (∑ n : Fin L,
            (adjMatrix (ω n.succ) - edgeDensity N (ω n.succ) • onesMatrix N -
              (adjMatrix (ω n.castSucc) - edgeDensity N (ω n.castSucc) • onesMatrix N)))
            = ∑ n : Fin L, (F n.succ - F n.castSucc) := rfl
        rw [hfun, sum_sub_succ_castSucc]

/-- A `1 × 1` matrix is determined by its single entry. -/
theorem scalarMatrix_apply_zero {M : Matrix (Fin 1) (Fin 1) ℝ} :
    scalarMatrix (M 0 0) = M := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- A finite sum of scalar matrices is the scalar matrix of the summed entries. -/
theorem sum_scalarMatrix {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i, scalarMatrix (x i) = scalarMatrix (∑ i, x i) := by
  ext a b
  fin_cases a
  fin_cases b
  simp [scalarMatrix]

/-- The degree increment telescopes to the endpoint perturbation plus the discordant
degree drift. -/
theorem sum_incDegH_eq {N : ℕ} (q : ℝ) (L : ℕ) (v : Fin N) (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        (((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
          ((ω 0).toSimpleGraph.degree v : ℝ) -
          ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0)) +
          ∑ n : Fin L,
            ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (discRowSum (ω n.castSucc) v -
                ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                  ((N : ℝ) - 1))) := by
  have hdeg : (∑ n : Fin L,
      (((ω n.succ).toSimpleGraph.degree v : ℝ) - ((ω n.castSucc).toSimpleGraph.degree v : ℝ)))
      = ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) := by
    have := sum_sub_succ_castSucc L (fun k : Fin (L + 1) => ((ω k).toSimpleGraph.degree v : ℝ))
    simpa using this
  have hdp : (∑ n : Fin L, (edgeDensity N (ω n.succ) - edgeDensity N (ω n.castSucc)))
      = edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0) := by
    have := sum_sub_succ_castSucc L (fun k : Fin (L + 1) => edgeDensity N (ω k))
    simpa using this
  have hterm : ∀ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        ((((ω n.succ).toSimpleGraph.degree v : ℝ) - ((ω n.castSucc).toSimpleGraph.degree v : ℝ)) -
          ((N : ℝ) - 1) * (edgeDensity N (ω n.succ) - edgeDensity N (ω n.castSucc)) +
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1))) := by
    intro n
    rw [show incDegH q v (ω n.castSucc) (ω n.succ) =
        scalarMatrix (incDegH q v (ω n.castSucc) (ω n.succ) 0 0) from
      (scalarMatrix_apply_zero).symm]
    congr 1
  have hscalar : (∑ n : Fin L,
      ((((ω n.succ).toSimpleGraph.degree v : ℝ) - ((ω n.castSucc).toSimpleGraph.degree v : ℝ)) -
        ((N : ℝ) - 1) * (edgeDensity N (ω n.succ) - edgeDensity N (ω n.castSucc)) +
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
              ((N : ℝ) - 1))))
      = ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) -
        ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0)) +
        ∑ n : Fin L,
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg, hdp]
  calc ∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L, scalarMatrix
          ((((ω n.succ).toSimpleGraph.degree v : ℝ) - ((ω n.castSucc).toSimpleGraph.degree v : ℝ)) -
            ((N : ℝ) - 1) * (edgeDensity N (ω n.succ) - edgeDensity N (ω n.castSucc)) +
            ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
              (discRowSum (ω n.castSucc) v -
                ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                  ((N : ℝ) - 1))) := by
        exact Finset.sum_congr rfl (fun n _ => hterm n)
    _ = _ := by
        rw [sum_scalarMatrix, hscalar]

/-- The centered spin-product increment telescopes to the endpoint difference plus the
Laplacian and diagonal drifts. -/
theorem sum_incPhiPhi_eq {N : ℕ} (q : ℝ) (L : ℕ) (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incPhiPhi q (ω n.castSucc) (ω n.succ) =
      (phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0)) +
      ∑ n : Fin L,
        ((q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *
                phiMatrix (ω n.castSucc) +
              phiMatrix (ω n.castSucc) *
                OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc))) -
          ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)) := by
  let D : Fin L → Matrix (Fin N) (Fin N) ℝ := fun n =>
    (q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *
            phiMatrix (ω n.castSucc) +
          phiMatrix (ω n.castSucc) *
            OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc))) -
      ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)
  have hterm : ∀ n : Fin L, incPhiPhi q (ω n.castSucc) (ω n.succ) =
      (phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) + D n := by
    intro n
    simp only [incPhiPhi, D]
    module
  calc ∑ n : Fin L, incPhiPhi q (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L, ((phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)) + D n) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = (∑ n : Fin L, (phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc))) + ∑ n : Fin L, D n :=
        Finset.sum_add_distrib
    _ = (phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0)) + ∑ n : Fin L, D n := by
        let F : Fin (L + 1) → Matrix (Fin N) (Fin N) ℝ := fun k => phiMatrix (ω k)
        have hF : (∑ n : Fin L, (phiMatrix (ω n.succ) - phiMatrix (ω n.castSucc)))
            = ∑ n : Fin L, (F n.succ - F n.castSucc) := rfl
        rw [hF, sum_sub_succ_castSucc]
    _ = (phiMatrix (ω (Fin.last L)) - phiMatrix (ω 0)) +
        ∑ n : Fin L,
          ((q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) •
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *
                  phiMatrix (ω n.castSucc) +
                phiMatrix (ω n.castSucc) *
                  OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc))) -
            ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
              (piPerp N * Matrix.diagonal (discDeg (ω n.castSucc)) * piPerp N)) := rfl

/-- The mean-phi increment telescopes to the endpoint difference plus the drift. -/
theorem sum_incMuPhi_eq {N : ℕ} (q : ℝ) (L : ℕ) (i : Fin N) (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incMuPhi q i (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        (stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
          stateMeanSpin (ω 0) * statePhiVec (ω 0) i +
          ∑ n : Fin L,
            ((q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
                stateMeanSpin (ω n.castSucc) *
                (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
                  statePhiVec (ω n.castSucc)) i -
              ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
                (discDeg (ω n.castSucc) i -
                  (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ)))) := by
  let D : Fin L → ℝ := fun n =>
    (q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) * stateMeanSpin (ω n.castSucc) *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
          statePhiVec (ω n.castSucc)) i -
      ((2 * q) / ((N : ℝ) * ((ω n.castSucc).discordantEdges.card : ℝ))) *
        (discDeg (ω n.castSucc) i -
          (2 * ((ω n.castSucc).discordantEdges.card : ℝ)) / (N : ℝ))
  have htel : (∑ n : Fin L,
      (stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
        stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i))
      = stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
        stateMeanSpin (ω 0) * statePhiVec (ω 0) i := by
    have := sum_sub_succ_castSucc L
      (fun k : Fin (L + 1) => stateMeanSpin (ω k) * statePhiVec (ω k) i)
    simpa using this
  have hterm : ∀ n : Fin L, incMuPhi q i (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
            stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) + D n) := by
    intro n
    simp only [incMuPhi, D]
    ring_nf
  calc ∑ n : Fin L, incMuPhi q i (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L, scalarMatrix
          ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
              stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) + D n) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = scalarMatrix (∑ n : Fin L,
          ((stateMeanSpin (ω n.succ) * statePhiVec (ω n.succ) i -
              stateMeanSpin (ω n.castSucc) * statePhiVec (ω n.castSucc) i) + D n)) :=
        sum_scalarMatrix _
    _ = scalarMatrix
        (stateMeanSpin (ω (Fin.last L)) * statePhiVec (ω (Fin.last L)) i -
          stateMeanSpin (ω 0) * statePhiVec (ω 0) i +
          ∑ n : Fin L, D n) := by
        rw [Finset.sum_add_distrib, htel]
    _ = _ := rfl

/-- The row-Z increment telescopes to the endpoint difference plus the drift. -/
theorem sum_incRowZ_eq {N : ℕ} (q : ℝ) (L : ℕ) (a : Fin N → ℝ) (v : Fin N)
    (ω : Fin (L + 1) → State N) :
    ∑ n : Fin L, incRowZ q a v (ω n.castSucc) (ω n.succ) =
      scalarMatrix
        (rowZ a v (ω (Fin.last L)) - rowZ a v (ω 0) +
          ∑ n : Fin L,
            ((q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
                (spinVec (ω n.castSucc) v *
                    (∑ i, a i *
                      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
                        statePhiVec (ω n.castSucc)) i) +
                  (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
                    statePhiVec (ω n.castSucc)) v *
                    (∑ i, a i * statePhiVec (ω n.castSucc) i)) -
              ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
                discDeg (ω n.castSucc) v *
                (a v - (1 / (N : ℝ)) * ∑ i, a i))) := by
  let D : Fin L → ℝ := fun n =>
    (q / (2 * ((ω n.castSucc).discordantEdges.card : ℝ))) *
        (spinVec (ω n.castSucc) v *
            (∑ i, a i *
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
                statePhiVec (ω n.castSucc)) i) +
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix (ω n.castSucc)) *ᵥ
            statePhiVec (ω n.castSucc)) v *
            (∑ i, a i * statePhiVec (ω n.castSucc) i)) -
      ((2 * q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
        discDeg (ω n.castSucc) v * (a v - (1 / (N : ℝ)) * ∑ i, a i)
  have htel : (∑ n : Fin L, (rowZ a v (ω n.succ) - rowZ a v (ω n.castSucc)))
      = rowZ a v (ω (Fin.last L)) - rowZ a v (ω 0) := by
    have := sum_sub_succ_castSucc L (fun k : Fin (L + 1) => rowZ a v (ω k))
    simpa using this
  have hterm : ∀ n : Fin L, incRowZ q a v (ω n.castSucc) (ω n.succ) =
      scalarMatrix ((rowZ a v (ω n.succ) - rowZ a v (ω n.castSucc)) + D n) := by
    intro n
    simp only [incRowZ, D]
    ring_nf
  calc ∑ n : Fin L, incRowZ q a v (ω n.castSucc) (ω n.succ)
      = ∑ n : Fin L, scalarMatrix ((rowZ a v (ω n.succ) - rowZ a v (ω n.castSucc)) + D n) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = scalarMatrix (∑ n : Fin L,
          ((rowZ a v (ω n.succ) - rowZ a v (ω n.castSucc)) + D n)) :=
        sum_scalarMatrix _
    _ = scalarMatrix (rowZ a v (ω (Fin.last L)) - rowZ a v (ω 0) + ∑ n : Fin L, D n) := by
        rw [Finset.sum_add_distrib, htel]
    _ = _ := rfl

/-- The spectral norm of a scalar matrix is exactly the absolute value of its entry. -/
theorem norm_scalarMatrix (x : ℝ) : ‖scalarMatrix x‖ = |x| := by
  have h : scalarMatrix x = x • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [scalarMatrix]
  rw [h, norm_smul, Real.norm_eq_abs, norm_one, mul_one]

/-- The deterministic drift control: the cumulative discordant-edge drift is bounded in
operator norm, and the cumulative degree drift is bounded uniformly in the vertex. -/
@[expose] def EpochDriftControl {N : ℕ} (q : ℝ) (L : ℕ) (ΔA Δd : ℝ)
    (ω : Fin (L + 1) → State N) : Prop :=
  ‖∑ n : Fin L,
      ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
        (discAdjMatrix (ω n.castSucc) -
          (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
            onesMatrix N)‖ ≤ ΔA ∧
    ∀ v : Fin N,
      |∑ n : Fin L,
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
              ((N : ℝ) - 1))| ≤ Δd

/-- **The epoch teleology from the `A` and `D` martingale bounds and the drift control.**
If the cumulative centered-adjacency sum is below `tA`, the degree sum below `tD`, and the
drift sums are bounded by `ΔA`, `Δd`, then the endpoint is `EpochConcGood` with tolerances
`tA + ΔA` and `tD + Δd`. -/
theorem epochConcGood_of_incA_incDegH {N : ℕ} (q : ℝ) (L : ℕ)
    (ω : Fin (L + 1) → State N) (s0 : State N) {δA δd tA tD ΔA Δd : ℝ}
    (hstart : ω 0 = s0)
    (hA : ¬ (tA ≤ ‖∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)‖))
    (hD : ∀ v : Fin N,
      ¬ (tD ≤ ‖∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)‖))
    (hdrift : EpochDriftControl q L ΔA Δd ω)
    (hδA : tA + ΔA ≤ δA) (hδd : tD + Δd ≤ δd) :
    EpochConcGood δA δd s0 (ω (Fin.last L)) := by
  have hstartA : adjMatrix (ω 0) = adjMatrix s0 := by rw [hstart]
  have hstartP : edgeDensity N (ω 0) = edgeDensity N s0 := by rw [hstart]
  constructor
  · have htel := sum_incA_eq q L ω
    have hrepr : (adjMatrix (ω (Fin.last L)) -
          edgeDensity N (ω (Fin.last L)) • onesMatrix N) -
          (adjMatrix (ω 0) - edgeDensity N (ω 0) • onesMatrix N) =
        (∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)) -
          (∑ n : Fin L,
            ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
              (discAdjMatrix (ω n.castSucc) -
                (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                  onesMatrix N)) := by
      rw [htel]
      module
    have hnorm : ‖(adjMatrix (ω (Fin.last L)) -
          edgeDensity N (ω (Fin.last L)) • onesMatrix N) -
          (adjMatrix (ω 0) - edgeDensity N (ω 0) • onesMatrix N)‖ ≤ tA + ΔA := by
      rw [hrepr]
      calc ‖(∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)) -
            (∑ n : Fin L,
              ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
                (discAdjMatrix (ω n.castSucc) -
                  (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                    onesMatrix N))‖
          ≤ ‖∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)‖ +
            ‖∑ n : Fin L,
              ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
                (discAdjMatrix (ω n.castSucc) -
                  (((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) •
                    onesMatrix N)‖ := norm_sub_le _ _
        _ ≤ tA + ΔA := by
            have hlt : ‖∑ n : Fin L, incA q (ω n.castSucc) (ω n.succ)‖ < tA := not_le.mp hA
            linarith [hdrift.1]
    have hgoal : (adjMatrix (ω (Fin.last L)) - adjMatrix s0 -
        (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) • onesMatrix N) =
        (adjMatrix (ω (Fin.last L)) - edgeDensity N (ω (Fin.last L)) • onesMatrix N) -
          (adjMatrix (ω 0) - edgeDensity N (ω 0) • onesMatrix N) := by
      rw [hstartA, hstartP]
      module
    change ‖adjMatrix (ω (Fin.last L)) - adjMatrix s0 -
        (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) • onesMatrix N‖ ≤ δA
    rw [hgoal]
    exact hnorm.trans hδA
  · intro v
    have htel := sum_incDegH_eq q L v ω
    -- compare the telescoped scalar with the endpoint degree expression
    have hx : (∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)) 0 0 =
        (((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) -
          ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0))) +
        (∑ n : Fin L,
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
            (discRowSum (ω n.castSucc) v -
              ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) *
                ((N : ℝ) - 1))) := by
      rw [htel]
      simp [scalarMatrix]
    have hnorm : |(∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)) 0 0| < tD := by
      have hlt : ‖∑ n : Fin L, incDegH q v (ω n.castSucc) (ω n.succ)‖ < tD := not_le.mp (hD v)
      rw [htel, norm_scalarMatrix] at hlt
      rw [htel]
      simpa [scalarMatrix] using hlt
    -- combine
    have hcomb : |((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
        ((ω 0).toSimpleGraph.degree v : ℝ) -
        ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0))| ≤ tD + Δd := by
      let X := ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
        ((ω 0).toSimpleGraph.degree v : ℝ) -
        ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0))
      let Y := ∑ n : Fin L,
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          (discRowSum (ω n.castSucc) v -
            ((ω n.castSucc).discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) * ((N : ℝ) - 1))
      have hlt : |X + Y| < tD := by
        rw [hx] at hnorm
        exact hnorm
      have htri : |X| ≤ |X + Y| + |Y| := by
        have h : X = (X + Y) - Y := by ring
        calc |X| = |(X + Y) - Y| := by
              conv_lhs => rw [h]
          _ ≤ |X + Y| + |Y| := abs_sub (X + Y) Y
      linarith [htri, le_of_lt hlt, hdrift.2 v]
    have hfinal : |((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
        (s0.toSimpleGraph.degree v : ℝ) - (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) *
          ((N : ℝ) - 1)| ≤ δd := by
      have hrewrite : ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) -
          (s0.toSimpleGraph.degree v : ℝ) - (edgeDensity N (ω (Fin.last L)) - edgeDensity N s0) *
            ((N : ℝ) - 1) =
          ((ω (Fin.last L)).toSimpleGraph.degree v : ℝ) - ((ω 0).toSimpleGraph.degree v : ℝ) -
            ((N : ℝ) - 1) * (edgeDensity N (ω (Fin.last L)) - edgeDensity N (ω 0)) := by
        rw [hstart]
        ring_nf
      rw [hrewrite]
      exact hcomb.trans hδd
    exact hfinal

/-! ## Bounds on the mean spin and the centered spin vector -/

/-- The spin vector has entries `±1`. -/
theorem abs_spinVec (s : State N) (i : Fin N) : |spinVec s i| = 1 := by
  unfold spinVec
  split_ifs <;> norm_num

/-- The spin sum is at most `N` in absolute value. -/
theorem abs_sum_spinVec_le (s : State N) : |∑ i : Fin N, spinVec s i| ≤ (N : ℝ) := by
  calc |∑ i : Fin N, spinVec s i| ≤ ∑ i : Fin N, |spinVec s i| := Finset.abs_sum_le_sum_abs _ _
    _ = (N : ℝ) := by simp [abs_spinVec]

/-- The mean spin lies in `[-1, 1]`. -/
theorem abs_stateMeanSpin_le (s : State N) (hN : 0 < N) : |stateMeanSpin s| ≤ 1 := by
  unfold stateMeanSpin
  rw [OffendedVoterModel.Proof.SpinProduct.meanSpin]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  rw [inv_mul_le_iff₀ hNpos]
  simpa using abs_sum_spinVec_le s

/-- The centered spin vector has entries in `[-2, 2]`. -/
theorem abs_statePhiVec_le (s : State N) (hN : 0 < N) (i : Fin N) :
    |statePhiVec s i| ≤ 2 := by
  unfold statePhiVec
  rw [OffendedVoterModel.Proof.SpinProduct.phiVec]
  simp only [Pi.sub_apply, Pi.smul_apply, OffendedVoterModel.Proof.SpinProduct.onesVec, smul_eq_mul, mul_one]
  calc |spinVec s i - stateMeanSpin s| ≤ |spinVec s i| + |stateMeanSpin s| := abs_sub _ _
    _ ≤ 1 + 1 := by
        have := abs_spinVec s i
        have := abs_stateMeanSpin_le s hN
        linarith
    _ = 2 := by norm_num

/-- The adjacency row sum is at most `N`. -/
theorem sum_adjMatrix_le (s : State N) (i : Fin N) :
    (∑ j : Fin N, adjMatrix s i j) ≤ (N : ℝ) := by
  calc ∑ j : Fin N, adjMatrix s i j ≤ ∑ _j : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold adjMatrix
        split_ifs <;> norm_num
    _ = (N : ℝ) := by simp

/-- The Laplacian of the centered spin vector is `O(N)` entrywise. -/
theorem abs_laplacian_mulVec_statePhiVec_le (s : State N) (hN : 0 < N) (i : Fin N) :
    |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤ 4 * (N : ℝ) := by
  have hphi : ∀ j : Fin N, |statePhiVec s j| ≤ 2 := fun j => abs_statePhiVec_le s hN j
  have hrow := sum_adjMatrix_le s i
  have hrow0 : 0 ≤ ∑ j : Fin N, adjMatrix s i j := by
    refine Finset.sum_nonneg fun j _ => ?_
    unfold adjMatrix
    split_ifs <;> norm_num
  have hD : (Matrix.diagonal (fun j : Fin N => ∑ k : Fin N, adjMatrix s j k) *ᵥ
        statePhiVec s) i = (∑ j : Fin N, adjMatrix s i j) * statePhiVec s i := by
    rw [Matrix.mulVec, dotProduct]
    simp [Matrix.diagonal]
  have hA : (adjMatrix s *ᵥ statePhiVec s) i =
      ∑ j : Fin N, adjMatrix s i j * statePhiVec s j := by
    rw [Matrix.mulVec, dotProduct]
  unfold OffendedVoterModel.Proof.SpinProduct.graphLaplacian
  rw [Matrix.sub_mulVec]
  simp only [Pi.sub_apply]
  rw [hD, hA]
  rw [show (∑ j : Fin N, adjMatrix s i j) * statePhiVec s i - ∑ j : Fin N, adjMatrix s i j * statePhiVec s j
      = (∑ j : Fin N, adjMatrix s i j) * statePhiVec s i +
        (-(∑ j : Fin N, adjMatrix s i j * statePhiVec s j)) by ring]
  calc |(∑ j : Fin N, adjMatrix s i j) * statePhiVec s i +
        (-(∑ j : Fin N, adjMatrix s i j * statePhiVec s j))|
      ≤ |(∑ j : Fin N, adjMatrix s i j) * statePhiVec s i| +
        |∑ j : Fin N, adjMatrix s i j * statePhiVec s j| := by
        simpa using abs_add_le ((∑ j : Fin N, adjMatrix s i j) * statePhiVec s i)
          (-(∑ j : Fin N, adjMatrix s i j * statePhiVec s j))
    _ ≤ (N : ℝ) * 2 + ∑ j : Fin N, |adjMatrix s i j * statePhiVec s j| := by
        apply add_le_add
        · rw [abs_mul, abs_of_nonneg hrow0]
          nlinarith [hphi i, hrow]
        · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (N : ℝ) * 2 + ∑ j : Fin N, adjMatrix s i j * 2 := by
        have h : ∑ j : Fin N, |adjMatrix s i j * statePhiVec s j| ≤
            ∑ j : Fin N, adjMatrix s i j * 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hnn : 0 ≤ adjMatrix s i j := by
            unfold adjMatrix; split_ifs <;> norm_num
          rw [abs_mul, abs_of_nonneg hnn]
          nlinarith [hphi j, hnn]
        linarith
    _ = (N : ℝ) * 2 + (∑ j : Fin N, adjMatrix s i j) * 2 := by rw [Finset.sum_mul]
    _ ≤ (N : ℝ) * 2 + (N : ℝ) * 2 := by nlinarith [hrow]
    _ = 4 * (N : ℝ) := by ring

/-- The discordant degree is at most the number of discordant edges. -/
theorem discDeg_le_discCard (s : State N) (i : Fin N) :
    discDeg s i ≤ (s.discordantEdges.card : ℝ) := by
  unfold discDeg
  have h := Finset.card_le_card (Finset.filter_subset (fun e => i ∈ e) s.discordantEdges)
  exact_mod_cast h

/-- The mean of a vector is bounded by the sum of absolute values. -/
theorem abs_mean_le_sum_abs {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    |(1 / (N : ℝ)) * ∑ i, a i| ≤ ∑ i, |a i| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [abs_mul, abs_of_pos (div_pos one_pos hNpos)]
  calc (1 / (N : ℝ)) * |∑ i, a i| ≤ (1 / (N : ℝ)) * (∑ i, |a i|) := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 * (∑ i, |a i|) := by
        gcongr
        rw [div_le_one hNpos]
        exact h1
    _ = ∑ i, |a i| := by ring

set_option maxHeartbeats 4000000 in
/-- Jump bound for the mean-phi increment. -/
theorem norm_incMuPhi_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N) (i : Fin N)
    {t : State N} (_ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incMuPhi q i s t‖ ≤ 2 * (N : ℝ) + 6 := by
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  have hd1 : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hnorm : ‖incMuPhi q i s t‖ ≤ |incMuPhi q i s t 0 0| := by
    simpa only [incMuPhi, scalarMatrix] using norm_scalarMatrix_le
      (stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
        + (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
        - ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
          (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)))
  refine hnorm.trans ?_
  have hmu_t : |stateMeanSpin t| ≤ 1 := abs_stateMeanSpin_le t hNpos
  have hmu_s : |stateMeanSpin s| ≤ 1 := abs_stateMeanSpin_le s hNpos
  have hphi_t : |statePhiVec t i| ≤ 2 := abs_statePhiVec_le t hNpos i
  have hphi_s : |statePhiVec s i| ≤ 2 := abs_statePhiVec_le s hNpos i
  have hlap : |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤ 4 * (N : ℝ) :=
    abs_laplacian_mulVec_statePhiVec_le s hNpos i
  have hdd : discDeg s i ≤ (s.discordantEdges.card : ℝ) := discDeg_le_discCard s i
  have hdd0 : 0 ≤ discDeg s i := by
    unfold discDeg
    positivity
  have hcoef : 0 ≤ q / (2 * (s.discordantEdges.card : ℝ)) :=
    div_nonneg hq0 (by positivity)
  have hcoef2 : 0 ≤ (2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ)) :=
    div_nonneg (by positivity) (by positivity)
  set x := incMuPhi q i s t 0 0 with hx
  have hxdef : x = stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
      + (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
      - ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
        (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)) := by
    simp [hx, incMuPhi, scalarMatrix]
  rw [hxdef]
  have h1 : |stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i| ≤ 4 := by
    have hA : |stateMeanSpin t * statePhiVec t i| ≤ 2 := by
      rw [abs_mul]
      nlinarith [hmu_t, hphi_t, abs_nonneg (stateMeanSpin t), abs_nonneg (statePhiVec t i)]
    have hB : |stateMeanSpin s * statePhiVec s i| ≤ 2 := by
      rw [abs_mul]
      nlinarith [hmu_s, hphi_s, abs_nonneg (stateMeanSpin s), abs_nonneg (statePhiVec s i)]
    have hsub := abs_sub (stateMeanSpin t * statePhiVec t i) (stateMeanSpin s * statePhiVec s i)
    linarith [hA, hB, hsub]
  have h2 : |(q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤ 2 * (N : ℝ) := by
    rw [abs_mul, abs_mul]
    have hqhalf : |q / (2 * (s.discordantEdges.card : ℝ))| ≤ 1 / 2 := by
      rw [abs_of_nonneg hcoef]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (s.discordantEdges.card : ℝ))]
      nlinarith [hq1, hd1]
    have hmul1 : |q / (2 * (s.discordantEdges.card : ℝ))| * |stateMeanSpin s| ≤ 1 / 2 := by
      nlinarith [hqhalf, hmu_s, abs_nonneg (q / (2 * (s.discordantEdges.card : ℝ))),
        abs_nonneg (stateMeanSpin s)]
    have hmul2 : |q / (2 * (s.discordantEdges.card : ℝ))| * |stateMeanSpin s| *
        |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤
        (1 / 2) * (4 * (N : ℝ)) := by
      apply mul_le_mul hmul1 hlap (abs_nonneg _) (by positivity)
    linarith [hmul2]
  have h3 : |((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
      (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hcoef2]
    have hinner : |discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)| ≤
        (s.discordantEdges.card : ℝ) + (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ) := by
      set y := (s.discordantEdges.card : ℝ) / (N : ℝ) with hy
      have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg hd.le hNposR.le
      have h2y : (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ) = 2 * y := by
        rw [hy]; ring
      rw [h2y]
      rw [abs_le]
      constructor <;> nlinarith [hdd, hdd0, hy0]
    have hprod := mul_le_mul_of_nonneg_left hinner hcoef2
    have heq : (2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ)) *
        ((s.discordantEdges.card : ℝ) + (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)) =
        (2 * q / (N : ℝ)) * (1 + 2 / (N : ℝ)) := by
      field_simp
    rw [heq] at hprod
    have htwo : (2 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNposR]; exact hN2
    have hqN : 2 * q / (N : ℝ) ≤ (2 : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNposR.le
      linarith
    have hone : (1 + 2 / (N : ℝ)) ≤ 2 := by linarith
    have hprod2 : (2 * q / (N : ℝ)) * (1 + 2 / (N : ℝ)) ≤ ((2 : ℝ) / (N : ℝ)) * 2 := by
      apply mul_le_mul hqN hone (by positivity) (by positivity)
    have hfin : ((2 : ℝ) / (N : ℝ)) * 2 ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNposR]
      nlinarith [hN2]
    linarith [hprod, hprod2, hfin]
  calc |stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
        + (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
        - ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
          (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))|
      ≤ |stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
          + (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| +
        |((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
          (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))| := abs_sub _ _
    _ ≤ (|stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i| +
          |(q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i|) + 2 := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (4 + 2 * (N : ℝ)) + 2 := by gcongr
    _ = 2 * (N : ℝ) + 6 := by ring

set_option maxHeartbeats 4000000 in
/-- Jump bound for the row-Z increment. -/
theorem norm_incRowZ_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N)
    (a : Fin N → ℝ) (v : Fin N)
    {t : State N} (_ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incRowZ q a v s t‖ ≤ (6 * (N : ℝ) + 8) * (∑ i, |a i|) := by
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  have hd1 : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  set A := ∑ i, |a i| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg (a i)
  have hai : ∀ i : Fin N, |a i| ≤ A := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
  have hmean : |(1 / (N : ℝ)) * ∑ i, a i| ≤ A := by
    rw [hA]; exact abs_mean_le_sum_abs a hNpos
  have hmu_v : |stateMeanSpin s| ≤ 1 := abs_stateMeanSpin_le s hNpos
  have hphi : ∀ i : Fin N, |statePhiVec s i| ≤ 2 := fun i => abs_statePhiVec_le s hNpos i
  have hlap : ∀ i : Fin N,
      |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤ 4 * (N : ℝ) :=
    fun i => abs_laplacian_mulVec_statePhiVec_le s hNpos i
  have hdd : discDeg s v ≤ (s.discordantEdges.card : ℝ) := discDeg_le_discCard s v
  have hdd0 : 0 ≤ discDeg s v := by unfold discDeg; positivity
  have hcoef : 0 ≤ (2 * q) / (s.discordantEdges.card : ℝ) :=
    div_nonneg (by positivity) hd.le
  have hnorm : ‖incRowZ q a v s t‖ ≤ |incRowZ q a v s t 0 0| := by
    simpa only [incRowZ, scalarMatrix] using norm_scalarMatrix_le
      (rowZ a v t - rowZ a v s
        + (q / (2 * (s.discordantEdges.card : ℝ))) * (spinVec s v *
            (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
            (∑ i, a i * statePhiVec s i))
        - ((2 * q) / (s.discordantEdges.card : ℝ)) * discDeg s v *
          (a v - (1 / (N : ℝ)) * ∑ i, a i))
  refine hnorm.trans ?_
  have hrowZ : ∀ (u : State N), |rowZ a v u| ≤ 2 * A := by
    intro u
    unfold rowZ
    have hsum : |∑ i : Fin N, a i * statePhiVec u i| ≤ 2 * A := by
      calc |∑ i : Fin N, a i * statePhiVec u i| ≤ ∑ i : Fin N, |a i * statePhiVec u i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, |a i| * 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            nlinarith [hai i, abs_statePhiVec_le u hNpos i, abs_nonneg (a i)]
        _ = 2 * A := by rw [← Finset.sum_mul, ← hA]; ring
    calc |spinVec u v * ∑ i : Fin N, a i * statePhiVec u i|
        = |spinVec u v| * |∑ i : Fin N, a i * statePhiVec u i| := abs_mul _ _
      _ ≤ 1 * (2 * A) := by
          rw [abs_spinVec]
          exact mul_le_mul_of_nonneg_left hsum zero_le_one
      _ = 2 * A := by ring
  have hdrift1 : |(q / (2 * (s.discordantEdges.card : ℝ))) * (spinVec s v *
        (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
        (∑ i, a i * statePhiVec s i))| ≤ 6 * (N : ℝ) * A := by
    have hterm1 : |spinVec s v * (∑ i, a i *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i)| ≤ 4 * (N : ℝ) * A := by
      have hsum : |∑ i, a i *
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤ 4 * (N : ℝ) * A := by
        calc |∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i|
            ≤ ∑ i, |a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |a i| * (4 * (N : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              nlinarith [hai i, hlap i, abs_nonneg (a i)]
          _ = 4 * (N : ℝ) * A := by rw [← Finset.sum_mul, ← hA]; ring
      calc |spinVec s v * (∑ i, a i *
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i)|
          = |spinVec s v| * |∑ i, a i *
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| := abs_mul _ _
        _ ≤ 1 * (4 * (N : ℝ) * A) := by
            rw [abs_spinVec]
            exact mul_le_mul_of_nonneg_left hsum zero_le_one
        _ = 4 * (N : ℝ) * A := by ring
    have hterm2 : |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
        (∑ i, a i * statePhiVec s i)| ≤ 8 * (N : ℝ) * A := by
      have hsum : |∑ i, a i * statePhiVec s i| ≤ 2 * A := by
        calc |∑ i, a i * statePhiVec s i| ≤ ∑ i, |a i * statePhiVec s i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |a i| * 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              nlinarith [hai i, hphi i, abs_nonneg (a i)]
          _ = 2 * A := by rw [← Finset.sum_mul, ← hA]; ring
      rw [abs_mul]
      have hstep : |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v| *
          |∑ i, a i * statePhiVec s i| ≤ (4 * (N : ℝ)) * (2 * A) :=
        mul_le_mul (hlap v) hsum (abs_nonneg _) (by positivity)
      nlinarith [hstep]
    have hcoefhalf : |q / (2 * (s.discordantEdges.card : ℝ))| ≤ 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg hq0 (by positivity))]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (s.discordantEdges.card : ℝ))]
      nlinarith [hq1, hd1]
    have htri : |spinVec s v * (∑ i, a i *
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
          (∑ i, a i * statePhiVec s i)| ≤
        4 * (N : ℝ) * A + 8 * (N : ℝ) * A := by
      calc |spinVec s v * (∑ i, a i *
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
            (∑ i, a i * statePhiVec s i)|
          ≤ |spinVec s v * (∑ i, a i *
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i)| +
            |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
              (∑ i, a i * statePhiVec s i)| := abs_add_le _ _
        _ ≤ 4 * (N : ℝ) * A + 8 * (N : ℝ) * A := add_le_add hterm1 hterm2
    rw [abs_mul]
    calc |q / (2 * (s.discordantEdges.card : ℝ))| *
          |spinVec s v * (∑ i, a i *
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
           (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
            (∑ i, a i * statePhiVec s i)|
        ≤ (1 / 2) * (4 * (N : ℝ) * A + 8 * (N : ℝ) * A) := by
          apply mul_le_mul hcoefhalf htri (abs_nonneg _) (by positivity)
      _ = 6 * (N : ℝ) * A := by ring
  have hdrift2 : |((2 * q) / (s.discordantEdges.card : ℝ)) * discDeg s v *
      (a v - (1 / (N : ℝ)) * ∑ i, a i)| ≤ 4 * A := by
    have hinner : |a v - (1 / (N : ℝ)) * ∑ i, a i| ≤ 2 * A := by
      calc |a v - (1 / (N : ℝ)) * ∑ i, a i| ≤ |a v| + |(1 / (N : ℝ)) * ∑ i, a i| := abs_sub _ _
        _ ≤ A + A := by
            have := hai v
            linarith [hmean]
        _ = 2 * A := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg hdd0]
    have hcoef2 : |(2 * q) / (s.discordantEdges.card : ℝ)| * discDeg s v ≤ 2 := by
      have hq2 : |(2 * q) / (s.discordantEdges.card : ℝ)| ≤ 2 / (s.discordantEdges.card : ℝ) := by
        rw [abs_of_nonneg hcoef]
        apply div_le_div_of_nonneg_right _ hd.le
        linarith
      have hprod : |(2 * q) / (s.discordantEdges.card : ℝ)| * discDeg s v ≤
          (2 / (s.discordantEdges.card : ℝ)) * (s.discordantEdges.card : ℝ) :=
        mul_le_mul hq2 hdd hdd0 (by positivity)
      have hcancel : (2 / (s.discordantEdges.card : ℝ)) * (s.discordantEdges.card : ℝ) = 2 := by
        field_simp
      linarith [hprod, hcancel.le, hcancel.ge]
    have hmul : |(2 * q) / (s.discordantEdges.card : ℝ)| * discDeg s v *
        |a v - (1 / (N : ℝ)) * ∑ i, a i| ≤ 2 * (2 * A) := by
      apply mul_le_mul hcoef2 hinner (abs_nonneg _) (by positivity)
    calc |(2 * q) / (s.discordantEdges.card : ℝ)| * discDeg s v *
          |a v - (1 / (N : ℝ)) * ∑ i, a i| ≤ 2 * (2 * A) := hmul
      _ = 4 * A := by ring
  have hxdef : incRowZ q a v s t 0 0 = rowZ a v t - rowZ a v s
      + (q / (2 * (s.discordantEdges.card : ℝ))) * (spinVec s v *
          (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
          (∑ i, a i * statePhiVec s i))
      - ((2 * q) / (s.discordantEdges.card : ℝ)) * discDeg s v *
        (a v - (1 / (N : ℝ)) * ∑ i, a i) := by
    simp [incRowZ, scalarMatrix]
  rw [hxdef]
  have hrowdiff : |rowZ a v t - rowZ a v s| ≤ 4 * A := by
    have ht' := hrowZ t
    have hs' := hrowZ s
    have := abs_sub (rowZ a v t) (rowZ a v s)
    linarith
  calc |rowZ a v t - rowZ a v s
        + (q / (2 * (s.discordantEdges.card : ℝ))) * (spinVec s v *
            (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
            (∑ i, a i * statePhiVec s i))
        - ((2 * q) / (s.discordantEdges.card : ℝ)) * discDeg s v *
          (a v - (1 / (N : ℝ)) * ∑ i, a i)|
      ≤ |rowZ a v t - rowZ a v s
          + (q / (2 * (s.discordantEdges.card : ℝ))) * (spinVec s v *
              (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
              (∑ i, a i * statePhiVec s i))|
        + |((2 * q) / (s.discordantEdges.card : ℝ)) * discDeg s v *
            (a v - (1 / (N : ℝ)) * ∑ i, a i)| := abs_sub _ _
    _ ≤ (|rowZ a v t - rowZ a v s| +
          |(q / (2 * (s.discordantEdges.card : ℝ))) * (spinVec s v *
              (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
              (∑ i, a i * statePhiVec s i))|) + 4 * A := by
        have hinner1 : |(rowZ a v t - rowZ a v s)
            + (q / (2 * (s.discordantEdges.card : ℝ))) * (spinVec s v *
                (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
                (∑ i, a i * statePhiVec s i))| ≤
            |rowZ a v t - rowZ a v s| +
            |(q / (2 * (s.discordantEdges.card : ℝ))) * (spinVec s v *
                (∑ i, a i * (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i) +
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) v *
                (∑ i, a i * statePhiVec s i))| := abs_add_le _ _
        linarith [hinner1, hdrift2]
    _ ≤ (4 * A + 6 * (N : ℝ) * A) + 4 * A := by
        linarith [hrowdiff, hdrift1]
    _ = (6 * (N : ℝ) + 8) * A := by ring

/-- The mean-phi increment has a proved jump bound. -/
noncomputable def witnessMuPhiProved {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (i : Fin N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 :=
  witnessMuPhi (by omega : 0 < N) i (2 * (N : ℝ) + 6) (by positivity)
    (fun s t' hs ht' => norm_incMuPhi_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN i ht')

/-- Freedman tail for the mean-phi increment with the jump bound discharged. -/
theorem mass_eventMuPhi_le' {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N) (i : Fin N) (L : ℕ)
    (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incMuPhi q i)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * (2 * (N : ℝ) + 6) ^ 2 + (2 * (N : ℝ) + 6) * t / 3))) := by
  exact mass_eventMuPhi_le (N := N) hF (by omega : 0 < N) i L s0 (RM := 2 * (N : ℝ) + 6) (by positivity)
    (fun s t' hs ht' => norm_incMuPhi_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN i ht') ht

/-- The row-Z increment has a proved jump bound. -/
noncomputable def witnessRowZProved {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) (a : Fin N → ℝ) (v : Fin N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 :=
  witnessRowZ (by omega : 0 < N) a v ((6 * (N : ℝ) + 8) * (∑ i, |a i|))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg (a i)))
    (fun s t' hs ht' => norm_incRowZ_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN a v ht')

/-- Freedman tail for the row-Z increment with the jump bound discharged. -/
theorem mass_eventRowZ_le' {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N) (a : Fin N → ℝ) (v : Fin N)
    (L : ℕ) (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incRowZ q a v)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * ((6 * (N : ℝ) + 8) * (∑ i, |a i|)) ^ 2 +
            ((6 * (N : ℝ) + 8) * (∑ i, |a i|)) * t / 3))) := by
  exact mass_eventRowZ_le (N := N) hF (by omega : 0 < N) a v L s0
    (RR := (6 * (N : ℝ) + 8) * (∑ i, |a i|))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg (a i)))
    (fun s t' hs ht' => norm_incRowZ_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN a v ht') ht

/-- The spin-product matrix has spectral norm at most `N`. -/
theorem norm_spinProd_le (s : State N) : ‖spinProd s‖ ≤ (N : ℝ) := by
  refine (l2_opNorm_le_frobenius (spinProd s)).trans ?_
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  have hsq : ∀ i : Fin N, (spinVec s i) ^ 2 = (1 : ℝ) := by
    intro i
    have h := abs_spinVec s i
    rw [sq, ← abs_mul_abs_self, h]
    norm_num
  have h : ∑ i : Fin N, ∑ j : Fin N, (spinProd s i j) ^ 2 = (N : ℝ) ^ 2 := by
    calc ∑ i : Fin N, ∑ j : Fin N, (spinProd s i j) ^ 2
        = ∑ i : Fin N, ∑ j : Fin N, (spinVec s i) ^ 2 * (spinVec s j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp [spinProd, mul_pow]
      _ = (∑ i : Fin N, (spinVec s i) ^ 2) * (∑ j : Fin N, (spinVec s j) ^ 2) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
      _ = (N : ℝ) ^ 2 := by
          simp [hsq]; ring
  rw [h]

set_option linter.style.haveILetI false in
/-- The centering projector has spectral norm at most `2`. -/
theorem norm_piPerp_le (hN : 0 < N) : ‖piPerp N‖ ≤ 2 := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hJ : ‖onesMatrix N‖ ≤ (N : ℝ) := l2_opNorm_onesMatrix_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc ‖piPerp N‖ = ‖(1 : Matrix (Fin N) (Fin N) ℝ) - (1 / (N : ℝ)) • onesMatrix N‖ := by
        simp [piPerp, onesMatrix]
    _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ + ‖(1 / (N : ℝ)) • onesMatrix N‖ := norm_sub_le _ _
    _ = 1 + (1 / (N : ℝ)) * ‖onesMatrix N‖ := by
        rw [norm_one, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hNpos)]
    _ ≤ 1 + (1 / (N : ℝ)) * (N : ℝ) := by
        gcongr
    _ = 2 := by
        rw [div_mul_cancel₀]
        · norm_num
        · exact ne_of_gt hNpos

/-- The diagonal of the discordant degree has spectral norm at most `d`. -/
theorem norm_diagonal_discDeg_le (s : State N) :
    ‖Matrix.diagonal (discDeg s)‖ ≤ (s.discordantEdges.card : ℝ) := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold discDeg; positivity)]
  exact discDeg_le_discCard s i

/-- The centered spin-product matrix has spectral norm at most `4N`. -/
theorem norm_phiMatrix_le (s : State N) (hN : 0 < N) : ‖phiMatrix s‖ ≤ 4 * (N : ℝ) := by
  have h1 : ‖piPerp N‖ ≤ 2 := norm_piPerp_le hN
  have h2 : ‖spinProd s‖ ≤ (N : ℝ) := norm_spinProd_le s
  rw [phiMatrix]
  calc ‖piPerp N * spinProd s * piPerp N‖
      ≤ ‖piPerp N * spinProd s‖ * ‖piPerp N‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖piPerp N‖ * ‖spinProd s‖) * ‖piPerp N‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (2 * (N : ℝ)) * 2 := by gcongr
    _ = 4 * (N : ℝ) := by ring

/-- The graph Laplacian has spectral norm at most `2N`. -/
theorem norm_laplacian_le (s : State N) (_hN : 0 < N) :
    ‖OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)‖ ≤ 2 * (N : ℝ) := by
  have hrow : ‖(fun i : Fin N => ∑ j : Fin N, adjMatrix s i j)‖ ≤ (N : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      refine Finset.sum_nonneg fun j _ => ?_
      unfold adjMatrix; split_ifs <;> norm_num)]
    exact sum_adjMatrix_le s i
  have hdiag : ‖Matrix.diagonal (fun i : Fin N => ∑ j : Fin N, adjMatrix s i j)‖ ≤ (N : ℝ) := by
    rw [Matrix.l2_opNorm_diagonal]; exact hrow
  have hA : ‖adjMatrix s‖ ≤ (N : ℝ) := l2_opNorm_adjMatrix_le s
  unfold OffendedVoterModel.Proof.SpinProduct.graphLaplacian
  calc ‖Matrix.diagonal (fun i : Fin N => ∑ j : Fin N, adjMatrix s i j) - adjMatrix s‖
      ≤ ‖Matrix.diagonal (fun i : Fin N => ∑ j : Fin N, adjMatrix s i j)‖ + ‖adjMatrix s‖ :=
        norm_sub_le _ _
    _ ≤ (N : ℝ) + (N : ℝ) := add_le_add hdiag hA
    _ = 2 * (N : ℝ) := by ring

set_option maxHeartbeats 4000000 in
/-- Jump bound for the centered spin-product increment. -/
theorem norm_incPhiPhi_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 2 ≤ N)
    {t : State N} (_ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖incPhiPhi q s t‖ ≤ 8 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 8 := by
  have hNpos : 0 < N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast hne.card_pos
  have hd1 : (1 : ℝ) ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast hne.card_pos
  have hPi : ‖piPerp N‖ ≤ 2 := norm_piPerp_le hNpos
  have hP_t : ‖phiMatrix t‖ ≤ 4 * (N : ℝ) := norm_phiMatrix_le t hNpos
  have hP_s : ‖phiMatrix s‖ ≤ 4 * (N : ℝ) := norm_phiMatrix_le s hNpos
  have hL : ‖OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)‖ ≤ 2 * (N : ℝ) :=
    norm_laplacian_le s hNpos
  have hdD : ‖Matrix.diagonal (discDeg s)‖ ≤ (s.discordantEdges.card : ℝ) :=
    norm_diagonal_discDeg_le s
  have hcoef : 0 ≤ q / (2 * (s.discordantEdges.card : ℝ)) :=
    div_nonneg hq0 (by positivity)
  have hcoef2 : 0 ≤ (2 * q) / (s.discordantEdges.card : ℝ) :=
    div_nonneg (by positivity) hd.le
  have hcoefhalf : q / (2 * (s.discordantEdges.card : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (s.discordantEdges.card : ℝ))]
    nlinarith [hq1, hd1]
  have hcoef2_le : (2 * q) / (s.discordantEdges.card : ℝ) ≤
      2 / (s.discordantEdges.card : ℝ) := by
    apply div_le_div_of_nonneg_right _ hd.le
    linarith
  have hdiff : ‖phiMatrix t - phiMatrix s‖ ≤ 8 * (N : ℝ) := by
    calc ‖phiMatrix t - phiMatrix s‖ ≤ ‖phiMatrix t‖ + ‖phiMatrix s‖ := norm_sub_le _ _
      _ ≤ 4 * (N : ℝ) + 4 * (N : ℝ) := add_le_add hP_t hP_s
      _ = 8 * (N : ℝ) := by ring
  have hlin : ‖OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
      phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)‖ ≤ 16 * (N : ℝ) ^ 2 := by
    calc ‖OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
          phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)‖
        ≤ ‖OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s‖ +
          ‖phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)‖ := norm_add_le _ _
      _ ≤ ‖OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)‖ * ‖phiMatrix s‖ +
          ‖phiMatrix s‖ * ‖OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s)‖ := by
          gcongr
          · exact Matrix.l2_opNorm_mul _ _
          · exact Matrix.l2_opNorm_mul _ _
      _ ≤ (2 * (N : ℝ)) * (4 * (N : ℝ)) + (4 * (N : ℝ)) * (2 * (N : ℝ)) := by gcongr
      _ = 16 * (N : ℝ) ^ 2 := by ring
  have hdrift1 : ‖(q / (2 * (s.discordantEdges.card : ℝ))) •
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
        phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s))‖ ≤ 8 * (N : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
    have := mul_le_mul hcoefhalf hlin (by positivity) (by norm_num : (0:ℝ) ≤ 1/2)
    nlinarith [this]
  have hdrift2 : ‖((2 * q) / (s.discordantEdges.card : ℝ)) •
      (piPerp N * Matrix.diagonal (discDeg s) * piPerp N)‖ ≤ 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef2]
    have hmat : ‖piPerp N * Matrix.diagonal (discDeg s) * piPerp N‖ ≤ 4 * (s.discordantEdges.card : ℝ) := by
      calc ‖piPerp N * Matrix.diagonal (discDeg s) * piPerp N‖
          ≤ ‖piPerp N * Matrix.diagonal (discDeg s)‖ * ‖piPerp N‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖piPerp N‖ * ‖Matrix.diagonal (discDeg s)‖) * ‖piPerp N‖ := by
            gcongr
            exact Matrix.l2_opNorm_mul _ _
        _ ≤ (2 * (s.discordantEdges.card : ℝ)) * 2 := by gcongr
        _ = 4 * (s.discordantEdges.card : ℝ) := by ring
    have h := mul_le_mul hcoef2_le hmat (by positivity) (by positivity)
    have hcancel : (2 / (s.discordantEdges.card : ℝ)) * (4 * (s.discordantEdges.card : ℝ)) = 8 := by
      field_simp
      norm_num
    linarith [h, hcancel.le, hcancel.ge]
  have hdecomp : incPhiPhi q s t = (phiMatrix t - phiMatrix s)
      + (q / (2 * (s.discordantEdges.card : ℝ))) •
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
          phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s))
      - ((2 * q) / (s.discordantEdges.card : ℝ)) •
        (piPerp N * Matrix.diagonal (discDeg s) * piPerp N) := rfl
  rw [hdecomp]
  calc ‖(phiMatrix t - phiMatrix s)
        + (q / (2 * (s.discordantEdges.card : ℝ))) •
          (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
            phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s))
        - ((2 * q) / (s.discordantEdges.card : ℝ)) •
          (piPerp N * Matrix.diagonal (discDeg s) * piPerp N)‖
      ≤ ‖(phiMatrix t - phiMatrix s)
          + (q / (2 * (s.discordantEdges.card : ℝ))) •
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
              phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s))‖
        + ‖((2 * q) / (s.discordantEdges.card : ℝ)) •
            (piPerp N * Matrix.diagonal (discDeg s) * piPerp N)‖ := norm_sub_le _ _
    _ ≤ (‖phiMatrix t - phiMatrix s‖ +
          ‖(q / (2 * (s.discordantEdges.card : ℝ))) •
            (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
              phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s))‖) + 8 := by
        have hinner : ‖(phiMatrix t - phiMatrix s)
            + (q / (2 * (s.discordantEdges.card : ℝ))) •
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
                phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s))‖ ≤
            ‖phiMatrix t - phiMatrix s‖ +
            ‖(q / (2 * (s.discordantEdges.card : ℝ))) •
              (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) * phiMatrix s +
                phiMatrix s * OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s))‖ :=
          norm_add_le _ _
        linarith [hinner, hdrift2]
    _ ≤ (8 * (N : ℝ) + 8 * (N : ℝ) ^ 2) + 8 := by
        linarith [hdiff, hdrift1]
    _ = 8 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 8 := by ring

/-- The centered spin-product increment has a proved jump bound. -/
noncomputable def witnessPhiPhiProved {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hN : 2 ≤ N) :
    FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 N :=
  witnessPhiPhi (by omega : 0 < N) (8 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 8) (by positivity)
    (fun s t' hs ht' => norm_incPhiPhi_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN ht')

/-- Freedman tail for the centered spin-product increment with the jump bound discharged. -/
theorem mass_eventPhiPhi_le' {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γ γt : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement) (hN : 2 ≤ N) (L : ℕ) (s0 : State N)
    {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incPhiPhi q)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(t ^ 2) /
          (2 * ((L : ℝ) * (8 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 8) ^ 2 +
            (8 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 8) * t / 3))) := by
  exact mass_eventPhiPhi_le (N := N) hF (by omega : 0 < N) L s0
    (RP := 8 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 8) (by positivity)
    (fun s t' hs ht' => norm_incPhiPhi_le q hq0 hq1 s
      (discordantEdges_nonempty_of_not_bootstrapStop hs) hN ht') ht

end OffendedVoterModel.Proof
