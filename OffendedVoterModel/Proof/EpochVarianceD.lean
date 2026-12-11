module

public import OffendedVoterModel.Proof.EpochVariance
public import OffendedVoterModel.Proof.EpochSharp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1000000

public section

namespace OffendedVoterModel.Proof

/-!
# Sharp predictable variance of the degree increment

The per-step conditional second moment of `incDegH` is `O(N/|D|)`, so the cumulative
variation over an epoch is `O(L/(εηN))`. Spin flips leave the graph unchanged and give the
centering constant `c = (1-q)(discRowSum/|D| - (N-1)/C)`; a deletion moves the degree of a
fixed vertex by at most one and the density by `1/C(N,2)`, and the indicator cancellation
leaves only the `|discRowSum|/|D|` discordant-degree contribution after averaging.
-/

/-- The neighbor set after deleting an edge is the neighbor set with the deleted edge
filtered out. -/
theorem neighborFinset_deleteEdge {N : ℕ} (s : State N) {e : Sym2 (Fin N)} (v : Fin N) :
    (s.deleteEdge e).toSimpleGraph.neighborFinset v =
      (s.toSimpleGraph.neighborFinset v).filter (fun w => s(v, w) ≠ e) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    exact ⟨(Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩
  · rintro ⟨h, hne⟩
    exact Finset.mem_erase.mpr ⟨hne, h⟩

/-- Deleting a present edge lowers the degree of each of its endpoints by one. -/
theorem degree_deleteEdge {N : ℕ} (s : State N) {e : Sym2 (Fin N)}
    (he : e ∈ s.edges) (v : Fin N) :
    (s.deleteEdge e).toSimpleGraph.degree v =
      s.toSimpleGraph.degree v - (if v ∈ e then 1 else 0) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_deleteEdge s v]
  by_cases hve : v ∈ e
  · rw [ite_eq_left hve]
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
    have hwne : w ≠ v := by
      intro hwv
      have hdiag : e.IsDiag := by
        rw [hw, hwv]
        exact Sym2.mk_isDiag_iff.mpr rfl
      exact s.loopless e he hdiag
    have hmem : w ∈ s.toSimpleGraph.neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset]
      show s(v, w) ∈ s.edges
      rw [← hw]
      exact he
    have hfilter : (s.toSimpleGraph.neighborFinset v).filter (fun w' => s(v, w') ≠ e) =
        (s.toSimpleGraph.neighborFinset v).erase w := by
      ext w'
      rw [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        intro hw'
        exact h2 (by rw [hw', hw])
      · rintro ⟨hw', h1⟩
        refine ⟨h1, ?_⟩
        intro h
        apply hw'
        have heq : s(v, w') = s(v, w) := by rw [h, hw]
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h'⟩ | ⟨h1', _⟩
        · exact h'
        · exact absurd h1' hwne.symm
    rw [hfilter, Finset.card_erase_of_mem hmem]
  · rw [ite_eq_right hve]
    have hfilter : (s.toSimpleGraph.neighborFinset v).filter (fun w' => s(v, w') ≠ e) =
        s.toSimpleGraph.neighborFinset v := by
      apply Finset.filter_true_of_mem
      intro w _ h
      exact hve (h ▸ Sym2.mem_mk_left v w)
    rw [hfilter, Nat.sub_zero]

/-- Deleting a present edge lowers the density by `1/C(N,2)`. -/
theorem edgeDensity_deleteEdge {N : ℕ} (s : State N) {e : Sym2 (Fin N)}
    (he : e ∈ s.edges) (hN : 2 ≤ N) :
    edgeDensity N (s.deleteEdge e) =
      edgeDensity N s - 1 / (Nat.choose N 2 : ℝ) := by
  have hcard : 1 ≤ s.edges.card := Finset.card_pos.mpr ⟨e, he⟩
  have hchoose : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  unfold edgeDensity
  rw [State.edges_card_deleteEdge s he, Nat.cast_sub hcard, Nat.cast_one]
  field_simp

/-- The degree increment on a deletion step, in terms of the deleted edge. -/
theorem incDegH_deleteEdge {N : ℕ} (q : ℝ) (s : State N) {e : Sym2 (Fin N)}
    (heD : e ∈ s.discordantEdges) (v : Fin N) (hN : 2 ≤ N) :
    incDegH q v s (s.deleteEdge e) 0 0 =
      -(if v ∈ e then (1 : ℝ) else 0) + ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)
        + (1 - q) * (discRowSum s v / (s.discordantEdges.card : ℝ) -
            ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)) := by
  have he : e ∈ s.edges := (Finset.mem_filter.mp heD).1
  have hdeg := degree_deleteEdge s he v
  have hdens := edgeDensity_deleteEdge s he hN
  have hdpos : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨e, heD⟩
  have hdegR : ((s.deleteEdge e).toSimpleGraph.degree v : ℝ) =
      (s.toSimpleGraph.degree v : ℝ) - (if v ∈ e then (1 : ℝ) else 0) := by
    rw [hdeg]
    by_cases hve : v ∈ e
    · rw [ite_eq_left hve, ite_eq_left hve]
      have hdeg1 : 1 ≤ s.toSimpleGraph.degree v := by
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, by
          rw [SimpleGraph.mem_neighborFinset]
          show s(v, w) ∈ s.edges
          rw [← hw]
          exact he⟩
      rw [Nat.cast_sub hdeg1, Nat.cast_one]
    · rw [ite_eq_right hve, ite_eq_right hve, Nat.sub_zero]
      ring
  unfold incDegH
  simp only [scalarMatrix, hdens, hdegR]
  field_simp
  ring

/-- Adoption steps do not change the graph, so the degree increment equals the centering
constant. -/
theorem incDegH_adoptOne {N : ℕ} (q : ℝ) (s : State N) (hne : s.discordantEdges.Nonempty)
    (v : Fin N) (e : Sym2 (Fin N)) :
    incDegH q v s (s.adoptOne e) 0 0 =
      (1 - q) * (discRowSum s v / (s.discordantEdges.card : ℝ) -
        ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)) := by
  have hdeg : (s.adoptOne e).toSimpleGraph.degree v = s.toSimpleGraph.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
  have hdens : edgeDensity N (s.adoptOne e) = edgeDensity N s := rfl
  have hcard : (s.discordantEdges.card : ℝ) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  unfold incDegH
  simp only [scalarMatrix, hdens, hdeg]
  field_simp [hcard]
  ring

/-- Adoption steps do not change the graph, so the degree increment equals the centering
constant. -/
theorem incDegH_adoptZero {N : ℕ} (q : ℝ) (s : State N) (hne : s.discordantEdges.Nonempty)
    (v : Fin N) (e : Sym2 (Fin N)) :
    incDegH q v s (s.adoptZero e) 0 0 =
      (1 - q) * (discRowSum s v / (s.discordantEdges.card : ℝ) -
        ((N : ℝ) - 1) / (Nat.choose N 2 : ℝ)) := by
  have hdeg : (s.adoptZero e).toSimpleGraph.degree v = s.toSimpleGraph.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
  have hdens : edgeDensity N (s.adoptZero e) = edgeDensity N s := rfl
  have hcard : (s.discordantEdges.card : ℝ) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  unfold incDegH
  simp only [scalarMatrix, hdens, hdeg]
  field_simp [hcard]
  ring

/-- The cardinality form of the discordant row sum: the number of discordant edges at `v`
equals the number of `j` with `s(v,j)` discordant. -/
theorem card_filter_discordant_mem {N : ℕ} (s : State N) (v : Fin N) :
    (s.discordantEdges.filter (fun e => v ∈ e)).card =
      (Finset.univ.filter (fun j : Fin N => s(v, j) ∈ s.discordantEdges)).card := by
  classical
  have himage : (Finset.univ.filter (fun j : Fin N => s(v, j) ∈ s.discordantEdges)).image
        (fun j => s(v, j)) = s.discordantEdges.filter (fun e => v ∈ e) := by
    ext e
    constructor
    · intro he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, Sym2.mem_mk_left v j⟩
    · intro he
      have heD : e ∈ s.discordantEdges := (Finset.mem_filter.mp he).1
      have hve : v ∈ e := (Finset.mem_filter.mp he).2
      obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.mp hve
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ heD⟩, hj.symm⟩
  rw [← himage, Finset.card_image_of_injOn]
  intro j1 _ j2 _ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

/-- The discordant row sum as a cardinality. -/
theorem discRowSum_eq_card_filter {N : ℕ} (s : State N) (v : Fin N) :
    discRowSum s v =
      ((Finset.univ.filter (fun j : Fin N => s(v, j) ∈ s.discordantEdges)).card : ℝ) := by
  unfold discRowSum discAdjMatrix
  rw [Finset.sum_boole]

set_option maxHeartbeats 1000000 in
/-- **The one-step conditional second moment of the degree increment.**
`E[incDegH² | s] ≤ 32N/|D(s)|`. -/
theorem expect_incDegH_sq_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (v : Fin N) (hN : 2 ≤ N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => (incDegH q v s t 0 0) ^ 2) ≤
      32 * (N : ℝ) / (s.discordantEdges.card : ℝ) := by
  classical
  set d : ℝ := (s.discordantEdges.card : ℝ) with hd
  set C : ℝ := (Nat.choose N 2 : ℝ) with hC
  set al : ℝ := ((N : ℝ) - 1) / C with hal
  set r : ℝ := discRowSum s v / d with hr
  set c : ℝ := (1 - q) * (r - al) with hc
  have hdpos : 0 < d := by rw [hd]; exact_mod_cast Finset.card_pos.mpr hne
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos hN
  have hCeq : C = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [hC]; exact Nat.cast_choose_two (K := ℝ) N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hal2 : al = 2 / (N : ℝ) := by
    rw [hal, hCeq]
    field_simp [hNpos.ne', hNm1]
  have hd_le_C : d ≤ C := by
    rw [hd, hC]
    have hsub : s.discordantEdges ⊆ State.completeEdges N := by
      intro e he
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, s.loopless e (Finset.mem_filter.mp he).1⟩
    have hcard := Finset.card_le_card hsub
    rw [State.completeEdges_card] at hcard
    exact_mod_cast hcard
  have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (discRowSum_bounds s v).1 hdpos.le
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one hdpos]
    rw [hd]; exact_mod_cast discRowSum_le_discCard s v
  have hal0 : 0 ≤ al := by rw [hal2]; positivity
  -- Expansion of the expectation over the uniform discordant edge and the outcome.
  have hinner : ∀ e ∈ s.discordantEdges,
      OffendedVoterModel.Foundations.Probability.expect
        ((outcomePMF q hq0 hq1).bind (fun i =>
          PMF.pure (match i with
            | 0 => s.adoptOne e
            | 1 => s.adoptZero e
            | _ => s.deleteEdge e)))
        (fun t => (incDegH q v s t 0 0) ^ 2) =
      q * c ^ 2 + (1 - q) * (incDegH q v s (s.deleteEdge e) 0 0) ^ 2 := by
    intro e he
    rw [OffendedVoterModel.Foundations.Probability.expect_bind, Fin.sum_univ_three,
      outcomePMF_zero, outcomePMF_one, outcomePMF_two]
    rw [OffendedVoterModel.Foundations.Probability.expect_pure, OffendedVoterModel.Foundations.Probability.expect_pure,
      OffendedVoterModel.Foundations.Probability.expect_pure]
    have h0 : (match (0 : Fin 3) with
        | 0 => s.adoptOne e | 1 => s.adoptZero e | _ => s.deleteEdge e) = s.adoptOne e := rfl
    have h1 : (match (1 : Fin 3) with
        | 0 => s.adoptOne e | 1 => s.adoptZero e | _ => s.deleteEdge e) = s.adoptZero e := rfl
    have h2 : (match (2 : Fin 3) with
        | 0 => s.adoptOne e | 1 => s.adoptZero e | _ => s.deleteEdge e) = s.deleteEdge e := rfl
    rw [h0, h1, h2, incDegH_adoptOne q s hne v e, incDegH_adoptZero q s hne v e, ← hc]
    ring
  have hexp : OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => (incDegH q v s t 0 0) ^ 2) =
      q * c ^ 2 + (1 - q) / d *
        ∑ e ∈ s.discordantEdges, (incDegH q v s (s.deleteEdge e) 0 0) ^ 2 := by
    unfold stepPMF
    rw [dite_eq_left hne, OffendedVoterModel.Foundations.Probability.expect_uniformOfFinset_bind, ← hd]
    have hcongr : ∀ e ∈ s.discordantEdges,
        d⁻¹ * OffendedVoterModel.Foundations.Probability.expect
          ((outcomePMF q hq0 hq1).bind (fun i =>
            PMF.pure (match i with
              | 0 => s.adoptOne e
              | 1 => s.adoptZero e
              | _ => s.deleteEdge e)))
          (fun t => (incDegH q v s t 0 0) ^ 2) =
        d⁻¹ * (q * c ^ 2 + (1 - q) * (incDegH q v s (s.deleteEdge e) 0 0) ^ 2) := by
      intro e he
      rw [hinner e he]
    have hsum_eq : (∑ e ∈ s.discordantEdges,
          d⁻¹ * OffendedVoterModel.Foundations.Probability.expect
            ((outcomePMF q hq0 hq1).bind (fun i =>
              PMF.pure (match i with
                | 0 => s.adoptOne e
                | 1 => s.adoptZero e
                | _ => s.deleteEdge e)))
            (fun t => (incDegH q v s t 0 0) ^ 2)) =
        ∑ e ∈ s.discordantEdges,
          d⁻¹ * (q * c ^ 2 + (1 - q) * (incDegH q v s (s.deleteEdge e) 0 0) ^ 2) :=
      Finset.sum_congr rfl hcongr
    refine hsum_eq.trans ?_
    calc ∑ e ∈ s.discordantEdges,
          d⁻¹ * (q * c ^ 2 + (1 - q) * (incDegH q v s (s.deleteEdge e) 0 0) ^ 2)
        = d⁻¹ * ∑ e ∈ s.discordantEdges,
            (q * c ^ 2 + (1 - q) * (incDegH q v s (s.deleteEdge e) 0 0) ^ 2) := by
          rw [Finset.mul_sum]
      _ = d⁻¹ * (∑ e ∈ s.discordantEdges, q * c ^ 2 +
            ∑ e ∈ s.discordantEdges,
              (1 - q) * (incDegH q v s (s.deleteEdge e) 0 0) ^ 2) := by
          rw [Finset.sum_add_distrib]
      _ = d⁻¹ * ((s.discordantEdges.card : ℝ) * (q * c ^ 2) +
            (1 - q) * ∑ e ∈ s.discordantEdges,
              (incDegH q v s (s.deleteEdge e) 0 0) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ = q * c ^ 2 + (1 - q) / d *
            ∑ e ∈ s.discordantEdges, (incDegH q v s (s.deleteEdge e) 0 0) ^ 2 := by
          rw [← hd]
          field_simp
  rw [hexp]
  -- Pointwise bound on the deletion increment.
  have hpt : ∀ e ∈ s.discordantEdges,
      (incDegH q v s (s.deleteEdge e) 0 0) ^ 2 ≤
        2 * (if v ∈ e then (1 : ℝ) else 0) + 4 * r ^ 2 + 6 * al ^ 2 := by
    intro e he
    rw [incDegH_deleteEdge q s he v hN]
    set ind : ℝ := if v ∈ e then (1 : ℝ) else 0 with hind
    have hind0 : 0 ≤ ind := by rw [hind]; split_ifs <;> norm_num
    have hind1 : ind ≤ 1 := by rw [hind]; split_ifs <;> norm_num
    have hcabs : |c| ≤ r + al := by
      rw [hc]
      calc |(1 - q) * (r - al)| = |1 - q| * |r - al| := abs_mul _ _
        _ ≤ 1 * (r + al) := by
            gcongr
            · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - q)]; linarith
            · exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        _ = r + al := one_mul _
    have hx : -(if v ∈ e then (1 : ℝ) else 0) + al + c = -ind + al + c := by rw [hind]
    rw [hx]
    have h1 : (-ind + al + c) ^ 2 ≤ 2 * (-ind + al) ^ 2 + 2 * c ^ 2 := by
      nlinarith [sq_nonneg ((-ind + al) - c)]
    have h2 : (-ind + al) ^ 2 = (ind - al) ^ 2 := by ring
    have h3 : (ind - al) ^ 2 ≤ ind + al ^ 2 := by
      nlinarith [sq_nonneg (ind - al), hind0, hind1, hal0,
        sq_nonneg (ind - 1), sq_nonneg al]
    have h4 : c ^ 2 ≤ 2 * r ^ 2 + 2 * al ^ 2 := by
      have h5 : c ^ 2 ≤ (r + al) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcabs 2
      nlinarith [sq_nonneg (r - al)]
    nlinarith [h1, h2, h3, h4]
  -- Sum the pointwise bound.
  have hsum_le : ∑ e ∈ s.discordantEdges, (incDegH q v s (s.deleteEdge e) 0 0) ^ 2 ≤
      ∑ e ∈ s.discordantEdges, (2 * (if v ∈ e then (1 : ℝ) else 0) + 4 * r ^ 2 + 6 * al ^ 2) :=
    Finset.sum_le_sum hpt
  have hcount : ∑ e ∈ s.discordantEdges, (if v ∈ e then (1 : ℝ) else 0) = discRowSum s v := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_discordant_mem s v, discRowSum_eq_card_filter]
  have hsum_eval : ∑ e ∈ s.discordantEdges,
      (2 * (if v ∈ e then (1 : ℝ) else 0) + 4 * r ^ 2 + 6 * al ^ 2) =
      d * (2 * r + 4 * r ^ 2 + 6 * al ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcount, ← hd]
    have hdr : d * r = discRowSum s v := by
      rw [hr]
      field_simp [hdpos.ne']
    nlinarith [hdr]
  have hbound : ∑ e ∈ s.discordantEdges, (incDegH q v s (s.deleteEdge e) 0 0) ^ 2 ≤
      d * (2 * r + 4 * r ^ 2 + 6 * al ^ 2) := by
    calc ∑ e ∈ s.discordantEdges, (incDegH q v s (s.deleteEdge e) 0 0) ^ 2
        ≤ ∑ e ∈ s.discordantEdges,
            (2 * (if v ∈ e then (1 : ℝ) else 0) + 4 * r ^ 2 + 6 * al ^ 2) := hsum_le
      _ = d * (2 * r + 4 * r ^ 2 + 6 * al ^ 2) := hsum_eval
  have hr2 : r ^ 2 ≤ r := by nlinarith only [hr0, hr1]
  have hal_sq : al ^ 2 ≤ 4 / d := by
    have h4 : al ^ 2 = 4 / (N : ℝ) ^ 2 := by rw [hal2]; ring
    rw [h4, div_le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2) hdpos]
    rw [hd]
    have hCle : C ≤ (N : ℝ) ^ 2 := by rw [hCeq]; nlinarith
    nlinarith
  have hrN : r ≤ (N : ℝ) / d := by
    rw [hr]
    have hrow : discRowSum s v ≤ (N : ℝ) := (discRowSum_bounds s v).2
    exact div_le_div_of_nonneg_right hrow hdpos.le
  have hqc : q * c ^ 2 ≤ 2 * r ^ 2 + 2 * al ^ 2 := by
    have h1 : q * c ^ 2 ≤ c ^ 2 := by nlinarith [sq_nonneg c, hq0, hq1]
    have h2 : c ^ 2 ≤ 2 * r ^ 2 + 2 * al ^ 2 := by
      have h5 : c ^ 2 ≤ (r + al) ^ 2 := by
        rw [hc]
        calc ((1 - q) * (r - al)) ^ 2 = (1 - q) ^ 2 * (r - al) ^ 2 := by ring
          _ ≤ 1 * (r - al) ^ 2 := by
              gcongr
              nlinarith [hq0, hq1]
          _ ≤ (r + al) ^ 2 := by
              nlinarith [sq_nonneg (r - al), sq_nonneg (r + al), sq_nonneg (r + al - (r - al))]
      nlinarith [sq_nonneg (r - al)]
    linarith
  calc q * c ^ 2 + (1 - q) / d *
        ∑ e ∈ s.discordantEdges, (incDegH q v s (s.deleteEdge e) 0 0) ^ 2
      ≤ q * c ^ 2 + (1 - q) / d * (d * (2 * r + 4 * r ^ 2 + 6 * al ^ 2)) := by
        gcongr
    _ = q * c ^ 2 + (1 - q) * (2 * r + 4 * r ^ 2 + 6 * al ^ 2) := by
        field_simp
    _ ≤ (2 * r ^ 2 + 2 * al ^ 2) + (2 * r + 4 * r ^ 2 + 6 * al ^ 2) := by
        have h1q : 1 - q ≤ 1 := by linarith
        have hnonneg : 0 ≤ 2 * r + 4 * r ^ 2 + 6 * al ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right h1q hnonneg
        linarith
    _ = 2 * r + 6 * r ^ 2 + 8 * al ^ 2 := by ring
    _ ≤ 8 * r + 8 * al ^ 2 := by nlinarith [hr2]
    _ ≤ 8 * ((N : ℝ) / d) + 8 * (4 / d) := by
        have h8 : 8 * r ≤ 8 * ((N : ℝ) / d) := by linarith
        have hα : 8 * al ^ 2 ≤ 8 * (4 / d) := by linarith
        linarith
    _ ≤ 32 * (N : ℝ) / d := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h32 : (32 : ℝ) ≤ 16 * (N : ℝ) := by nlinarith
        have hdiv : 32 / d ≤ 16 * ((N : ℝ) / d) := by
          rw [show 16 * ((N : ℝ) / d) = 16 * (N : ℝ) / d by ring]
          exact div_le_div_of_nonneg_right h32 hdpos.le
        rw [show 8 * ((N : ℝ) / d) + 8 * (4 / d) = 8 * ((N : ℝ) / d) + 32 / d by ring]
        rw [show 32 * (N : ℝ) / d = 32 * ((N : ℝ) / d) by ring]
        have h16 : 8 * ((N : ℝ) / d) + 16 * ((N : ℝ) / d) = 24 * ((N : ℝ) / d) := by ring
        have h24 : 24 * ((N : ℝ) / d) ≤ 32 * ((N : ℝ) / d) := by
          have := mul_le_mul_of_nonneg_right (by norm_num : (24 : ℝ) ≤ 32)
            (by positivity : 0 ≤ (N : ℝ) / d)
          linarith
        linarith


/-- **Matrix form of the one-step second moment.** -/
theorem norm_expectMatrix_incDegH_sq_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (v : Fin N) (hN : 2 ≤ N) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => incDegH q v s t * incDegH q v s t)‖ ≤
      32 * (N : ℝ) / (s.discordantEdges.card : ℝ) := by
  set z : ℝ := OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
    (fun t => (incDegH q v s t 0 0) ^ 2) with hz
  have hmat : OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => incDegH q v s t * incDegH q v s t) = scalarMatrix z := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [OffendedVoterModel.Foundations.Probability.expectMatrix, scalarMatrix, Matrix.mul_apply,
      Fin.sum_univ_one, hz, sq, Matrix.of_apply]
    rfl
  rw [hmat]
  have hz0 : 0 ≤ z := OffendedVoterModel.Foundations.Probability.expect_nonneg _ (fun t => sq_nonneg _)
  calc ‖scalarMatrix z‖ ≤ |z| := norm_scalarMatrix_le z
    _ = z := abs_of_nonneg hz0
    _ ≤ 32 * (N : ℝ) / (s.discordantEdges.card : ℝ) :=
        expect_incDegH_sq_le q hq0 hq1 s hne v hN

/-- **Sharp predictable quadratic variation of the degree increment.** Off the stopping
region and above the density floor `p`, the cumulative conditional second moment is at most
`128 L/(p N η(1-η))`. -/
theorem norm_sum_expectMatrix_incDegH_sq_le_of_density {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {ε et γ γt p : ℝ} (hN : 2 ≤ N) (L : ℕ) (_s0 : State N)
    (ω : Fin (L + 1) → State N) (v : Fin N)
    (het0 : 0 < et) (het1 : et < 1) (hγ0 : 0 ≤ γ) (hγ : γ ≤ et * (1 - et))
    (hNbig : 1 / (et * (1 - et)) ≤ (N : ℝ))
    (hgood : ∀ n : Fin L, ¬ bootstrapStop q ε et γ γt N (ω n.castSucc) →
      GoodGraph N γ γt (ω n.castSucc))
    (hnear : ∀ n : Fin L, ¬ bootstrapStop q ε et γ γt N (ω n.castSucc) →
      ¬ NearBoundary N et (ω n.castSucc))
    (hdens : ∀ n : Fin L, ¬ bootstrapStop q ε et γ γt N (ω n.castSucc) →
      p ≤ edgeDensity N (ω n.castSucc))
    (hp : 0 < p) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
      (stoppedStep q hq0 hq1 (bootstrapStop q ε et γ γt N) (ω (Fin.castSucc n)))
      (fun t' => stoppedIncrement (bootstrapStop q ε et γ γt N) (incDegH q v)
          (ω (Fin.castSucc n)) t' *
        stoppedIncrement (bootstrapStop q ε et γ γt N) (incDegH q v)
          (ω (Fin.castSucc n)) t')‖
    ≤ 128 * (L : ℝ) / (p * (N : ℝ) * (et * (1 - et))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hetpos : 0 < et * (1 - et) := mul_pos het0 (by linarith)
  have hden : 0 < p * (N : ℝ) * (et * (1 - et)) := by positivity
  have hterm : ∀ n : Fin L,
      (if bootstrapStop q ε et γ γt N (ω n.castSucc) then 0
       else 32 * (N : ℝ) / ((ω n.castSucc).discordantEdges.card : ℝ)) ≤
        128 / (p * (N : ℝ) * (et * (1 - et))) := by
    intro n
    by_cases hs : bootstrapStop q ε et γ γt N (ω n.castSucc)
    · rw [ite_eq_left hs]
      positivity
    · rw [ite_eq_right hs]
      have hd : (ω n.castSucc).discordantEdges.card ≥
          edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * et * (1 - et) / 4 :=
        discCard_ge_of_goodGraph_not_nearBoundary (hgood n hs) (hnear n hs) het0.le hγ0
          hγ hN hNbig
      have hdpos : (0 : ℝ) < ((ω n.castSucc).discordantEdges.card : ℝ) := by
        have h1 : 0 < edgeDensity N (ω n.castSucc) := by
          have := hdens n hs
          linarith
        have h2 : 0 < edgeDensity N (ω n.castSucc) * (N : ℝ) ^ 2 * et * (1 - et) / 4 := by
          positivity
        linarith
      have hdge : ((ω n.castSucc).discordantEdges.card : ℝ) ≥
          p * (N : ℝ) ^ 2 * (et * (1 - et)) / 4 := by
        have hle := hdens n hs
        nlinarith [hd, hp.le, hetpos.le]
      rw [div_le_div_iff₀ hdpos hden]
      nlinarith [hdge, hp.le, hNpos.le, hetpos.le]
  calc _ ≤ ∑ n : Fin L,
        (if bootstrapStop q ε et γ γt N (ω n.castSucc) then 0
         else 32 * (N : ℝ) / ((ω n.castSucc).discordantEdges.card : ℝ)) := by
        refine norm_sum_expectMatrix_le_of_step
          (K := stoppedStep q hq0 hq1 (bootstrapStop q ε et γ γt N))
          (Y := fun (_ : Fin L) (s t' : State N) =>
            stoppedIncrement (bootstrapStop q ε et γ γt N) (incDegH q v) s t')
          (b := fun s : State N =>
            if bootstrapStop q ε et γ γt N s then 0
            else 32 * (N : ℝ) / (s.discordantEdges.card : ℝ)) ?_ ω
        intro n s
        by_cases hs : bootstrapStop q ε et γ γt N s
        · have hzero : (fun t' => stoppedIncrement (bootstrapStop q ε et γ γt N)
              (incDegH q v) s t' *
              stoppedIncrement (bootstrapStop q ε et γ γt N) (incDegH q v) s t') =
              fun _ => 0 := by
            funext t'
            rw [stoppedIncrement_of_stop hs]
            simp
          rw [hzero, OffendedVoterModel.Foundations.Probability.expectMatrix_const]
          simp [hs]
        · rw [stoppedStep_of_not_stop q hq0 hq1 hs]
          simp only [stoppedIncrement_of_not_stop hs]
          rw [ite_eq_right hs]
          exact norm_expectMatrix_incDegH_sq_le q hq0 hq1 s
            (discordantEdges_nonempty_of_not_bootstrapStop hs) v hN
    _ ≤ ∑ _n : Fin L, 128 / (p * (N : ℝ) * (et * (1 - et))) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = 128 * (L : ℝ) / (p * (N : ℝ) * (et * (1 - et))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Freedman application D with the sharp predictable variation.** -/
theorem mass_eventDegH_le_var {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt : ℝ} (hF : External.DiscreteMatrixFreedmanStatement) (v : Fin N)
    (L : ℕ) (s0 : State N) {RD V t : ℝ} (hRD : 0 ≤ RD)
    (hjump : ∀ s t' : State N, ¬ bootstrapStop q ε η γ γt N s →
      t' ∈ (stepPMF q hq0 hq1 s).support → ‖incDegH q v s t'‖ ≤ RD)
    (hV : 0 ≤ V) (ht : 0 < t)
    (hvar : ∀ ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N) (ω (Fin.castSucc n)))
        (fun t' => stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω (Fin.castSucc n)) t' *
          stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
            (ω (Fin.castSucc n)) t')‖ ≤ V) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        t ≤ ‖∑ n : Fin L, stoppedIncrement (bootstrapStop q ε η γ γt N) (incDegH q v)
          (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) / (2 * (V + RD * t / 3))) := by
  have h := mass_freedman_stopped_tail_le_var (d := 1) hF
    (witnessDegH v RD hRD hjump) L s0 hV ht hvar
  norm_num at h
  exact h

end OffendedVoterModel.Proof
