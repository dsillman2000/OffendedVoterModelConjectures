module

public import OffendedVoterModel.Proof.EpochGenerator

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Contraction form of the `μ φ` generator and quadratic-variation bound

Rewrites the one-step conditional drift of `μ φ_i` in contraction form by
splitting `L φ = (N p) φ + ΔL φ`, and gives a coordinatewise bound on the
quadratic-variation drift term on a good graph.
-/

/-- **The `μ φ` generator identity in contraction form.** The conditional drift of
`μ φ_i` is the contraction term `−(q p N/(2d)) μ φ_i`, the `deltaL` error, and the
quadratic-variation drift. -/
theorem expect_stepPMF_muPhi_contraction {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) (hN : 0 < N) (i : Fin N) :
    OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
      (fun t => stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i) =
      -(q * edgeDensity N s * (N : ℝ) / (2 * (s.discordantEdges.card : ℝ))) *
          (stateMeanSpin s * statePhiVec s i) -
        (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
          ((OffendedVoterModel.Proof.SpinProduct.deltaL (adjMatrix s) (edgeDensity N s) *ᵥ
            statePhiVec s) i) +
        ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
          (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)) := by
  rw [expect_stepPMF_muPhi q hq0 hq1 s hne hN i]
  have hL := congrFun (OffendedVoterModel.Proof.graphLaplacian_mulVec_statePhiVec s hN) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hL
  rw [hL]
  ring

private theorem discDeg_le_degree_muPhi {N : ℕ} (s : State N) (v : Fin N) :
    discDeg s v ≤ (s.toSimpleGraph.degree v : ℝ) := by
  unfold discDeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact_mod_cast (show (s.discordantEdges.filter (fun e => v ∈ e)).card ≤
      (s.toSimpleGraph.neighborFinset v).card by
    have hsub : s.discordantEdges.filter (fun e => v ∈ e) ⊆
        (s.toSimpleGraph.neighborFinset v).image (fun j => s(v, j)) := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heD, hv⟩
      have heE : e ∈ s.edges := (Finset.mem_filter.mp heD).1
      revert heE hv
      refine Sym2.ind (fun a b => ?_) e
      intro hv heE
      rw [Finset.mem_image]
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · refine ⟨b, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact heE
      · refine ⟨a, ?_, Sym2.eq_swap⟩
        rw [SimpleGraph.mem_neighborFinset]
        simpa [State.toSimpleGraph, Sym2.eq_swap] using heE
    exact (Finset.card_le_card hsub).trans Finset.card_image_le)

private theorem edgeDensity_le_one {N : ℕ} (s : State N) :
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

/-- **Coordinatewise bound for the `μ φ` quadratic-variation drift.** -/
theorem abs_muPhi_drift_le {N : ℕ} {q γ γt : ℝ} {s : State N}
    (hN : 0 < N) (h : GoodGraph N γ γt s) (hp : 0 ≤ edgeDensity N s)
    (hγt : 0 ≤ γt) (hq0 : 0 ≤ q) (i : Fin N) :
    |((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
      (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))| ≤
      2 * q * (1 + γt) / (s.discordantEdges.card : ℝ) + 4 * q / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hd0 : s.discordantEdges.card = 0
  · simp only [hd0, Nat.cast_zero, mul_zero, div_zero, zero_mul, abs_zero, zero_add]
    positivity
  · have hdpos : (0 : ℝ) < (s.discordantEdges.card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hcoeff_nonneg : 0 ≤ (2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ)) := by positivity
    have hdisc_nonneg : 0 ≤ discDeg s i := by
      unfold discDeg
      positivity
    have hdeg : (s.toSimpleGraph.degree i : ℝ) ≤
        edgeDensity N s * ((N : ℝ) - 1) + γt * edgeDensity N s * (N : ℝ) := by
      have hb := (abs_le.mp (h.degree_bound i)).2
      linarith
    have hdisc_le : discDeg s i ≤ (1 + γt) * edgeDensity N s * (N : ℝ) := by
      calc
        discDeg s i ≤ (s.toSimpleGraph.degree i : ℝ) := discDeg_le_degree_muPhi s i
        _ ≤ edgeDensity N s * ((N : ℝ) - 1) + γt * edgeDensity N s * (N : ℝ) := hdeg
        _ ≤ edgeDensity N s * (N : ℝ) + γt * edgeDensity N s * (N : ℝ) := by nlinarith
        _ = (1 + γt) * edgeDensity N s * (N : ℝ) := by ring
    have hp1 : edgeDensity N s ≤ 1 := edgeDensity_le_one s
    have hdisc_le' : discDeg s i ≤ (1 + γt) * (N : ℝ) := by
      calc
        discDeg s i ≤ (1 + γt) * edgeDensity N s * (N : ℝ) := hdisc_le
        _ ≤ (1 + γt) * 1 * (N : ℝ) := by gcongr
        _ = (1 + γt) * (N : ℝ) := by ring
    have habs_sub :
        |discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)| ≤
          (1 + γt) * (N : ℝ) + (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ) := by
      calc
        |discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)|
            ≤ |discDeg s i| + |(2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)| := abs_sub _ _
        _ = discDeg s i + (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ) := by
            rw [abs_of_nonneg hdisc_nonneg, abs_of_nonneg (by positivity)]
        _ ≤ (1 + γt) * (N : ℝ) + (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ) := by linarith
    calc
      |((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
          (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))|
          = ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
              |discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)| := by
            rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
      _ ≤ ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
            ((1 + γt) * (N : ℝ) + (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)) := by
            exact mul_le_mul_of_nonneg_left habs_sub hcoeff_nonneg
      _ = 2 * q * (1 + γt) / (s.discordantEdges.card : ℝ) + 4 * q / (N : ℝ) ^ 2 := by
            field_simp [hNpos.ne', hdpos.ne']
            ring

end OffendedVoterModel.Proof
