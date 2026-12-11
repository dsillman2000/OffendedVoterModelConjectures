module

public import OffendedVoterModel.Proof.EpochMartingaleVariance

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Uniform jump bound and conditional second moment for the mean-phi increment
-/

set_option maxHeartbeats 4000000 in
/-- **Uniform jump bound for the mean-phi increment off the stopping region.** Using
`d >= εN²η(1−η)/4` and `‖Lφ‖_∞ <= 4N`, the increment is `O(1/(εη(1−η)))`. -/
theorem norm_incMuPhi_le_uniform {N : ℕ} {q γ γt ε η : ℝ} {s t : State N}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hs : ¬ bootstrapStop q ε η γ γt N s)
    (ht : t ∈ (stepPMF q hq0 hq1 s).support) (i : Fin N) :
    ‖incMuPhi q i s t‖ ≤ 14 * (ε * η * (1 - η))⁻¹ := by
  let _ := ht
  have hnotSparse : ¬ Sparse N ε s := fun h => hs (Or.inr (Or.inl h))
  have hnotNear : ¬ NearBoundary N η s := fun h => hs (Or.inr (Or.inr (Or.inl h)))
  have hgood : GoodGraph N γ γt s := by
    by_contra hng
    exact hs (Or.inr (Or.inr (Or.inr hng)))
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hp_ge : ε ≤ edgeDensity N s := by
    have h1 : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hnotSparse
    unfold edgeDensity
    rwa [le_div_iff₀ hCpos]
  have hp_le : edgeDensity N s ≤ 1 := by
    unfold edgeDensity
    rw [div_le_one hCpos]
    have hsub : s.edges ⊆ s.toSimpleGraph.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset]
      cases e using Sym2.ind with
      | _ u v => exact he
    have h1 : s.edges.card ≤ s.toSimpleGraph.edgeFinset.card := Finset.card_le_card hsub
    have h2 : s.toSimpleGraph.edgeFinset.card ≤ Nat.choose N 2 := by
      simpa using SimpleGraph.card_edgeFinset_le_card_choose_two (G := s.toSimpleGraph)
    exact_mod_cast h1.trans h2
  have hε1 : ε ≤ 1 := hp_ge.trans hp_le
  have h1mη : (0 : ℝ) < 1 - η := by linarith
  have hprod_pos : (0 : ℝ) < ε * η * (1 - η) := by positivity
  have hprod_le1 : ε * η * (1 - η) ≤ 1 := by
    have hη1mη : η * (1 - η) ≤ 1 := by nlinarith
    nlinarith
  have hinv_ge1 : 1 ≤ (ε * η * (1 - η))⁻¹ := by
    rw [one_le_inv₀ hprod_pos]
    exact hprod_le1
  have hd_ge_p := discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ hN hNbig
  have hfac_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
  have hd_ge : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤ (s.discordantEdges.card : ℝ) := by
    calc ε * (N : ℝ) ^ 2 * η * (1 - η) / 4
        = ε * ((N : ℝ) ^ 2 * η * (1 - η) / 4) := by ring
      _ ≤ edgeDensity N s * ((N : ℝ) ^ 2 * η * (1 - η) / 4) :=
          mul_le_mul_of_nonneg_right hp_ge hfac_nonneg
      _ = edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by ring
      _ ≤ (s.discordantEdges.card : ℝ) := hd_ge_p
  have hd : (0 : ℝ) < (s.discordantEdges.card : ℝ) := by
    have hpos : (0 : ℝ) < ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
    linarith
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
  have hlap : |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤
      4 * (N : ℝ) :=
    abs_laplacian_mulVec_statePhiVec_le s hNpos i
  have hdd : discDeg s i ≤ (s.discordantEdges.card : ℝ) := discDeg_le_discCard s i
  have hdd0 : 0 ≤ discDeg s i := by
    unfold discDeg
    positivity
  have hcoef : 0 ≤ q / (2 * (s.discordantEdges.card : ℝ)) :=
    div_nonneg hq0 (by positivity)
  have hcoef2 : 0 ≤ (2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ)) :=
    div_nonneg (by positivity) (by positivity)
  have hxdef : incMuPhi q i s t 0 0 =
      stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
      + (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i
      - ((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
        (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)) := by
    simp [incMuPhi, scalarMatrix]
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
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤
      8 * (ε * η * (1 - η))⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hcoef]
    have hq_le : q / (2 * (s.discordantEdges.card : ℝ)) ≤
        1 / (2 * (s.discordantEdges.card : ℝ)) :=
      div_le_div_of_nonneg_right hq1 (by positivity)
    have hmul1 : q / (2 * (s.discordantEdges.card : ℝ)) * |stateMeanSpin s| ≤
        1 / (2 * (s.discordantEdges.card : ℝ)) := by
      have := mul_le_mul hq_le hmu_s (abs_nonneg _) (by positivity)
      simpa using this
    have hmul2 : q / (2 * (s.discordantEdges.card : ℝ)) * |stateMeanSpin s| *
        |(OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i| ≤
        (1 / (2 * (s.discordantEdges.card : ℝ))) * (4 * (N : ℝ)) :=
      mul_le_mul hmul1 hlap (abs_nonneg _) (by positivity)
    refine hmul2.trans ?_
    have heq : (1 / (2 * (s.discordantEdges.card : ℝ))) * (4 * (N : ℝ)) =
        2 * (N : ℝ) / (s.discordantEdges.card : ℝ) := by
      field_simp
      ring
    rw [heq]
    calc 2 * (N : ℝ) / (s.discordantEdges.card : ℝ)
        ≤ 2 * (N : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) / 4) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hd_ge
      _ = 8 / (ε * η * (1 - η) * (N : ℝ)) := by
          field_simp
          ring
      _ ≤ 8 / (ε * η * (1 - η)) := by
          apply div_le_div_of_nonneg_left (by positivity) hprod_pos
          nlinarith [hprod_pos, hN2]
      _ = 8 * (ε * η * (1 - η))⁻¹ := by
          rw [div_eq_mul_inv]
  have h3 : |((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
      (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ))| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hcoef2]
    have hinner : |discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)| ≤
        (s.discordantEdges.card : ℝ) + (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ) := by
      set y := (s.discordantEdges.card : ℝ) / (N : ℝ) with hy
      have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg hd.le hNposR.le
      have h2y : (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ) = 2 * y := by
        rw [hy]; ring
      rw [h2y, abs_le]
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
    have hprod2 : (2 * q / (N : ℝ)) * (1 + 2 / (N : ℝ)) ≤ ((2 : ℝ) / (N : ℝ)) * 2 :=
      mul_le_mul hqN hone (by positivity) (by positivity)
    have hfin : ((2 : ℝ) / (N : ℝ)) * 2 ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNposR]
      nlinarith [hN2]
    linarith [hprod, hprod2, hfin]
  have htri1 := abs_sub
    (stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i
      + (q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
        (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i)
    (((2 * q) / ((N : ℝ) * (s.discordantEdges.card : ℝ))) *
      (discDeg s i - (2 * (s.discordantEdges.card : ℝ)) / (N : ℝ)))
  have htri2 := abs_add_le
    (stateMeanSpin t * statePhiVec t i - stateMeanSpin s * statePhiVec s i)
    ((q / (2 * (s.discordantEdges.card : ℝ))) * stateMeanSpin s *
      (OffendedVoterModel.Proof.SpinProduct.graphLaplacian (adjMatrix s) *ᵥ statePhiVec s) i)
  linarith [htri1, htri2, h1, h2, h3, hinv_ge1]

/-- **Conditional second moment of the mean-phi increment.** -/
theorem norm_expectMatrix_incMuPhi_sq_le {N : ℕ} {q γ γt ε η : ℝ} {s : State N}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hs : ¬ bootstrapStop q ε η γ γt N s) (i : Fin N) :
    ‖OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s)
      (fun t => incMuPhi q i s t * incMuPhi q i s t)‖ ≤
      (14 * (ε * η * (1 - η))⁻¹) ^ 2 := by
  refine norm_expectMatrix_le_of_bound (stepPMF q hq0 hq1 s)
    (fun t => incMuPhi q i s t * incMuPhi q i s t)
    ((14 * (ε * η * (1 - η))⁻¹) ^ 2) ?_
  intro t ht
  have h1mη : (0 : ℝ) < 1 - η := by linarith
  have hbound : ‖incMuPhi q i s t‖ ≤ 14 * (ε * η * (1 - η))⁻¹ :=
    norm_incMuPhi_le_uniform hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig hs ht i
  calc ‖incMuPhi q i s t * incMuPhi q i s t‖
      ≤ ‖incMuPhi q i s t‖ * ‖incMuPhi q i s t‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (14 * (ε * η * (1 - η))⁻¹) * (14 * (ε * η * (1 - η))⁻¹) := by
        exact mul_le_mul hbound hbound (norm_nonneg _) (by positivity)
    _ = (14 * (ε * η * (1 - η))⁻¹) ^ 2 := by ring

/-- **Path-level scaled `V_μφ`.** With the drift-equation scaling
`c = (1−q)/(qN)`, the cumulative conditional second moment of the scaled mean-phi
increment is at most `L * c^2 * (14/(εη(1−η)))^2`. -/
theorem norm_sum_scaled_incMuPhi_sq_le {N : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≠ 0) (hN : 2 ≤ N) (hε0 : 0 < ε)
    (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (L : ℕ) (ω : Fin (L + 1) → State N) (i : Fin N)
    (hactive : ∀ n : Fin L,
      ¬ bootstrapStop q ε η γ γt N (ω n.castSucc)) :
    ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
        (stepPMF q hq0 hq1 (ω n.castSucc))
        (fun t' => ((1 - q) / (q * (N : ℝ))) • (incMuPhi q i (ω n.castSucc) t') *
          ((1 - q) / (q * (N : ℝ))) • (incMuPhi q i (ω n.castSucc) t'))‖ ≤
      (L : ℝ) * ((1 - q) / (q * (N : ℝ))) ^ 2 * (14 * (ε * η * (1 - η))⁻¹) ^ 2 := by
  let _ := hq
  set c : ℝ := (1 - q) / (q * (N : ℝ))
  have hc_sq : 0 ≤ c ^ 2 := sq_nonneg c
  calc ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix
          (stepPMF q hq0 hq1 (ω n.castSucc))
          (fun t' => c • (incMuPhi q i (ω n.castSucc) t') *
            c • (incMuPhi q i (ω n.castSucc) t'))‖
      ≤ ∑ n : Fin L, ‖OffendedVoterModel.Foundations.Probability.expectMatrix
          (stepPMF q hq0 hq1 (ω n.castSucc))
          (fun t' => c • (incMuPhi q i (ω n.castSucc) t') *
            c • (incMuPhi q i (ω n.castSucc) t'))‖ := norm_sum_le _ _
    _ ≤ ∑ _n : Fin L, c ^ 2 * (14 * (ε * η * (1 - η))⁻¹) ^ 2 := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hfun : (fun t' => c • (incMuPhi q i (ω n.castSucc) t') *
              c • (incMuPhi q i (ω n.castSucc) t')) =
            (fun t' => c ^ 2 • (incMuPhi q i (ω n.castSucc) t' *
              incMuPhi q i (ω n.castSucc) t')) := by
          ext t' a b
          simp [sq, mul_assoc]
        rw [hfun]
        have hexp : OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
              (fun t' => c ^ 2 • (incMuPhi q i (ω n.castSucc) t' *
                incMuPhi q i (ω n.castSucc) t')) =
            c ^ 2 • OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 (ω n.castSucc))
              (fun t' => incMuPhi q i (ω n.castSucc) t' *
                incMuPhi q i (ω n.castSucc) t') := by
          rw [OffendedVoterModel.Foundations.Probability.expectMatrix_eq_sum,
            OffendedVoterModel.Foundations.Probability.expectMatrix_eq_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [smul_comm]
        rw [hexp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_sq]
        have hstep := norm_expectMatrix_incMuPhi_sq_le hq0 hq1 hN hε0 hη0 hη1 hγ0 hγ hNbig
          (hactive n) i
        exact mul_le_mul_of_nonneg_left hstep hc_sq
    _ = (L : ℝ) * c ^ 2 * (14 * (ε * η * (1 - η))⁻¹) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, mul_assoc]

end OffendedVoterModel.Proof
