module

public import OffendedVoterModel.Proof.EpochDriftSum

open scoped BigOperators Matrix Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# Operator-norm bound for the `E_good` drift sum

Bounds the aggregate `E_good` error sum over an epoch of length `L` by
`O((γ + 1/N) L / (ε η (1 - η) N))`.
-/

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

private theorem eps_le_edgeDensity_of_not_sparse {N : ℕ} {ε : ℝ} {s : State N}
    (hN : 2 ≤ N) (hns : ¬ Sparse N ε s) :
    ε ≤ edgeDensity N s := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hns
  unfold edgeDensity
  exact (le_div_iff₀ hCpos).mpr hge

/-- **The `E_good` sum is `O((γ + 1/N) L/(ε η (1−η) N))`.** -/
theorem norm_sum_driftEgood_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (ω : Fin (L + 1) → State N)
    (hgood : ∀ n : Fin L, GoodGraph N γ γt (ω n.castSucc))
    (hact : ∀ n : Fin L, ¬ bootstrapStop q ε η γ γt N (ω n.castSucc)) :
    ‖∑ n : Fin L,
        ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
          driftEgood (ω n.castSucc)‖ ≤
      (L : ℝ) * (16 * (1 - q) * (γ + 1 / (N : ℝ)) /
        (ε * η * (1 - η) * (N : ℝ))) := by
  have _ := hq0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hterm : ∀ n : Fin L,
      ‖((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
          driftEgood (ω n.castSucc)‖ ≤
        16 * (1 - q) * (γ + 1 / (N : ℝ)) / (ε * η * (1 - η) * (N : ℝ)) := by
    intro n
    set s := ω n.castSucc
    have hns : ¬ Sparse N ε s := fun h => hact n (Or.inr (Or.inl h))
    have hnb : ¬ NearBoundary N η s := fun h => hact n (Or.inr (Or.inr (Or.inl h)))
    have hp_ge : ε ≤ edgeDensity N s := eps_le_edgeDensity_of_not_sparse hN hns
    have hp_le : edgeDensity N s ≤ 1 := edgeDensity_le_one s
    have hd_ge_p : edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
        (s.discordantEdges.card : ℝ) :=
      discCard_ge_of_goodGraph_not_nearBoundary (hgood n) hnb hη.le hγ0 hγ hN hNbig
    have hd_ge : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤ (s.discordantEdges.card : ℝ) := by
      have hmul : ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 ≤
          edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by
        have hpos : 0 ≤ (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
        have h1 : ε * ((N : ℝ) ^ 2 * η * (1 - η) / 4) ≤
            edgeDensity N s * ((N : ℝ) ^ 2 * η * (1 - η) / 4) :=
          mul_le_mul_of_nonneg_right hp_ge hpos
        linarith
      exact hmul.trans hd_ge_p
    have hlb_pos : 0 < ε * (N : ℝ) ^ 2 * η * (1 - η) / 4 := by positivity
    have hd_pos : (0 : ℝ) < (s.discordantEdges.card : ℝ) := hlb_pos.trans_le hd_ge
    have hcoeff_nonneg : 0 ≤ (1 - q) / (s.discordantEdges.card : ℝ) :=
      div_nonneg h1q hd_pos.le
    have hE_le : ‖driftEgood s‖ ≤ 4 * (γ + 1 / (N : ℝ)) * (N : ℝ) := by
      have h1 := norm_driftEgood_le hN (hgood n) hγ0
      have hpos : 0 ≤ 4 * (γ + 1 / (N : ℝ)) := by positivity
      have h2 : 4 * (γ + 1 / (N : ℝ)) * edgeDensity N s ≤ 4 * (γ + 1 / (N : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hp_le hpos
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
        rw [div_div_eq_mul_div, mul_comm]
      rwa [h2] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nonneg]
    calc (1 - q) / (s.discordantEdges.card : ℝ) * ‖driftEgood s‖
        ≤ (4 * (1 - q) / (ε * (N : ℝ) ^ 2 * η * (1 - η))) *
            (4 * (γ + 1 / (N : ℝ)) * (N : ℝ)) :=
          mul_le_mul hcoeff_le hE_le (norm_nonneg _) (by positivity)
      _ = 16 * (1 - q) * (γ + 1 / (N : ℝ)) / (ε * η * (1 - η) * (N : ℝ)) := by
          field_simp
          ring
  calc ‖∑ n : Fin L,
          ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            driftEgood (ω n.castSucc)‖
      ≤ ∑ n : Fin L,
          ‖((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) •
            driftEgood (ω n.castSucc)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n : Fin L,
          (16 * (1 - q) * (γ + 1 / (N : ℝ)) / (ε * η * (1 - η) * (N : ℝ))) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = (L : ℝ) * (16 * (1 - q) * (γ + 1 / (N : ℝ)) /
          (ε * η * (1 - η) * (N : ℝ))) := by
        simp

end OffendedVoterModel.Proof
