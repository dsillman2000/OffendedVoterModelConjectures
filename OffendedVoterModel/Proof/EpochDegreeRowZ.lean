module

public import OffendedVoterModel.Proof.EpochDegreeMuPhi

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Deterministic bounds on the `Y_v` and global `E_A` terms of the discordant-degree drift

Bounds the gated `Y_v` row term and the gated global `E_A` residual in the L8 row-sum
decomposition (`discRowSum_decomp`) directly from the per-step row-wise `ℓ¹–ℓ∞` bounds
(`abs_Y_le`, `abs_EA_phi_le`) and the discordant-edge density floor
(`discCard_ge_of_goodGraph_not_nearBoundary`), achieving the `O((1 - q) L / (N η (1 - η)))`
scale needed by the epoch schedule.
-/

private lemma edgeDensity_pos_of_not_sparse {N : ℕ} {ε : ℝ} {s : State N}
    (hN : 2 ≤ N) (hε0 : 0 < ε) (hns : ¬ Sparse N ε s) :
    0 < edgeDensity N s := by
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hge : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := not_lt.mp hns
  have hp_ge : ε ≤ edgeDensity N s := by
    unfold edgeDensity
    exact (le_div_iff₀ hCpos).mpr hge
  exact lt_of_lt_of_le hε0 hp_ge

private lemma pN_div_discCard_le {N : ℕ} {γ γt ε η : ℝ} {s : State N}
    (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (hnotSparse : ¬ Sparse N ε s) (hnotNear : ¬ NearBoundary N η s)
    (hgood : GoodGraph N γ γt s) :
    edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ) ≤
      4 / ((N : ℝ) * η * (1 - η)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hp_pos : 0 < edgeDensity N s := edgeDensity_pos_of_not_sparse hN hε0 hnotSparse
  have hd_ge : (s.discordantEdges.card : ℝ) ≥
      edgeDensity N s * (N : ℝ) ^ 2 * η * (1 - η) / 4 :=
    discCard_ge_of_goodGraph_not_nearBoundary hgood hnotNear hη0.le hγ0 hγ hN hNbig
  have hd_pos : (0 : ℝ) < (s.discordantEdges.card : ℝ) :=
    lt_of_lt_of_le (by positivity) hd_ge
  rw [div_le_div_iff₀ hd_pos (by positivity)]
  nlinarith

/-- **The `Y_v` sum is `O((1−q)L/(Nη))`.** -/
theorem abs_sum_gated_Y_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (ω : Fin (L + 1) → State N) (v : Fin N) :
    |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          ((1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
              OffendedVoterModel.Proof.SpinProduct.onesVec N) v
            - (1 / 2) * spinVec (ω n.castSucc) v *
                ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v)|
      ≤ 4 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η)) := by
  let _ := hq0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hterm : ∀ n : Fin L,
      |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
       else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
         ((1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
             OffendedVoterModel.Proof.SpinProduct.onesVec N) v
           - (1 / 2) * spinVec (ω n.castSucc) v *
               ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v)| ≤
        4 * (1 - q) * (2 + γt) / ((N : ℝ) * η * (1 - η)) := by
    intro n
    set s := ω n.castSucc
    by_cases hs : bootstrapStop q ε η γ γt N s
    · simp only [hs, ↓reduceIte, abs_zero]
      positivity
    · simp only [hs, ↓reduceIte]
      have hnotSparse : ¬ Sparse N ε s := fun h => hs (Or.inr (Or.inl h))
      have hnotNear : ¬ NearBoundary N η s := fun h => hs (Or.inr (Or.inr (Or.inl h)))
      have hgood : GoodGraph N γ γt s :=
        not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
      have hY : |(1 / 2 : ℝ) * ((adjPerturb s) *ᵥ
            OffendedVoterModel.Proof.SpinProduct.onesVec N) v
          - (1 / 2 : ℝ) * spinVec s v * ((adjPerturb s) *ᵥ spinVec s) v| ≤
          (2 + γt) * edgeDensity N s * (N : ℝ) := by
        have h1 : (1 / 2 : ℝ) * ((adjPerturb s) *ᵥ
              OffendedVoterModel.Proof.SpinProduct.onesVec N) v
            - (1 / 2 : ℝ) * spinVec s v * ((adjPerturb s) *ᵥ spinVec s) v =
          (1 / 2 : ℝ) * (((adjPerturb s) *ᵥ
              OffendedVoterModel.Proof.SpinProduct.onesVec N) v
            - spinVec s v * ((adjPerturb s) *ᵥ spinVec s) v) := by ring
        rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        linarith [abs_Y_le hgood v]
      have hratio := pN_div_discCard_le hN hε0 hη0 hη1 hγ0 hγ hNbig hnotSparse hnotNear hgood
      rw [abs_mul, abs_of_nonneg (div_nonneg h1q (Nat.cast_nonneg _))]
      calc ((1 - q) / (s.discordantEdges.card : ℝ)) *
            |(1 / 2 : ℝ) * ((adjPerturb s) *ᵥ
                OffendedVoterModel.Proof.SpinProduct.onesVec N) v
              - (1 / 2 : ℝ) * spinVec s v * ((adjPerturb s) *ᵥ spinVec s) v|
          ≤ ((1 - q) / (s.discordantEdges.card : ℝ)) *
              ((2 + γt) * edgeDensity N s * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hY (div_nonneg h1q (Nat.cast_nonneg _))
        _ = (1 - q) * (2 + γt) *
              (edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ)) := by ring
        _ ≤ (1 - q) * (2 + γt) * (4 / ((N : ℝ) * η * (1 - η))) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 4 * (1 - q) * (2 + γt) / ((N : ℝ) * η * (1 - η)) := by ring
  calc |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
          ((1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
              OffendedVoterModel.Proof.SpinProduct.onesVec N) v
            - (1 / 2) * spinVec (ω n.castSucc) v *
                ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v)|
      ≤ ∑ n : Fin L,
        |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
         else ((1 - q) / ((ω n.castSucc).discordantEdges.card : ℝ)) *
           ((1 / 2) * ((adjPerturb (ω n.castSucc)) *ᵥ
               OffendedVoterModel.Proof.SpinProduct.onesVec N) v
             - (1 / 2) * spinVec (ω n.castSucc) v *
                 ((adjPerturb (ω n.castSucc)) *ᵥ spinVec (ω n.castSucc)) v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n : Fin L, (4 * (1 - q) * (2 + γt) / ((N : ℝ) * η * (1 - η))) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = 4 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η)) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

/-- **The global `E_A` residual is `O((1−q)L/(Nη))`.** -/
theorem abs_sum_gated_globalEA_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (ω : Fin (L + 1) → State N) :
    |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / (2 * (N : ℝ) *
            ((ω n.castSucc).discordantEdges.card : ℝ))) *
          ((statePhiVec (ω n.castSucc) ⬝ᵥ
              ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)))
            + 2 * stateMeanSpin (ω n.castSucc) *
              (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))))|
      ≤ 16 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η)) := by
  let _ := hq0
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hterm : ∀ n : Fin L,
      |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
       else ((1 - q) / (2 * (N : ℝ) *
           ((ω n.castSucc).discordantEdges.card : ℝ))) *
         ((statePhiVec (ω n.castSucc) ⬝ᵥ
             ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)))
           + 2 * stateMeanSpin (ω n.castSucc) *
             (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
               ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))))| ≤
        16 * (1 - q) * (2 + γt) / ((N : ℝ) * η * (1 - η)) := by
    intro n
    set s := ω n.castSucc
    by_cases hs : bootstrapStop q ε η γ γt N s
    · simp only [hs, ↓reduceIte, abs_zero]
      positivity
    · simp only [hs, ↓reduceIte]
      have hnotSparse : ¬ Sparse N ε s := fun h => hs (Or.inr (Or.inl h))
      have hnotNear : ¬ NearBoundary N η s := fun h => hs (Or.inr (Or.inr (Or.inl h)))
      have hgood : GoodGraph N γ γt s :=
        not_not.mp fun h => hs (Or.inr (Or.inr (Or.inr h)))
      have hp_pos : 0 < edgeDensity N s := edgeDensity_pos_of_not_sparse hN hε0 hnotSparse
      have hφEAφ : |statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)| ≤
          4 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by
        calc |statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)|
            = |∑ v : Fin N, statePhiVec s v * ((adjPerturb s) *ᵥ statePhiVec s) v| := rfl
          _ ≤ ∑ v : Fin N, |statePhiVec s v * ((adjPerturb s) *ᵥ statePhiVec s) v| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ v : Fin N, |statePhiVec s v| * |((adjPerturb s) *ᵥ statePhiVec s) v| := by
              simp_rw [abs_mul]
          _ ≤ ∑ _v : Fin N, (2 * (2 * (2 + γt) * edgeDensity N s * (N : ℝ))) := by
              refine Finset.sum_le_sum fun v _ => ?_
              exact mul_le_mul (abs_statePhiVec_le s hNpos_nat v) (abs_EA_phi_le hgood v)
                (abs_nonneg _) (by norm_num)
          _ = 4 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ]
              ring
      have h1EAφ : |OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
            ((adjPerturb s) *ᵥ statePhiVec s)| ≤
          2 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by
        calc |OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)|
            = |∑ v : Fin N, (1 : ℝ) * ((adjPerturb s) *ᵥ statePhiVec s) v| := rfl
          _ = |∑ v : Fin N, ((adjPerturb s) *ᵥ statePhiVec s) v| := by simp
          _ ≤ ∑ v : Fin N, |((adjPerturb s) *ᵥ statePhiVec s) v| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _v : Fin N, (2 * (2 + γt) * edgeDensity N s * (N : ℝ)) :=
              Finset.sum_le_sum fun v _ => abs_EA_phi_le hgood v
          _ = 2 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ]
              ring
      have hμ : |stateMeanSpin s| ≤ 1 := abs_stateMeanSpin_le s hNpos_nat
      have hglobal :
          |(statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s))
            + 2 * stateMeanSpin s *
              (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                ((adjPerturb s) *ᵥ statePhiVec s))| ≤
          8 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by
        have h2 : |2 * stateMeanSpin s *
            (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
              ((adjPerturb s) *ᵥ statePhiVec s))| ≤
            4 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by
          calc |2 * stateMeanSpin s *
                (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                  ((adjPerturb s) *ᵥ statePhiVec s))|
              = 2 * |stateMeanSpin s| *
                  |OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                    ((adjPerturb s) *ᵥ statePhiVec s)| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * 1 * (2 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2) := by
                have h2μ : 2 * |stateMeanSpin s| ≤ 2 * 1 := by linarith
                exact mul_le_mul h2μ h1EAφ (abs_nonneg _) (by positivity)
            _ = 4 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by ring
        calc |(statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s))
              + 2 * stateMeanSpin s *
                (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                  ((adjPerturb s) *ᵥ statePhiVec s))|
            ≤ |statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s)| +
                |2 * stateMeanSpin s *
                  (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                    ((adjPerturb s) *ᵥ statePhiVec s))| := abs_add_le _ _
          _ ≤ 4 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 +
                4 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := add_le_add hφEAφ h2
          _ = 8 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2 := by ring
      have hratio := pN_div_discCard_le hN hε0 hη0 hη1 hγ0 hγ hNbig hnotSparse hnotNear hgood
      have hcoeff_nn : 0 ≤ (1 - q) / (2 * (N : ℝ) * (s.discordantEdges.card : ℝ)) :=
        div_nonneg h1q (by positivity)
      rw [abs_mul, abs_of_nonneg hcoeff_nn]
      calc ((1 - q) / (2 * (N : ℝ) * (s.discordantEdges.card : ℝ))) *
            |(statePhiVec s ⬝ᵥ ((adjPerturb s) *ᵥ statePhiVec s))
              + 2 * stateMeanSpin s *
                (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                  ((adjPerturb s) *ᵥ statePhiVec s))|
          ≤ ((1 - q) / (2 * (N : ℝ) * (s.discordantEdges.card : ℝ))) *
              (8 * (2 + γt) * edgeDensity N s * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hglobal hcoeff_nn
        _ = 4 * (1 - q) * (2 + γt) *
              (edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ)) := by
            field_simp [hNpos.ne']
            ring
        _ ≤ 4 * (1 - q) * (2 + γt) * (4 / ((N : ℝ) * η * (1 - η))) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 16 * (1 - q) * (2 + γt) / ((N : ℝ) * η * (1 - η)) := by ring
  calc |∑ n : Fin L,
        if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
        else ((1 - q) / (2 * (N : ℝ) *
            ((ω n.castSucc).discordantEdges.card : ℝ))) *
          ((statePhiVec (ω n.castSucc) ⬝ᵥ
              ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)))
            + 2 * stateMeanSpin (ω n.castSucc) *
              (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))))|
      ≤ ∑ n : Fin L,
        |if bootstrapStop q ε η γ γt N (ω n.castSucc) then (0 : ℝ)
         else ((1 - q) / (2 * (N : ℝ) *
             ((ω n.castSucc).discordantEdges.card : ℝ))) *
           ((statePhiVec (ω n.castSucc) ⬝ᵥ
               ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc)))
             + 2 * stateMeanSpin (ω n.castSucc) *
               (OffendedVoterModel.Proof.SpinProduct.onesVec N ⬝ᵥ
                 ((adjPerturb (ω n.castSucc)) *ᵥ statePhiVec (ω n.castSucc))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n : Fin L, (16 * (1 - q) * (2 + γt) / ((N : ℝ) * η * (1 - η))) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = 16 * (1 - q) * (2 + γt) * (L : ℝ) / ((N : ℝ) * η * (1 - η)) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end OffendedVoterModel.Proof
