module

public import OffendedVoterModel.Proof.EpochMuPhiMatrix

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Probabilistic L7 epoch drift bound

Combines the deterministic epoch drift assembly (`norm_sum_epochDrift_le`) with the two
matrix Freedman tail bounds (`mass_phiMartingale_tail_le` and `mass_muPhiMatrix_tail_le`)
via a support reduction and union bound.
-/

/-- Predictable quadratic variation budget of the scaled `φφᵀ` martingale. -/
@[expose] noncomputable def phiVarBudget (N L : ℕ) (q : ℝ) : ℝ :=
  (L : ℝ) * ((1 - q) / (2 * q * (N : ℝ))) ^ 2 * (16384 * (N : ℝ))

/-- Jump budget of the scaled `φφᵀ` martingale. -/
@[expose] noncomputable def phiJumpBudget (N : ℕ) (q : ℝ) : ℝ :=
  ((1 - q) / (2 * q * (N : ℝ))) * (32 * Real.sqrt (N : ℝ) + 32)

/-- Predictable quadratic variation budget of the scaled rank-two `μφ` martingale. -/
@[expose] noncomputable def muPhiVarBudget (N L : ℕ) (q ε η : ℝ) : ℝ :=
  (L : ℝ) * (((1 - q) / (q * (N : ℝ))) *
    (2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η)) ^ 2

/-- Jump budget of the scaled rank-two `μφ` martingale. -/
@[expose] noncomputable def muPhiJumpBudget (N : ℕ) (q ε η : ℝ) : ℝ :=
  ((1 - q) / (q * (N : ℝ))) * (2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η)

/-- **Probabilistic L7 epoch drift bound.** On the complement of the two Freedman tail events,
the deterministic assembly `norm_sum_epochDrift_le` bounds the gated epoch drift sum by `E`. -/
theorem mass_sum_epochDrift_gt_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1)
    (hN : 2 ≤ N) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ η * (1 - η))
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) (hγt0 : 0 ≤ γt)
    (s0 : State N) {tφ tμ E : ℝ} (htφ : 0 < tφ) (htμ : 0 < tμ)
    (hE : 12 * (1 - q) / q + tφ + 2 * tμ
        + 16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
        + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η))
        + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
        + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
        + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ))
      ≤ E) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        E < ‖∑ n : Fin L,
          if bootstrapStop q ε η γ γt N (ω n.castSucc) then 0
          else epochDrift q (ω n.castSucc)‖}
      ≤ 2 * (N : ℝ) * Real.exp (-(tφ ^ 2) /
          (2 * (phiVarBudget N L q + phiJumpBudget N q * tφ / 3)))
        + 2 * (N : ℝ) * Real.exp (-(tμ ^ 2) /
          (2 * (muPhiVarBudget N L q ε η + muPhiJumpBudget N q ε η * tμ / 3))) := by
  let stop := bootstrapStop q ε η γ γt N
  let p := OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0
  let Mφ : (Fin (L + 1) → State N) → Matrix (Fin N) (Fin N) ℝ := fun ω =>
    ∑ n : Fin L,
      stoppedIncrement stop
        (fun s t' => ((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 s t')
        (ω n.castSucc) (ω n.succ)
  let Mμ : (Fin (L + 1) → State N) → Matrix (Fin N) (Fin N) ℝ := fun ω =>
    ∑ n : Fin L,
      stoppedIncrement stop
        (fun s t' => ((1 - q) / (q * (N : ℝ))) • rankTwo (incMuPhiVec q s t'))
        (ω n.castSucc) (ω n.succ)
  have hsupp_red :
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter fun ω : Fin (L + 1) → State N =>
          E < ‖∑ n : Fin L, if stop (ω n.castSucc) then 0 else epochDrift q (ω n.castSucc)‖)
      ≤ OffendedVoterModel.Foundations.Probability.massOf p
          (Finset.univ.filter fun ω : Fin (L + 1) → State N =>
            tφ ≤ ‖Mφ ω‖ ∨ tμ ≤ ‖Mμ ω‖) := by
    refine OffendedVoterModel.Foundations.Probability.massOf_filter_mono_support p _ _ fun ω hsupp hgt => ?_
    by_contra hnot
    push Not at hnot
    have hdet := norm_sum_epochDrift_le hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγ hNbig hγt0
      s0 ω hsupp (le_of_lt hnot.1) (le_of_lt hnot.2)
    linarith
  have hunion :
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter fun ω : Fin (L + 1) → State N =>
          tφ ≤ ‖Mφ ω‖ ∨ tμ ≤ ‖Mμ ω‖)
      ≤ OffendedVoterModel.Foundations.Probability.massOf p
          (Finset.univ.filter fun ω : Fin (L + 1) → State N => tφ ≤ ‖Mφ ω‖) +
        OffendedVoterModel.Foundations.Probability.massOf p
          (Finset.univ.filter fun ω : Fin (L + 1) → State N => tμ ≤ ‖Mμ ω‖) := by
    rw [Finset.filter_or]
    exact OffendedVoterModel.Foundations.Probability.massOf_union_le p _ _
  have htailφ := mass_phiMartingale_tail_le (γt := γt)
    hF hq0 hq1 hq (by omega) hε0 hη0 hη1 hγ0 hγ hNbig L s0 htφ
  have htailμ := mass_muPhiMatrix_tail_le (γt := γt)
    hF hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγ hNbig L s0 htμ
  unfold phiVarBudget phiJumpBudget muPhiVarBudget muPhiJumpBudget
  have h1 :
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter fun ω : Fin (L + 1) → State N => tφ ≤ ‖Mφ ω‖)
      ≤ 2 * (N : ℝ) * Real.exp (-(tφ ^ 2) /
          (2 * ((L : ℝ) * ((1 - q) / (2 * q * (N : ℝ))) ^ 2 * (16384 * (N : ℝ)) +
            (((1 - q) / (2 * q * (N : ℝ))) * (32 * Real.sqrt (N : ℝ) + 32)) * tφ / 3))) :=
    htailφ
  have h2 :
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter fun ω : Fin (L + 1) → State N => tμ ≤ ‖Mμ ω‖)
      ≤ 2 * (N : ℝ) * Real.exp (-(tμ ^ 2) /
          (2 * ((L : ℝ) * (((1 - q) / (q * (N : ℝ))) *
              (2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η)) ^ 2 +
            (((1 - q) / (q * (N : ℝ))) *
              (2 * Real.sqrt (N : ℝ) * muPhiJumpConst q ε η)) * tμ / 3))) :=
    htailμ
  exact hsupp_red.trans (hunion.trans (add_le_add h1 h2))

end OffendedVoterModel.Proof
