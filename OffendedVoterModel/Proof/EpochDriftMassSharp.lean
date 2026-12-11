module

public import OffendedVoterModel.Proof.EpochDuhamelUnion
public import OffendedVoterModel.Proof.EpochFreedmanPhi
public import OffendedVoterModel.Proof.EpochDriftMass

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Sharp probabilistic drift control bound

Assembles the five tail bounds (`mass_phiMartingale_tail_le`, `mass_muPhiMatrix_tail_le`,
`mass_muPhiCoord_tail_le`, `mass_muStability_tail_le`, and `mass_duhamel_all_tail_le`) with
the deterministic assembly `stoppedEpochDriftControl_sharp3` to bound the failure mass of
`StoppedEpochDriftControl`.
-/

/-- The φφᵀ Freedman error. -/
@[expose] noncomputable def errPhi (N L : ℕ) (q tφ : ℝ) : ℝ :=
  2 * (N : ℝ) * Real.exp (-(tφ ^ 2) /
    (2 * (phiVarBudget N L q + phiJumpBudget N q * tφ / 3)))

/-- The matrix μφ Freedman error. -/
@[expose] noncomputable def errMuMatrix (N L : ℕ) (q ε η tμ : ℝ) : ℝ :=
  2 * (N : ℝ) * Real.exp (-(tμ ^ 2) /
    (2 * (muPhiVarBudget N L q ε η + muPhiJumpBudget N q ε η * tμ / 3)))

/-- The coordinate μφ Freedman error (one coordinate). -/
@[expose] noncomputable def errMuCoord (N L : ℕ) (q ε η tμc : ℝ) : ℝ :=
  2 * Real.exp (-(tμc ^ 2) /
    (2 * (muPhiCoordConst ε η * (1 - q) ^ 2 * (L : ℝ) / (q * (N : ℝ) ^ 3) +
      (((1 - q) / (q * (N : ℝ))) * (14 * (ε * η * (1 - η))⁻¹)) * tμc / 3)))

/-- The μ-stability error. -/
@[expose] noncomputable def errMuStab (N L : ℕ) (δμ : ℝ) : ℝ :=
  ((L : ℝ) + 1) * (2 * Real.exp (-(δμ ^ 2) /
    (2 * ((L : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3))))

/-- The uniform Duhamel error. -/
@[expose] noncomputable def errDuhamel (N L : ℕ) (q γt tW : ℝ) : ℝ :=
  (N : ℝ) * ((L : ℝ) + 1) * (2 * Real.exp (-(tW ^ 2) /
    (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
      (64 * (1 + γt)) * tW / 3))))

/-- The total drift-failure error. -/
@[expose] noncomputable def errDrift (N L : ℕ) (q γt ε η tφ tμ tμc δμ tW : ℝ) : ℝ :=
  errPhi N L q tφ + errMuMatrix N L q ε η tμ
    + (N : ℝ) * errMuCoord N L q ε η (((1 - q) / (q * (N : ℝ))) * tμc)
    + errMuStab N L δμ + errDuhamel N L q γt tW

private lemma abs_entry_le_l2OpNorm_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    |A 0 0| ≤ ‖A‖ := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have hx : ‖x‖ = 1 := by
    simp [x, EuclideanSpace.norm_eq]
  have hAx : ‖A.toEuclideanLin x‖ = |A 0 0| := by
    simp [x, EuclideanSpace.norm_eq, Matrix.mulVec, dotProduct, Real.sqrt_sq_eq_abs]
  have hle := ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap x
  rw [Matrix.l2_opNorm_def]
  simpa [hx, hAx] using hle

/-- **Failure mass of the gated drift control.** -/
theorem mass_badDrift_le {N L : ℕ} {q γ γt ε η : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt)
    (hγ : γ ≤ η * (1 - η) / 16) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η))
    {tφ tμ tμc δμ tW : ℝ}
    (htφ : 0 < tφ) (htμ : 0 < tμ) (htμc : 0 < tμc) (hδμ : 0 < δμ)
    (hδμ_le : δμ ≤ η * (1 - η) / 16) (htW : 0 < tW) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        ¬ StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
          (12 * (1 - q) / q + tφ + 2 * tμ
            + 16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
            + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η))
            + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
            + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
            + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)))
          (4 * (1 - q) / q + (1 - q) / q * tμc
            + 8 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
            + 32 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
                (ε * (N : ℝ) * η * (1 - η))
            + 32 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
            + 512 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
            + 8 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))
            + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
            + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
            + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / ((N : ℝ) * η * (1 - η))) ω}
      ≤ errDrift N L q γt ε η tφ tμ tμc δμ tW := by
  let stop := bootstrapStop q ε η γ γt N
  let p := OffendedVoterModel.Foundations.Probability.pathPMF (stoppedStep q hq0 hq1 stop) L s0
  let cμ : ℝ := (1 - q) / (q * (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1lt
  have h1mη : 0 < 1 - η := sub_pos.mpr hη1
  have hcμ : 0 < cμ := by positivity
  have hγ_le : γ ≤ η * (1 - η) := by linarith
  let Mφ : (Fin (L + 1) → State N) → Matrix (Fin N) (Fin N) ℝ := fun ω =>
    ∑ n : Fin L,
      stoppedIncrement stop
        (fun s t' => ((1 - q) / (2 * q * (N : ℝ))) • phiMartingale q hq0 hq1 s t')
        (ω n.castSucc) (ω n.succ)
  let Mμ : (Fin (L + 1) → State N) → Matrix (Fin N) (Fin N) ℝ := fun ω =>
    ∑ n : Fin L,
      stoppedIncrement stop
        (fun s t' => cμ • rankTwo (incMuPhiVec q s t'))
        (ω n.castSucc) (ω n.succ)
  let Mμc : Fin N → (Fin (L + 1) → State N) → Matrix (Fin 1) (Fin 1) ℝ := fun i ω =>
    ∑ n : Fin L,
      stoppedIncrement stop
        (fun s t' => cμ • incMuPhi q i s t')
        (ω n.castSucc) (ω n.succ)
  let E1 : Finset (Fin (L + 1) → State N) :=
    Finset.univ.filter fun ω => tφ ≤ ‖Mφ ω‖
  let E2 : Finset (Fin (L + 1) → State N) :=
    Finset.univ.filter fun ω => tμ ≤ ‖Mμ ω‖
  let E3 : Finset (Fin (L + 1) → State N) :=
    Finset.univ.filter fun ω => ∃ i : Fin N, cμ * tμc ≤ ‖Mμc i ω‖
  let E4 : Finset (Fin (L + 1) → State N) :=
    Finset.univ.filter fun ω =>
      ∃ k : Fin (L + 1), δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|
  let E5 : Finset (Fin (L + 1) → State N) :=
    Finset.univ.filter fun ω =>
      ∃ (v : Fin N) (n : Fin (L + 1)),
        tW ≤ |∑ k : Fin n.1,
          (1 - lambdaRate0 q s0) ^ (n.1 - 1 - k.1) *
            (if stop (ω ⟨k.1, by omega⟩) then 0
             else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|
  -- Step 1: Support containment in E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5.
  have hsupp_red :
      OffendedVoterModel.Foundations.Probability.massOf p
        (Finset.univ.filter fun ω : Fin (L + 1) → State N =>
          ¬ StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q L
            (12 * (1 - q) / q + tφ + 2 * tμ
              + 16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
              + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η))
              + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
              + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
              + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ)))
            (4 * (1 - q) / q + (1 - q) / q * tμc
              + 8 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
              + 32 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) * (L : ℝ) /
                  (ε * (N : ℝ) * η * (1 - η))
              + 32 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
              + 512 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
              + 8 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))
              + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
              + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
              + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / ((N : ℝ) * η * (1 - η))) ω)
      ≤ OffendedVoterModel.Foundations.Probability.massOf p (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) := by
    have hfilt :
        E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 =
          Finset.univ.filter fun ω : Fin (L + 1) → State N =>
            ((((tφ ≤ ‖Mφ ω‖ ∨ tμ ≤ ‖Mμ ω‖)
              ∨ ∃ i : Fin N, cμ * tμc ≤ ‖Mμc i ω‖)
              ∨ ∃ k : Fin (L + 1), δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|)
              ∨ ∃ (v : Fin N) (n : Fin (L + 1)),
                  tW ≤ |∑ k : Fin n.1,
                    (1 - lambdaRate0 q s0) ^ (n.1 - 1 - k.1) *
                      (if stop (ω ⟨k.1, by omega⟩) then 0
                       else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)|) := by
      simp only [E1, E2, E3, E4, E5, Finset.filter_or]
    rw [hfilt]
    refine OffendedVoterModel.Foundations.Probability.massOf_filter_mono_support p _ _ fun ω hsupp hbad => ?_
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have hω0 : ω 0 = s0 := OffendedVoterModel.Foundations.Probability.pathPMF_support_zero _ L s0 hsupp
    have hMμc : ∀ i : Fin N, |(∑ n : Fin L, stoppedIncrement stop
        (fun s t' => incMuPhi q i s t') (ω n.castSucc) (ω n.succ)) 0 0| ≤ tμc := by
      intro i
      have hsc : Mμc i ω = cμ • ∑ n : Fin L, stoppedIncrement stop
          (fun s t' => incMuPhi q i s t') (ω n.castSucc) (ω n.succ) := by
        simp only [Mμc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hs : stop (ω n.castSucc)
        · simp [stoppedIncrement_of_stop hs]
        · simp [stoppedIncrement_of_not_stop hs]
      have hlt : ‖Mμc i ω‖ < cμ * tμc := h3 i
      rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos hcμ] at hlt
      have hnorm : ‖∑ n : Fin L, stoppedIncrement stop
          (fun s t' => incMuPhi q i s t') (ω n.castSucc) (ω n.succ)‖ ≤ tμc :=
        le_of_lt ((mul_lt_mul_iff_right₀ hcμ).mp hlt)
      exact (abs_entry_le_l2OpNorm_one _).trans hnorm
    have hμstab : ∀ k : Fin (L + 1), |stateMeanSpin (ω k) - stateMeanSpin s0| ≤ δμ := by
      intro k
      rw [← hω0]
      exact le_of_lt (h4 k)
    have hMW : ∀ v : Fin N, ∀ n : ℕ, (hn : n ≤ L) → |∑ k : Fin n,
        (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
          (if stop (ω ⟨k.1, by omega⟩) then 0
           else Wxi q hq0 hq1 (ω ⟨k.1, by omega⟩) (ω ⟨k.1 + 1, by omega⟩) v)| ≤ tW := by
      intro v n hn
      exact le_of_lt (h5 v ⟨n, Nat.lt_succ_of_le hn⟩)
    exact hbad (stoppedEpochDriftControl_sharp3 hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0
      hγ hNbig s0 ω hsupp (le_of_lt h1) (le_of_lt h2) hMμc hμ0 hδμ_le hμstab (le_of_lt htW) hMW)
  -- Step 2: Union bound across the five events.
  have hunion :
      OffendedVoterModel.Foundations.Probability.massOf p (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5)
      ≤ OffendedVoterModel.Foundations.Probability.massOf p E1 + OffendedVoterModel.Foundations.Probability.massOf p E2
        + OffendedVoterModel.Foundations.Probability.massOf p E3 + OffendedVoterModel.Foundations.Probability.massOf p E4
        + OffendedVoterModel.Foundations.Probability.massOf p E5 := by
    have h12345 := OffendedVoterModel.Foundations.Probability.massOf_union_le p (E1 ∪ E2 ∪ E3 ∪ E4) E5
    have h1234 := OffendedVoterModel.Foundations.Probability.massOf_union_le p (E1 ∪ E2 ∪ E3) E4
    have h123 := OffendedVoterModel.Foundations.Probability.massOf_union_le p (E1 ∪ E2) E3
    have h12 := OffendedVoterModel.Foundations.Probability.massOf_union_le p E1 E2
    linarith
  -- Step 3: Individual tail bounds.
  have hE1 : OffendedVoterModel.Foundations.Probability.massOf p E1 ≤ errPhi N L q tφ := by
    unfold errPhi phiVarBudget phiJumpBudget
    exact mass_phiMartingale_tail_le (γt := γt)
      hF hq0 hq1 hq (by omega) hε0 hη0 hη1 hγ0 hγ_le hNbig L s0 htφ
  have hE2 : OffendedVoterModel.Foundations.Probability.massOf p E2 ≤ errMuMatrix N L q ε η tμ := by
    unfold errMuMatrix muPhiVarBudget muPhiJumpBudget
    exact mass_muPhiMatrix_tail_le (γt := γt)
      hF hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγ_le hNbig L s0 htμ
  have hE3 : OffendedVoterModel.Foundations.Probability.massOf p E3 ≤
      (N : ℝ) * errMuCoord N L q ε η (cμ * tμc) := by
    let S3 : Fin N → Finset (Fin (L + 1) → State N) := fun i =>
      Finset.univ.filter fun ω => cμ * tμc ≤ ‖Mμc i ω‖
    have hsub3 : E3 ⊆ Finset.univ.biUnion S3 := by
      intro ω hω
      simp only [E3, S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
      exact hω
    have hterm3 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        OffendedVoterModel.Foundations.Probability.massOf p (S3 i) ≤ errMuCoord N L q ε η (cμ * tμc) := by
      intro i _
      unfold errMuCoord
      exact mass_muPhiCoord_tail_le hF hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγt0 hγ_le hNbig
        L s0 i (mul_pos hcμ htμc)
    calc
      OffendedVoterModel.Foundations.Probability.massOf p E3
        ≤ OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.biUnion S3) :=
          OffendedVoterModel.Foundations.Probability.massOf_le_massOf p hsub3
      _ ≤ ∑ i : Fin N, OffendedVoterModel.Foundations.Probability.massOf p (S3 i) :=
          massOf_biUnion_le p Finset.univ S3
      _ ≤ ∑ _i : Fin N, errMuCoord N L q ε η (cμ * tμc) :=
          Finset.sum_le_sum hterm3
      _ = (N : ℝ) * errMuCoord N L q ε η (cμ * tμc) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hE4 : OffendedVoterModel.Foundations.Probability.massOf p E4 ≤ errMuStab N L δμ := by
    unfold errMuStab
    exact mass_muStability_tail_le hF q hq0 hq1 hq hN hε0 hη0 hη1 hγ0 hγ_le hNbig s0 hδμ
  have hE5 : OffendedVoterModel.Foundations.Probability.massOf p E5 ≤ errDuhamel N L q γt tW := by
    unfold errDuhamel
    exact mass_duhamel_all_tail_le hF hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0 hγ_le hNbig
      s0 htW
  unfold errDrift
  linarith

end OffendedVoterModel.Proof
