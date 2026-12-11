module

public import OffendedVoterModel.Proof.EpochScheduleInstantiate
public import OffendedVoterModel.Proof.EpochDriftMassSharp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Drift instantiation at the scheduled envelope

Thresholds for the five drift components, the `ΔA`/`Δd` expressions at `E_k`, and the
drift mass bound. Small `N` is absorbed into an indicator, so the statement is total.
-/

/-- The `φφᵀ` Freedman threshold. -/
@[expose] noncomputable def schedTPhi (q : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  8 * Real.sqrt (phiVarBudget N (L N) q * Real.log (N : ℝ))

/-- The matrix `μφ` Freedman threshold. -/
@[expose] noncomputable def schedTMu (q ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  8 * Real.sqrt (muPhiVarBudget N (L N) q ε η * Real.log (N : ℝ))

/-- The coordinate `μφ` threshold (before the `(1−q)/(qN)` scaling). -/
@[expose] noncomputable def schedTMuC (q ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  8 * Real.sqrt (muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
      (q * (N : ℝ) ^ 3) * Real.log (N : ℝ)) /
    ((1 - q) / (q * (N : ℝ)))

/-- The μ-stability threshold. -/
@[expose] noncomputable def schedDMu (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  8 * Real.sqrt ((L N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ))

/-- The uniform Duhamel threshold, evaluated at the envelope `γt`. -/
@[expose] noncomputable def schedTW (q γt : ℝ) (N : ℕ) : ℝ :=
  8 * Real.sqrt ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) * Real.log (N : ℝ))

/-- The `ΔA` expression of `mass_badDrift_le` at `(γ, γt, L, N)`. -/
@[expose] noncomputable def schedDeltaA (q ε η γ γt : ℝ) (L N : ℕ) (tφ tμ : ℝ) : ℝ :=
  12 * (1 - q) / q + tφ + 2 * tμ
    + 16 * (1 - q) * (L : ℝ) * (γ + γt + 1 / (N : ℝ)) / ((N : ℝ) * η * (1 - η))
    + 16 * (1 - q) * (L : ℝ) * (1 + γt) / ((N : ℝ) ^ 2 * η * (1 - η))
    + 16 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
    + 8 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
    + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ))

/-- The `Δd` expression of `mass_badDrift_le` at `(γ, γt, L, N)`. -/
@[expose] noncomputable def schedDeltaD (q ε η γ γt : ℝ) (L N : ℕ) (tμc tW : ℝ) : ℝ :=
  4 * (1 - q) / q + (1 - q) / q * tμc
    + 8 * (1 - q) * γt * (L : ℝ) / ((N : ℝ) * η * (1 - η))
    + 32 * (1 - q) * (2 * γt * (2 + γt) + γ * Real.sqrt (2 + γt) / Real.sqrt ε) *
        (L : ℝ) / (ε * (N : ℝ) * η * (1 - η))
    + 32 * (1 - q) * (2 + γt) / (ε * q * η * (1 - η))
    + 512 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * (N : ℝ) ^ 2 * η * (1 - η) * q)
    + 8 * (1 - q) * (L : ℝ) * tW / (ε * (N : ℝ) ^ 2 * η * (1 - η))
    + 8 * (1 - q) * (1 + γt) * (L : ℝ) / (ε * η * (1 - η) * (N : ℝ) ^ 2)
    + 4 * (1 - q) * (L : ℝ) / (N : ℝ) ^ 2
    + 16 * (1 - q) * (γ + 1 / (N : ℝ)) * (L : ℝ) / ((N : ℝ) * η * (1 - η))

/-- The total drift error at the envelope `γtmax`. -/
@[expose] noncomputable def schedErrDrift (q ε η γtmax : ℝ) (L : ℕ → ℕ) (N : ℕ)
    (tφ tμ tμc δμ tW : ℝ) : ℝ :=
  errPhi N (L N) q tφ + errMuMatrix N (L N) q ε η tμ
    + (N : ℝ) * errMuCoord N (L N) q ε η (((1 - q) / (q * (N : ℝ))) * tμc)
    + errMuStab N (L N) δμ
    + errDuhamel N (L N) q γtmax tW

/-- The uniform Duhamel error is monotone in the envelope `γt`. -/
theorem errDuhamel_mono {N L : ℕ} {q γt γt' tW : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hγt0 : 0 ≤ γt) (htW : 0 < tW) (h : γt ≤ γt') :
    errDuhamel N L q γt tW ≤ errDuhamel N L q γt' tW := by
  unfold errDuhamel
  have hqpos : 0 < q * (1 - q) := mul_pos hq (by linarith)
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNq : 0 ≤ (N : ℝ) / (q * (1 - q)) := div_nonneg hN0 hqpos.le
  have h1t : 0 ≤ 1 + γt := by linarith
  have h1t' : 0 ≤ 1 + γt' := by linarith
  have hbase : (64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) ≤
      (64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) := by
    gcongr
  have hjump : (64 * (1 + γt)) * tW / 3 ≤ (64 * (1 + γt')) * tW / 3 := by
    have h1 : (64 * (1 + γt)) / 3 ≤ (64 * (1 + γt')) / 3 := by linarith
    calc (64 * (1 + γt)) * tW / 3 = ((64 * (1 + γt)) / 3) * tW := by ring
      _ ≤ ((64 * (1 + γt')) / 3) * tW := mul_le_mul_of_nonneg_right h1 htW.le
      _ = (64 * (1 + γt')) * tW / 3 := by ring
  have hden : (64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt)) * tW / 3 ≤
      (64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt')) * tW / 3 := add_le_add hbase hjump
  have hden0 : 0 < (64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
      (64 * (1 + γt)) * tW / 3 := by
    have hbase0 : 0 ≤ (64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) := by positivity
    have hjpos : 0 < (64 * (1 + γt)) * tW / 3 := by positivity
    linarith
  have h2den0 : 0 < 2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
      (64 * (1 + γt)) * tW / 3) := by positivity
  have h2den : 2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt)) * tW / 3) ≤
      2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt')) * tW / 3) := by linarith
  have hinv : (2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt')) * tW / 3))⁻¹ ≤
      (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
        (64 * (1 + γt)) * tW / 3))⁻¹ :=
    by simpa [one_div] using one_div_le_one_div_of_le h2den0 h2den
  have hexp : Real.exp (-(tW ^ 2) /
        (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
          (64 * (1 + γt)) * tW / 3))) ≤
      Real.exp (-(tW ^ 2) /
        (2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
          (64 * (1 + γt')) * tW / 3))) := by
    apply Real.exp_le_exp.mpr
    have ha : -(tW ^ 2) ≤ 0 := by nlinarith [sq_nonneg tW]
    calc -(tW ^ 2) /
          (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
            (64 * (1 + γt)) * tW / 3))
        = (-(tW ^ 2)) *
            (2 * ((64 * (1 + γt)) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt)) * tW / 3))⁻¹ := by ring
      _ ≤ (-(tW ^ 2)) *
            (2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt')) * tW / 3))⁻¹ :=
          mul_le_mul_of_nonpos_left hinv ha
      _ = -(tW ^ 2) /
            (2 * ((64 * (1 + γt')) ^ 2 * (N : ℝ) / (q * (1 - q)) +
              (64 * (1 + γt')) * tW / 3)) := by ring
  have hpre : 0 ≤ (N : ℝ) * ((L : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) hpre

/-- **Drift mass bound at the scheduled envelope**, with the envelope `γt ≤ γtmax`. -/
theorem mass_bDrift_sched {N : ℕ} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {ε η γ γt γtmax : ℝ} (hF : External.DiscreteMatrixFreedmanStatement)
    (hq : 0 < q) (hq1lt : q < 1) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hγ0 : 0 ≤ γ) (hγt0 : 0 ≤ γt) (hγ : γ ≤ η * (1 - η) / 16)
    (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ)) (hγt_le : γt ≤ γtmax)
    (s0 : State N) (hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η))
    {tφ tμ tμc δμ tW : ℝ}
    (htφ : 0 < tφ) (htμ : 0 < tμ) (htμc : 0 < tμc) (hδμ : 0 < δμ)
    (hδμ_le : δμ ≤ η * (1 - η) / 16) (htW : 0 < tW)
    (L : ℕ → ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) (L N) s0)
      (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
        ¬ StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q (L N)
          (schedDeltaA q ε η γ γt (L N) N tφ tμ)
          (schedDeltaD q ε η γ γt (L N) N tμc tW) ω))
      ≤ schedErrDrift q ε η γtmax L N tφ tμ tμc δμ tW := by
  have hmain :
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ StoppedEpochDriftControl (ε := ε) (η := η) (γ := γ) (γt := γt) q (L N)
            (schedDeltaA q ε η γ γt (L N) N tφ tμ)
            (schedDeltaD q ε η γ γt (L N) N tμc tW) ω))
        ≤ errDrift N (L N) q γt ε η tφ tμ tμc δμ tW := by
    simpa [schedDeltaA, schedDeltaD] using
      (mass_badDrift_le (N := N) (L := L N) (q := q) (γ := γ) (γt := γt)
        (ε := ε) (η := η) hF hq0 hq1 hq hq1lt hN hε0 hη0 hη1 hγ0 hγt0 hγ
        hNbig s0 hμ0 htφ htμ htμc hδμ hδμ_le htW)
  refine hmain.trans ?_
  unfold schedErrDrift errDrift
  have hduh := errDuhamel_mono (N := N) (L := L N) (q := q) (tW := tW)
    hq hq1lt hγt0 htW hγt_le
  linarith

/-- The good-`N` predicate for the drift instantiation. -/
@[expose] noncomputable def scheduleGoodDrift (_ε η : ℝ) (L : ℕ → ℕ) (N : ℕ) : Prop :=
  8 ≤ N ∧ 1 / (η * (1 - η)) ≤ (N : ℝ) ∧ schedDMu L N ≤ η * (1 - η) / 16

/-- The total drift error, with small `N` absorbed into `1`. -/
@[expose] noncomputable def scheduleErrDriftAll (q ε η γtmax : ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  if scheduleGoodDrift ε η L N then
    schedErrDrift q ε η γtmax L N (schedTPhi q L N) (schedTMu q ε η L N)
      (schedTMuC q ε η L N) (schedDMu L N) (schedTW q γtmax N)
  else 1

set_option maxHeartbeats 1000000 in
/-- **Drift mass bound at the scheduled envelope, total in `N`.** -/
theorem mass_bDrift_sched_all {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {ε η γtmax : ℝ}
    (hF : External.DiscreteMatrixFreedmanStatement)
    (hq : 0 < q) (hq1lt : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hηsmall : η ≤ 3 / 4) (hγtmax_nonneg : 0 ≤ γtmax)
    {γs γts : ℕ → ℕ → ℝ}
    (hγs_nonneg : ∀ N k : ℕ, 0 ≤ γs N k) (hγts_nonneg : ∀ N k : ℕ, 0 ≤ γts N k)
    (L : ℕ → ℕ) (hLpos : ∀ N, scheduleGoodDrift ε η L N → 0 < L N) :
    ∀ (k N : ℕ) (s0 : State N),
      γs N (k + 1) ≤ η / 64 →
      γts N (k + 1) ≤ γtmax →
      ¬ bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N s0 →
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.pathPMF
          (stoppedStep q hq0 hq1
            (bootstrapStop q ε η (γs N (k + 1)) (γts N (k + 1)) N)) (L N) s0)
        (Finset.univ.filter (fun ω : Fin (L N + 1) → State N =>
          ¬ StoppedEpochDriftControl (ε := ε) (η := η)
            (γ := γs N (k + 1)) (γt := γts N (k + 1)) q (L N)
            (schedDeltaA q ε η (γs N (k + 1)) (γts N (k + 1)) (L N) N
              (schedTPhi q L N) (schedTMu q ε η L N))
            (schedDeltaD q ε η (γs N (k + 1)) (γts N (k + 1)) (L N) N
              (schedTMuC q ε η L N) (schedTW q γtmax N)) ω))
      ≤ scheduleErrDriftAll q ε η γtmax L N := by
  intro k N s0 hEk hEkt hstop
  by_cases hg : scheduleGoodDrift ε η L N
  · rw [scheduleErrDriftAll, ite_eq_left hg]
    have hN : 2 ≤ N := le_trans (by norm_num) hg.1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hL : (0 : ℝ) < (L N : ℝ) := by exact_mod_cast hLpos N hg
    have hγ : γs N (k + 1) ≤ η * (1 - η) / 16 := by
      nlinarith [hEk, hη0, hη1, hηsmall]
    have hEt : γts N (k + 1) ≤ γtmax := hEkt
    have hμ0 : |stateMeanSpin s0| ≤ 1 - 2 * η * (1 - η) := by
      have hnear : ¬ NearBoundary N η s0 :=
        fun h => hstop (bootstrapStop_of_nearBoundary h)
      have h1 := abs_stateMeanSpin_le_of_not_nearBoundary hnear hη0.le (by omega : 0 < N)
      nlinarith [hη0, hη1]
    have hq1q : 0 < q * (1 - q) := mul_pos hq (by linarith)
    have htφ : 0 < schedTPhi q L N := by
      unfold schedTPhi
      have hb : 0 < phiVarBudget N (L N) q := by unfold phiVarBudget; positivity
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hb hlog))
    have htμ : 0 < schedTMu q ε η L N := by
      unfold schedTMu
      have hb : 0 < muPhiVarBudget N (L N) q ε η := by
        unfold muPhiVarBudget muPhiJumpConst
        have hcoef : 0 < (1 - q) / (q * (N : ℝ)) := by positivity
        have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        have hfac : 0 < 2 * Real.sqrt (N : ℝ) := mul_pos (by norm_num) hsqrtN
        have hjump : 0 < 64 * (1 + 4 * q / (ε * η * (1 - η))) := by positivity
        have hinner : 0 < ((1 - q) / (q * (N : ℝ))) *
            (2 * Real.sqrt (N : ℝ) * (64 * (1 + 4 * q / (ε * η * (1 - η))))) :=
          mul_pos hcoef (mul_pos hfac hjump)
        exact mul_pos hL (pow_pos hinner 2)
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hb hlog))
    have htμc : 0 < schedTMuC q ε η L N := by
      unfold schedTMuC
      have hnum : 0 < muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) /
          (q * (N : ℝ) ^ 3) * Real.log (N : ℝ) := by
        have h1 : 0 < muPhiCoordConst ε η := by unfold muPhiCoordConst; positivity
        have h2 : 0 < (1 - q) ^ 2 := by positivity
        have h3 : 0 < (N : ℝ) ^ 3 := by positivity
        have h4 : 0 < q * (N : ℝ) ^ 3 := mul_pos hq h3
        have h5 : 0 < muPhiCoordConst ε η * (1 - q) ^ 2 * (L N : ℝ) :=
          mul_pos (mul_pos h1 h2) hL
        exact mul_pos (div_pos h5 h4) hlog
      have hden : 0 < (1 - q) / (q * (N : ℝ)) := by positivity
      exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hnum)) hden
    have hδμ : 0 < schedDMu L N := by
      unfold schedDMu
      have h4 : 0 < (4 / (N : ℝ)) ^ 2 := by positivity
      have harg : 0 < (L N : ℝ) * (4 / (N : ℝ)) ^ 2 * Real.log (N : ℝ) :=
        mul_pos (mul_pos hL h4) hlog
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr harg)
    have htW : 0 < schedTW q γtmax N := by
      unfold schedTW
      have h1p : 0 < 1 + γtmax := by linarith
      have h1t : 0 < 64 * (1 + γtmax) := mul_pos (by norm_num) h1p
      have hbase : 0 < (64 * (1 + γtmax)) ^ 2 := pow_pos h1t 2
      have hprod : 0 < (64 * (1 + γtmax)) ^ 2 * (N : ℝ) := mul_pos hbase hNpos
      have hquot : 0 < (64 * (1 + γtmax)) ^ 2 * (N : ℝ) / (q * (1 - q)) :=
        div_pos hprod hq1q
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hquot hlog))
    exact mass_bDrift_sched (γ := γs N (k + 1)) (γt := γts N (k + 1))
      (γtmax := γtmax) hF hq hq1lt hN hε0 hη0 hη1
      (hγs_nonneg N (k + 1)) (hγts_nonneg N (k + 1)) hγ hg.2.1 hEt s0 hμ0
      htφ htμ htμc hδμ hg.2.2 htW L
  · rw [scheduleErrDriftAll, ite_eq_right hg]
    exact OffendedVoterModel.Foundations.Probability.massOf_le_one _ _

end OffendedVoterModel.Proof
