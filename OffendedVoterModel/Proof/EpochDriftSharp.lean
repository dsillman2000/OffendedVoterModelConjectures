module

public import OffendedVoterModel.Proof.EpochDriftDecomp

open scoped BigOperators Matrix Matrix.Norms.L2Operator

public section

namespace OffendedVoterModel.Proof

/-!
# Sharp drift decomposition and pointwise operator-norm bound

Packages the discordant-adjacency drift decomposition from `EpochDriftDecomp` into
the gated one-step drift `epochDrift q s` and its error `driftEgood s`, and proves
the pointwise operator-norm bound on good graphs.
-/

/-- The drift decomposition error `E_good`. -/
@[expose] noncomputable def driftEgood {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  discAdjMatrix s -
    ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N +
    (edgeDensity N s / 2) •
      (phiMatrix s + stateMeanSpin s •
        (OffendedVoterModel.Proof.SpinProduct.rankOne
            (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
          OffendedVoterModel.Proof.SpinProduct.rankOne
            (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N)))

/-- The gated one-step drift contribution. -/
@[expose] noncomputable def epochDrift {N : ℕ} (q : ℝ) (s : State N) :
    Matrix (Fin N) (Fin N) ℝ :=
  ((1 - q) / (s.discordantEdges.card : ℝ)) •
    (discAdjMatrix s -
      ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N)

/-- **The sharp drift decomposition.** -/
theorem epochDrift_eq_decomp {N : ℕ} (q : ℝ) (s : State N) :
    epochDrift q s =
      -(((1 - q) * edgeDensity N s / (2 * (s.discordantEdges.card : ℝ))) •
          (phiMatrix s + stateMeanSpin s •
            (OffendedVoterModel.Proof.SpinProduct.rankOne
                (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
              OffendedVoterModel.Proof.SpinProduct.rankOne
                (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N)))) +
        ((1 - q) / (s.discordantEdges.card : ℝ)) • driftEgood s := by
  unfold epochDrift driftEgood
  set X := discAdjMatrix s -
    ((s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ)) • onesMatrix N
  set M := phiMatrix s + stateMeanSpin s •
    (OffendedVoterModel.Proof.SpinProduct.rankOne
        (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
      OffendedVoterModel.Proof.SpinProduct.rankOne
        (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N))
  rw [smul_add ((1 - q) / (s.discordantEdges.card : ℝ)), smul_smul]
  have hcoeff :
      (1 - q) / (s.discordantEdges.card : ℝ) * (edgeDensity N s / 2) =
        (1 - q) * edgeDensity N s / (2 * (s.discordantEdges.card : ℝ)) := by
    ring
  rw [hcoeff]
  abel

/-- **The `E_good` error bound.** -/
theorem norm_driftEgood_le {N : ℕ} {γ γt : ℝ} {s : State N}
    (hN : 2 ≤ N) (h : GoodGraph N γ γt s) (hγ : 0 ≤ γ) :
    ‖driftEgood s‖ ≤ 4 * (γ + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) :=
  norm_discAdj_decomp_le hN h hγ

private theorem rankOne_apply {N : ℕ} (w v : Fin N → ℝ) (i j : Fin N) :
    OffendedVoterModel.Proof.SpinProduct.rankOne w v i j = w i * v j := by
  have h := congrFun (congrFun
    (OffendedVoterModel.Proof.SpinProduct.hadamard_rankOne (Matrix.of fun _ _ : Fin N => (1 : ℝ)) w v) i) j
  simpa [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply] using h

private theorem abs_stateMeanSpin_le_one {N : ℕ} (s : State N) (hN : 0 < N) :
    |stateMeanSpin s| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : |∑ i : Fin N, spinVec s i| ≤ (N : ℝ) := by
    calc |∑ i : Fin N, spinVec s i|
        ≤ ∑ i : Fin N, |spinVec s i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold spinVec
          split_ifs <;> norm_num
      _ = (N : ℝ) := by simp
  unfold stateMeanSpin OffendedVoterModel.Proof.SpinProduct.meanSpin
  rw [abs_mul, abs_inv, abs_of_pos hNpos, inv_mul_le_iff₀ hNpos, mul_one]
  exact hsum

private theorem abs_statePhiVec_le_two {N : ℕ} (s : State N) (hN : 0 < N) (i : Fin N) :
    |statePhiVec s i| ≤ 2 := by
  have hspin : |spinVec s i| = 1 := by
    unfold spinVec
    split_ifs <;> norm_num
  have hμ : |stateMeanSpin s| ≤ 1 := abs_stateMeanSpin_le_one s hN
  have hdef : statePhiVec s i = spinVec s i - stateMeanSpin s := by
    simp [statePhiVec, stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.phiVec,
      OffendedVoterModel.Proof.SpinProduct.onesVec]
  rw [hdef]
  calc |spinVec s i - stateMeanSpin s|
      ≤ |spinVec s i| + |stateMeanSpin s| := abs_sub _ _
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

private theorem norm_rankOne_le_of_bound {N : ℕ} (u v : Fin N → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ i, |u i| ≤ a) (hv : ∀ j, |v j| ≤ b) :
    ‖OffendedVoterModel.Proof.SpinProduct.rankOne u v‖ ≤ a * b * (N : ℝ) := by
  refine (l2_opNorm_le_frobenius _).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have hentry : ∀ i j : Fin N,
      (OffendedVoterModel.Proof.SpinProduct.rankOne u v i j) ^ 2 ≤ (a * b) ^ 2 := by
    intro i j
    rw [rankOne_apply, ← sq_abs (u i * v j), abs_mul]
    have hmul : |u i| * |v j| ≤ a * b :=
      mul_le_mul (hu i) (hv j) (abs_nonneg _) ha
    nlinarith [mul_nonneg (abs_nonneg (u i)) (abs_nonneg (v j)), mul_nonneg ha hb]
  calc ∑ i : Fin N, ∑ j : Fin N, (OffendedVoterModel.Proof.SpinProduct.rankOne u v i j) ^ 2
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, (a * b) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (a * b * (N : ℝ)) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

/-- **The sharp pointwise drift bound.** -/
theorem norm_epochDrift_le {N : ℕ} {q γ γt : ℝ} {s : State N}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (h : GoodGraph N γ γt s) (hne : s.discordantEdges.Nonempty) :
    ‖epochDrift q s‖ ≤
      8 * (1 - q) * edgeDensity N s * (N : ℝ) / (s.discordantEdges.card : ℝ) +
        4 * (1 - q) * (γ + 1 / (N : ℝ)) * edgeDensity N s * (N : ℝ) /
          (s.discordantEdges.card : ℝ) := by
  let _ := hq0
  rw [epochDrift_eq_decomp]
  set p := edgeDensity N s
  set d := (s.discordantEdges.card : ℝ)
  set μ := stateMeanSpin s
  set M := phiMatrix s + μ •
    (OffendedVoterModel.Proof.SpinProduct.rankOne
        (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
      OffendedVoterModel.Proof.SpinProduct.rankOne
        (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N))
  have hNpos : 0 < N := by omega
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hdpos : 0 < d := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hN
  have hp0 : 0 ≤ p := by
    dsimp [p, edgeDensity]
    exact div_nonneg (Nat.cast_nonneg _) hCpos.le
  have hphi_norm : ‖phiMatrix s‖ ≤ 4 * (N : ℝ) := by
    rw [phiMatrix_eq_rankOne]
    have h1 := norm_rankOne_le_of_bound (statePhiVec s) (statePhiVec s)
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)
      (abs_statePhiVec_le_two s hNpos) (abs_statePhiVec_le_two s hNpos)
    linarith
  have h1phi_norm :
      ‖OffendedVoterModel.Proof.SpinProduct.rankOne
          (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s)‖ ≤ 2 * (N : ℝ) := by
    have h1 := norm_rankOne_le_of_bound
      (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
      (fun _ => by simp [OffendedVoterModel.Proof.SpinProduct.onesVec])
      (abs_statePhiVec_le_two s hNpos)
    linarith
  have hphi1_norm :
      ‖OffendedVoterModel.Proof.SpinProduct.rankOne
          (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ ≤ 2 * (N : ℝ) := by
    have h1 := norm_rankOne_le_of_bound
      (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N)
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
      (abs_statePhiVec_le_two s hNpos)
      (fun _ => by simp [OffendedVoterModel.Proof.SpinProduct.onesVec])
    linarith
  have hμ : |μ| ≤ 1 := abs_stateMeanSpin_le_one s hNpos
  have hM : ‖M‖ ≤ 8 * (N : ℝ) := by
    have hcross :
        ‖μ • (OffendedVoterModel.Proof.SpinProduct.rankOne
            (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
          OffendedVoterModel.Proof.SpinProduct.rankOne
            (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N))‖ ≤ 4 * (N : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsum :
          ‖OffendedVoterModel.Proof.SpinProduct.rankOne
              (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
            OffendedVoterModel.Proof.SpinProduct.rankOne
              (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ ≤ 4 * (N : ℝ) := by
        calc _ ≤ ‖OffendedVoterModel.Proof.SpinProduct.rankOne
                  (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s)‖ +
                ‖OffendedVoterModel.Proof.SpinProduct.rankOne
                  (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N)‖ := norm_add_le _ _
          _ ≤ 2 * (N : ℝ) + 2 * (N : ℝ) := add_le_add h1phi_norm hphi1_norm
          _ = 4 * (N : ℝ) := by ring
      calc |μ| * _ ≤ 1 * (4 * (N : ℝ)) := by gcongr
        _ = 4 * (N : ℝ) := one_mul _
    calc ‖M‖ ≤ ‖phiMatrix s‖ +
            ‖μ • (OffendedVoterModel.Proof.SpinProduct.rankOne
                (OffendedVoterModel.Proof.SpinProduct.onesVec N) (statePhiVec s) +
              OffendedVoterModel.Proof.SpinProduct.rankOne
                (statePhiVec s) (OffendedVoterModel.Proof.SpinProduct.onesVec N))‖ := norm_add_le _ _
      _ ≤ 4 * (N : ℝ) + 4 * (N : ℝ) := add_le_add hphi_norm hcross
      _ = 8 * (N : ℝ) := by ring
  have hterm1 :
      ‖-(((1 - q) * p / (2 * d)) • M)‖ ≤ 8 * (1 - q) * p * (N : ℝ) / d := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 - q) * p / (2 * d) * ‖M‖
        ≤ (1 - q) * p / (2 * d) * (8 * (N : ℝ)) := by gcongr
      _ = 4 * (1 - q) * p * (N : ℝ) / d := by ring
      _ ≤ 8 * (1 - q) * p * (N : ℝ) / d := by
          have hnn : 0 ≤ (1 - q) * p * (N : ℝ) / d := by positivity
          have h4 : 4 * (1 - q) * p * (N : ℝ) / d = 4 * ((1 - q) * p * (N : ℝ) / d) := by ring
          have h8 : 8 * (1 - q) * p * (N : ℝ) / d = 8 * ((1 - q) * p * (N : ℝ) / d) := by ring
          linarith
  have hterm2 :
      ‖((1 - q) / d) • driftEgood s‖ ≤
        4 * (1 - q) * (γ + 1 / (N : ℝ)) * p * (N : ℝ) / d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hE := norm_driftEgood_le hN h hγ
    calc (1 - q) / d * ‖driftEgood s‖
        ≤ (1 - q) / d * (4 * (γ + 1 / (N : ℝ)) * p * (N : ℝ)) := by gcongr
      _ = 4 * (1 - q) * (γ + 1 / (N : ℝ)) * p * (N : ℝ) / d := by ring
  calc ‖-(((1 - q) * p / (2 * d)) • M) + ((1 - q) / d) • driftEgood s‖
      ≤ ‖-(((1 - q) * p / (2 * d)) • M)‖ + ‖((1 - q) / d) • driftEgood s‖ := norm_add_le _ _
    _ ≤ 8 * (1 - q) * p * (N : ℝ) / d +
          4 * (1 - q) * (γ + 1 / (N : ℝ)) * p * (N : ℝ) / d := add_le_add hterm1 hterm2

end OffendedVoterModel.Proof
