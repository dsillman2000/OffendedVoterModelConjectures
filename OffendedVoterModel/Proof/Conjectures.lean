module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Nat.Choose.Cast
public import OffendedVoterModel.Proof.PartialResults

public section

namespace OffendedVoterModel.Proof

open Filter

/-!
# The open conjectures, as propositions (EHS26)

This module states Conjectures 4.1 and 4.2 of Eichhorn–Hermann–Seiler (with the
corrected survival series `S`) as `Prop`-valued definitions. Nothing here asserts them
unconditionally: both remain **open**, and no axiom or `sorry` is used. A conditional
proof is exported from `EpochConjecturesFinal.lean`; see the last paragraph below. Only the literal
printed Conjecture 4.2 (with the typo series `b` and exponent `(j+1)^2`) is
refuted; see `literal_conj_4_2_false` in `PartialResults`.

The main result is a reduction of the pair of conjectures to a single lower bound
on the `liminf` of the connected-consensus probability `probC`, which is the
formal attack surface for future work. The eventual (`ε`-form) version
`conj_4_1_and_4_2_of_eventually_ge_probC` matches the shape of
`theorem_3_1_eventually_ge`.

A full conditional proof is also available: `conj_4_1_and_4_2_of_freedman` proves
`Conjecture_4_1 q ∧ Conjecture_4_2_corrected q` from the explicit external input
`External.DiscreteMatrixFreedmanStatement`, a `Prop` interface recording Tropp's
matrix Freedman inequality (see `External/Matrix.lean` and
`EpochConjecturesFinal.lean`). The external statement is a hypothesis, not an axiom,
so the conjectures remain open unconditionally; no `sorry` occurs anywhere in that
chain.
-/

/-- **Conjecture 4.1** (EHS p. 8), as a proposition: for fixed `q`, the probability of
disconnected consensus `B_N` tends to `0` as `N → ∞`.

The hypotheses `0 ≤ q` and `q ≤ 1` are carried as arguments because `probB` is defined
for `q ∈ [0,1]`; the statement does not depend on the particular proofs. Outside `[0,1]`
one of the binders is uninhabited, so the proposition is vacuous; the reduction below is
stated for `q ∈ (0,1)`. -/
def Conjecture_4_1 (q : ℝ) : Prop :=
  ∀ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
    Filter.Tendsto (fun N : ℕ => probB N q hq0 hq1) Filter.atTop (nhds 0)

/-- **Conjecture 4.2, corrected form** (EHS p. 9, with the series `S` of odd Dirichlet
modes), as a proposition: `P(A_N) → S(q / (2(1-q)))`.

The printed series `b` with exponent `(j+1)^2` is deliberately not used: the literal
printed statement is false at `q = 1/2` (`literal_conj_4_2_false`). As with Conjecture 4.1,
the hypothesis binders make the proposition vacuous outside `[0,1]`; the reduction below is
stated for `q ∈ (0,1)`. -/
def Conjecture_4_2_corrected (q : ℝ) : Prop :=
  ∀ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
    Filter.Tendsto (fun N : ℕ => probA N q hq0 hq1) Filter.atTop
      (nhds (S (q / (2 * (1 - q)))))

/-- **Reduction of Conjectures 4.1 and 4.2 to a single `liminf` bound.**
For `q ∈ (0,1)`, the two conjectures hold if and only if
`1 - S(q/(2(1-q))) ≤ liminf_N probC N q`.

The forward direction uses the terminal partition `probA + probB + probC = 1`. The
converse combines the all-`N` Theorem 3.1 (`theorem_3_1_all_N`) with the partition
and the nonnegativity of `probB`: from `liminf probC ≥ 1 - S` we get
`probA → S` and then `probB → 0`. -/
theorem conj_4_1_and_4_2_iff_liminf_probC (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (Conjecture_4_1 q ∧ Conjecture_4_2_corrected q) ↔
      1 - S (q / (2 * (1 - q))) ≤
        Filter.liminf (fun N : ℕ => probC N q hq0.le hq1.le) Filter.atTop := by
  have hpart : ∀ N : ℕ, probA N q hq0.le hq1.le + probB N q hq0.le hq1.le +
      probC N q hq0.le hq1.le = 1 := fun N => prob_partition (N := N) q hq0 hq1
  have hbddC : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => probC N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨0, fun N => probC_nonneg N q hq0.le hq1.le⟩
  constructor
  · rintro ⟨h41, h42⟩
    have hA := h42 hq0.le hq1.le
    have hB := h41 hq0.le hq1.le
    have hC : Filter.Tendsto (fun N : ℕ => probC N q hq0.le hq1.le) Filter.atTop
        (nhds (1 - S (q / (2 * (1 - q))))) := by
      have hlim : Filter.Tendsto
          (fun N : ℕ => 1 - probA N q hq0.le hq1.le - probB N q hq0.le hq1.le)
          Filter.atTop (nhds (1 - S (q / (2 * (1 - q))))) := by
        simpa using (tendsto_const_nhds.sub hA).sub hB
      refine hlim.congr' ?_
      filter_upwards with N
      have := hpart N
      linarith
    rw [hC.liminf_eq]
  · intro hC
    have hCε : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        1 - S (q / (2 * (1 - q))) - ε ≤ probC N q hq0.le hq1.le := by
      intro ε hε
      have hlt : 1 - S (q / (2 * (1 - q))) - ε <
          Filter.liminf (fun N : ℕ => probC N q hq0.le hq1.le) Filter.atTop := by
        linarith
      exact (Filter.eventually_lt_of_lt_liminf hlt hbddC).mono fun N hN => le_of_lt hN
    have hA : Filter.Tendsto (fun N : ℕ => probA N q hq0.le hq1.le) Filter.atTop
        (nhds (S (q / (2 * (1 - q))))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hAε := theorem_3_1_eventually_ge_all_N q hq0 hq1 (half_pos hε)
      have hCε' := hCε (ε / 2) (half_pos hε)
      filter_upwards [hAε, hCε'] with N hA1 hC1
      have hpartN := hpart N
      have hBnn := probB_nonneg N q hq0.le hq1.le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hB : Filter.Tendsto (fun N : ℕ => probB N q hq0.le hq1.le) Filter.atTop
        (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε4 : 0 < ε / 4 := by positivity
      have hAε := theorem_3_1_eventually_ge_all_N q hq0 hq1 hε4
      have hCε' := hCε (ε / 4) hε4
      filter_upwards [hAε, hCε'] with N hA1 hC1
      have hpartN := hpart N
      have hBnn := probB_nonneg N q hq0.le hq1.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hBnn]
      linarith
    exact ⟨fun _ _ => hB, fun _ _ => hA⟩

/-- **Eventual form of the reduction.** If for every `ε > 0` the connected-consensus
probability is eventually above `1 - S(q/(2(1-q))) - ε`, then both Conjecture 4.1 and
the corrected Conjecture 4.2 hold. This is the `ε`-eventually target matching
`theorem_3_1_eventually_ge`. -/
theorem conj_4_1_and_4_2_of_eventually_ge_probC (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
      1 - S (q / (2 * (1 - q))) - ε ≤ probC N q hq0.le hq1.le) :
    Conjecture_4_1 q ∧ Conjecture_4_2_corrected q := by
  refine (conj_4_1_and_4_2_iff_liminf_probC q hq0 hq1).mpr ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := h ε hε
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => probC N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, fun N => probC_le_one N q hq0 hq1⟩
  have := le_liminf_of_le hbdd.isCoboundedUnder_ge hev
  linarith


/-- **No dense disconnection.** For every `ε > 0`, the terminal probability of a disconnected
surviving graph with at least `ε * C(N,2)` edges tends to zero. -/
@[expose] def NoDenseDisconnection (q : ℝ) : Prop :=
  ∀ (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ε : ℝ), 0 < ε →
    Filter.Tendsto (fun N : ℕ => probDenseDisconnected N q hq0 hq1 ε) Filter.atTop (nhds 0)

/-- The `limsup` of `P(A_N) + P(B_N)` is at most `S(q/(2(1-q)))`, assuming no dense
disconnection. -/
theorem limsup_probA_add_probB_le_S (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (h : NoDenseDisconnection q) :
    Filter.limsup (fun N : ℕ => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le)
      Filter.atTop ≤ S (q / (2 * (1 - q))) := by
  classical
  set xD : ℝ := q / (2 * (1 - q)) with hxD
  have hxDpos : 0 < xD := by positivity
  have hdelta : ∀ δ : ℝ, 0 < δ → δ < 1 →
      Filter.limsup (fun N : ℕ => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le)
        Filter.atTop ≤ S ((1 - δ) * xD) := by
    intro δ hδ0 hδ1
    have hbnn : ∀ (n k : ℕ), 0 ≤ OffendedVoterModel.Foundations.Probability.binomProb n (1 - q) k := by
      intro n k
      exact binomProb_nonneg' n (1 - q) (by linarith) (by linarith) k
    set ε : ℝ := δ / 2 with hεdef
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by linarith
    have hεδ : ε < δ := by linarith
    set x : ℝ := (1 - δ) / (2 * (1 - q)) with hxdef
    have hx0 : 0 < x := by positivity
    set c : ℝ := (2 - δ - ε) / 4 with hcdef
    have hc0 : 0 < c := by rw [hcdef]; nlinarith
    have hxc : x < c / (1 - q) := by
      rw [hxdef, hcdef]
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - q)) (by linarith : (0 : ℝ) < 1 - q)]
      nlinarith
    obtain ⟨B, hB0, hBle⟩ := tendsto_binom_upper_tail_zero q hq0 hq1 hc0 hx0 hxc
    have hsurv := tendsto_survProb_midpoint_S_all_N_rescaled q ((1 - δ) * xD) hq0 hq1
      (by positivity)
    have hxDq : ((1 - δ) * xD) / q = x := by
      rw [hxdef, hxD]
      field_simp
    have hsurv' : Filter.Tendsto
        (fun N : ℕ => OffendedVoterModel.Foundations.RandomWalk.survProb N (1 - q)
          ⌊(N : ℝ) ^ 2 * x⌋₊ (N / 2))
        Filter.atTop (nhds (S ((1 - δ) * xD))) := by
      simpa [hxDq] using hsurv
    have hchoose : ∀ N : ℕ, (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
      fun N => Nat.cast_choose_two ℝ N
    have hm_ge : ∀ᶠ N : ℕ in Filter.atTop,
        ⌊c * (N : ℝ) ^ 2⌋₊ ≤ ⌈(1 - ε) * (Nat.choose N 2 : ℝ)⌉₊ := by
      have hδsub : 0 < δ - ε := by linarith
      filter_upwards [Filter.eventually_ge_atTop
        (max 2 (⌈2 * (1 - ε) / (δ - ε)⌉₊ + 1))] with N hN
      have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
      have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hNge : 2 * (1 - ε) / (δ - ε) ≤ (N : ℝ) := by
        have hmax : (⌈2 * (1 - ε) / (δ - ε)⌉₊ + 1) ≤ N := le_trans (le_max_right _ _) hN
        have h' : ((⌈2 * (1 - ε) / (δ - ε)⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hmax
        have hceil : 2 * (1 - ε) / (δ - ε) ≤ (⌈2 * (1 - ε) / (δ - ε)⌉₊ : ℝ) := Nat.le_ceil _
        linarith
      have hNmul : 2 * (1 - ε) ≤ (N : ℝ) * (δ - ε) := by
        rwa [div_le_iff₀ hδsub] at hNge
      have hgap : c * (N : ℝ) ^ 2 ≤ (1 - ε) * (Nat.choose N 2 : ℝ) := by
        rw [hchoose N, hcdef]
        nlinarith
      have hreal : (⌊c * (N : ℝ) ^ 2⌋₊ : ℝ) ≤
          (⌈(1 - ε) * (Nat.choose N 2 : ℝ)⌉₊ : ℝ) :=
        le_trans (Nat.floor_le (by positivity)) (le_trans hgap (Nat.le_ceil _))
      exact_mod_cast hreal
    have htail0 : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.Ico ⌈(1 - ε) * (Nat.choose N 2 : ℝ)⌉₊
          (⌊(N : ℝ) ^ 2 * x⌋₊ + 1), OffendedVoterModel.Foundations.Probability.binomProb
            ⌊(N : ℝ) ^ 2 * x⌋₊ (1 - q) k)
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB0 ?_ ?_
      · filter_upwards with N
        exact Finset.sum_nonneg fun k _ =>
          hbnn ⌊(N : ℝ) ^ 2 * x⌋₊ k
      · filter_upwards [hBle, hm_ge] with N hBN hm
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by
            simp only [Finset.mem_Ico] at hk ⊢
            exact ⟨le_trans hm hk.1, hk.2⟩)
          (fun k _ _ =>
            hbnn ⌊(N : ℝ) ^ 2 * x⌋₊ k)) hBN
    have hev : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in Filter.atTop,
        probA N q hq0.le hq1.le + probB N q hq0.le hq1.le ≤
          S ((1 - δ) * xD) + η := by
      intro η hη
      have hη3 : 0 < η / 3 := by positivity
      have hdense := h hq0.le hq1.le ε hε0
      have hdenseEv : ∀ᶠ N : ℕ in Filter.atTop,
          probDenseDisconnected N q hq0.le hq1.le ε < η / 3 :=
        hdense.eventually (gt_mem_nhds (by linarith))
      have htailEv : ∀ᶠ N : ℕ in Filter.atTop,
          (∑ k ∈ Finset.Ico ⌈(1 - ε) * (Nat.choose N 2 : ℝ)⌉₊
            (⌊(N : ℝ) ^ 2 * x⌋₊ + 1), OffendedVoterModel.Foundations.Probability.binomProb
              ⌊(N : ℝ) ^ 2 * x⌋₊ (1 - q) k) < η / 3 :=
        htail0.eventually (gt_mem_nhds (by linarith))
      have hsurvEv : ∀ᶠ N : ℕ in Filter.atTop,
          OffendedVoterModel.Foundations.RandomWalk.survProb N (1 - q) ⌊(N : ℝ) ^ 2 * x⌋₊ (N / 2) <
            S ((1 - δ) * xD) + η / 3 :=
        hsurv'.eventually (gt_mem_nhds (by linarith))
      filter_upwards [Filter.eventually_ge_atTop 2, hdenseEv, htailEv, hsurvEv] with N hN hde hta hsu
      have hsplit := probDisconnected_le_dense_add_binom_tail (N := N) hN q hq0 hq1
        ⌊(N : ℝ) ^ 2 * x⌋₊ hε0 hε1
      have hAB := probA_add_probB_eq_probDisconnected (N := N) q hq0.le hq1.le
      linarith
    have hbddUpper : IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun N : ℕ => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le) := by
      refine isBoundedUnder_of ⟨1, fun N => ?_⟩
      have hp := prob_partition (N := N) q hq0 hq1
      have hc := probC_nonneg N q hq0.le hq1.le
      linarith
    have hbddLower : IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun N : ℕ => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le) :=
      isBoundedUnder_of ⟨0, fun N => by
        have ha := probA_nonneg N q hq0.le hq1.le
        have hb := probB_nonneg N q hq0.le hq1.le
        linarith⟩
    refine (Filter.limsup_le_iff hbddLower.isCoboundedUnder_le hbddUpper).mpr fun y hy => ?_
    have hη : 0 < (y - S ((1 - δ) * xD)) / 2 := by linarith
    filter_upwards [hev ((y - S ((1 - δ) * xD)) / 2) hη] with N hN
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hcont : ContinuousAt S xD := continuousOn_S.continuousAt (Ioi_mem_nhds hxDpos)
  obtain ⟨δc, hδc, hδcS⟩ := Metric.continuousAt_iff.mp hcont η hη
  set δ : ℝ := min (1 / 2) (δc / (2 * xD)) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hclose : dist ((1 - δ) * xD) xD < δc := by
    rw [Real.dist_eq]
    have hle : δ ≤ δc / (2 * xD) := min_le_right _ _
    have habs : |(1 - δ) * xD - xD| = δ * xD := by
      rw [show (1 - δ) * xD - xD = -(δ * xD) by ring, abs_neg,
        abs_of_pos (mul_pos hδ0 hxDpos)]
    rw [habs]
    calc δ * xD ≤ (δc / (2 * xD)) * xD := by gcongr
      _ = δc / 2 := by field_simp
      _ < δc := by linarith
  have hS : S ((1 - δ) * xD) ≤ S xD + η := by
    have := hδcS hclose
    rw [Real.dist_eq, abs_lt] at this
    linarith
  exact (hdelta δ hδ0 hδ1).trans hS

/-- **Reduction of both conjectures to no dense disconnection.** If disconnecting the
surviving graph requires letting its edge count drop to `o(C(N,2))`, then Conjecture 4.1
and the corrected Conjecture 4.2 hold. -/
theorem conj_4_1_and_4_2_of_noDenseDisconnection (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (h : NoDenseDisconnection q) :
    Conjecture_4_1 q ∧ Conjecture_4_2_corrected q := by
  classical
  set xD : ℝ := q / (2 * (1 - q)) with hxD
  have hS := theorem_3_1_all_N q hq0 hq1
  have hsup := limsup_probA_add_probB_le_S q hq0 hq1 h
  have hA_nonneg : ∀ N : ℕ, 0 ≤ probA N q hq0.le hq1.le :=
    fun N => probA_nonneg N q hq0.le hq1.le
  have hB_nonneg : ∀ N : ℕ, 0 ≤ probB N q hq0.le hq1.le :=
    fun N => probB_nonneg N q hq0.le hq1.le
  have hA_le_one : ∀ N : ℕ, probA N q hq0.le hq1.le ≤ 1 :=
    fun N => probA_le_one N q hq0 hq1
  have hAB_le_one : ∀ N : ℕ, probA N q hq0.le hq1.le + probB N q hq0.le hq1.le ≤ 1 := by
    intro N
    have hp := prob_partition (N := N) q hq0 hq1
    have hc := probC_nonneg N q hq0.le hq1.le
    linarith
  have hbddA_up : IsBoundedUnder (· ≤ ·) Filter.atTop (fun N => probA N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, hA_le_one⟩
  have hbddA_lo : IsBoundedUnder (· ≥ ·) Filter.atTop (fun N => probA N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨0, hA_nonneg⟩
  have hbddAB_up : IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, hAB_le_one⟩
  have hbddAB_lo : IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨0, fun N => by
      have ha := hA_nonneg N
      have hb := hB_nonneg N
      linarith⟩
  have hA_limsup : Filter.limsup (fun N => probA N q hq0.le hq1.le) Filter.atTop ≤ S xD :=
    le_trans (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun N => by
      have := hB_nonneg N
      linarith) hbddA_lo.isCoboundedUnder_le hbddAB_up) hsup
  have hA_liminf_eq : Filter.liminf (fun N => probA N q hq0.le hq1.le) Filter.atTop = S xD := by
    apply le_antisymm
    · exact le_trans (Filter.liminf_le_limsup hbddA_up hbddA_lo) hA_limsup
    · exact hS
  have hA_limsup_eq : Filter.limsup (fun N => probA N q hq0.le hq1.le) Filter.atTop = S xD := by
    apply le_antisymm hA_limsup
    have := Filter.liminf_le_limsup hbddA_up hbddA_lo
    rw [hA_liminf_eq] at this
    exact this
  have hA_tendsto : Filter.Tendsto (fun N => probA N q hq0.le hq1.le) Filter.atTop
      (nhds (S xD)) :=
    tendsto_of_liminf_eq_limsup hA_liminf_eq hA_limsup_eq hbddA_up hbddA_lo
  have hAB_liminf : S xD ≤ Filter.liminf
      (fun N => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le) Filter.atTop :=
    le_trans hS (Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N => by
      have := hB_nonneg N
      linarith) hbddA_lo hbddAB_up.isCoboundedUnder_ge)
  have hAB_limsup_eq : Filter.limsup
      (fun N => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le) Filter.atTop = S xD :=
    le_antisymm hsup (le_trans hAB_liminf (Filter.liminf_le_limsup hbddAB_up hbddAB_lo))
  have hAB_liminf_eq : Filter.liminf
      (fun N => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le) Filter.atTop = S xD :=
    le_antisymm
      (le_trans (Filter.liminf_le_limsup hbddAB_up hbddAB_lo) (le_of_eq hAB_limsup_eq))
      hAB_liminf
  have hAB_tendsto : Filter.Tendsto
      (fun N => probA N q hq0.le hq1.le + probB N q hq0.le hq1.le)
      Filter.atTop (nhds (S xD)) :=
    tendsto_of_liminf_eq_limsup hAB_liminf_eq hAB_limsup_eq hbddAB_up hbddAB_lo
  have hB_tendsto : Filter.Tendsto (fun N => probB N q hq0.le hq1.le) Filter.atTop (nhds 0) := by
    have hsub := hAB_tendsto.sub hA_tendsto
    have hfun : (fun N : ℕ => (probA N q hq0.le hq1.le + probB N q hq0.le hq1.le) -
        probA N q hq0.le hq1.le) = fun N => probB N q hq0.le hq1.le := by
      funext N
      ring
    rw [hfun] at hsub
    simpa using hsub
  exact ⟨fun _ _ => hB_tendsto, fun _ _ => hA_tendsto⟩

/-! ## The two routes from no dense disconnection

The delta note's Section 1 derives Conjectures 4.1 and 4.2 (corrected) from
`NoDenseDisconnection` through a tape coupling, and records the resulting sandwich for
the terminal probabilities. The Lean development proves the *same implication* here by
a different route: `probDisconnected_le_dense_add_binom_tail` bounds the disconnected
event by terminal dense disconnection plus a binomial lower tail for deletions, and
`theorem_3_1_all_N` supplies the survival lower bound, giving
`conj_4_1_and_4_2_of_noDenseDisconnection` above.

The tape coupling itself is not formalized. The theorem below records the limit step
that the two routes share: if the three displayed inequalities of the Section-1 sandwich
hold for every `ε ∈ (0,1)`, then both conjectures follow. This makes the expository route
checkable in Lean modulo its one unformalized input, and shows that the conclusion proved
by the formalized route is the same one the tape argument reaches.
-/

/-- **The Section-1 sandwich implies both conjectures.** This is the final step of the
expository tape argument: squeeze the terminal probabilities between
`S (q/(2(1-q)))` and `S ((1-ε) q/(2(1-q)))`, and let `ε ↓ 0` using continuity of `S`.
The hypotheses are exactly the sandwich of the note; producing them from the tape is the
part that remains on paper. -/
theorem conj_4_1_and_4_2_of_sandwich (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hsand : ∀ ε : ℝ, 0 < ε → ε < 1 →
      S (q / (2 * (1 - q))) ≤
        Filter.liminf (fun N : ℕ => probA N q hq0.le hq1.le) Filter.atTop ∧
      Filter.limsup (fun N : ℕ => probA N q hq0.le hq1.le) Filter.atTop ≤
        S ((1 - ε) * (q / (2 * (1 - q)))) ∧
      Filter.limsup (fun N : ℕ => probB N q hq0.le hq1.le) Filter.atTop ≤
        S ((1 - ε) * (q / (2 * (1 - q)))) - S (q / (2 * (1 - q)))) :
    Conjecture_4_1 q ∧ Conjecture_4_2_corrected q := by
  classical
  set c : ℝ := q / (2 * (1 - q)) with hc
  have hcpos : 0 < c := by positivity
  have hcont : ContinuousAt S c := continuousOn_S.continuousAt (Ioi_mem_nhds hcpos)
  -- Boundedness of the two probability sequences.
  have hA_ge : IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ => probA N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨0, fun N => probA_nonneg N q hq0.le hq1.le⟩
  have hA_le : IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => probA N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, fun N => probA_le_one N q hq0 hq1⟩
  have hB_ge : IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ => probB N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨0, fun N => probB_nonneg N q hq0.le hq1.le⟩
  have hB_le_one : ∀ N : ℕ, probB N q hq0.le hq1.le ≤ 1 := by
    intro N
    have hp := prob_partition (N := N) q hq0 hq1
    have ha := probA_nonneg N q hq0.le hq1.le
    have hc := probC_nonneg N q hq0.le hq1.le
    linarith
  have hB_le : IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => probB N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, hB_le_one⟩
  -- `S ((1-ε)c)` is within `δ` of `S c` for small positive `ε`.
  have hS_close : ∀ δ : ℝ, 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ S ((1 - ε) * c) < S c + δ := by
    intro δ hδ
    obtain ⟨δc, hδc, hδcS⟩ := Metric.continuousAt_iff.mp hcont (δ / 2) (by positivity)
    refine ⟨min (1 / 2) (δc / (2 * c)),
      lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have hdist : dist ((1 - min (1 / 2) (δc / (2 * c))) * c) c < δc := by
      have hε0 : 0 < min (1 / 2) (δc / (2 * c)) :=
        lt_min (by norm_num) (by positivity)
      have hε1 : min (1 / 2) (δc / (2 * c)) < 1 :=
        lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      rw [Real.dist_eq]
      have hdiff : (1 - min (1 / 2) (δc / (2 * c))) * c - c =
          -(min (1 / 2) (δc / (2 * c)) * c) := by ring
      rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
      calc min (1 / 2) (δc / (2 * c)) * c ≤ (δc / (2 * c)) * c := by
            gcongr
            exact min_le_right _ _
        _ = δc / 2 := by field_simp
        _ < δc := by linarith
    have hSd := hδcS hdist
    rw [Real.dist_eq, abs_lt] at hSd
    linarith
  -- Sharp `limsup` bounds, by letting `ε ↓ 0`.
  have hA_limsup_le : Filter.limsup (fun N : ℕ => probA N q hq0.le hq1.le) Filter.atTop ≤
      S c := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ε, hε0, hε1, hSε⟩ := hS_close δ hδ
    have h := (hsand ε hε0 hε1).2.1
    linarith
  have hB_limsup_le : Filter.limsup (fun N : ℕ => probB N q hq0.le hq1.le) Filter.atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ε, hε0, hε1, hSε⟩ := hS_close δ hδ
    have h := (hsand ε hε0 hε1).2.2
    linarith
  -- `P(A_N) → S c`, squeezed between the `liminf` and `limsup` bounds.
  have hA_tendsto : Filter.Tendsto (fun N : ℕ => probA N q hq0.le hq1.le)
      Filter.atTop (nhds (S c)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlow : ∀ᶠ N : ℕ in Filter.atTop, S c - δ / 2 < probA N q hq0.le hq1.le :=
      Filter.eventually_lt_of_lt_liminf (by linarith [(hsand (1 / 2) (by norm_num) (by norm_num)).1])
        hA_ge
    have hhigh : ∀ᶠ N : ℕ in Filter.atTop, probA N q hq0.le hq1.le ≤ S c + δ / 2 :=
      (Filter.limsup_le_iff' hA_ge.isCoboundedUnder_le hA_le).mp hA_limsup_le (S c + δ / 2)
        (by linarith)
    filter_upwards [hlow, hhigh] with N h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- `P(B_N) → 0`, using `limsup P(B_N) ≤ 0` and nonnegativity.
  have hB_tendsto : Filter.Tendsto (fun N : ℕ => probB N q hq0.le hq1.le)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hhigh : ∀ᶠ N : ℕ in Filter.atTop, probB N q hq0.le hq1.le ≤ δ / 2 :=
      (Filter.limsup_le_iff' hB_ge.isCoboundedUnder_le hB_le).mp hB_limsup_le (δ / 2)
        (by linarith)
    filter_upwards [hhigh] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probB_nonneg N q hq0.le hq1.le)]
    linarith
  exact ⟨fun _ _ => hB_tendsto, fun _ _ => hA_tendsto⟩

end OffendedVoterModel.Proof
