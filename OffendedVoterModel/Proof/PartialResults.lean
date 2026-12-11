module

public import Mathlib.Analysis.SpecificLimits.Basic
public import OffendedVoterModel.Proof.Series
public import OffendedVoterModel.Proof.Spectral
public import OffendedVoterModel.Proof.Clock

public section

namespace OffendedVoterModel.Proof

open Filter Topology

/-!
# Partial results towards Conjectures 4.1 and 4.2 (EHS26)

Theorem 3.1 (lower bound for segregation, even-$N$ form) and the observation that the literal
printed Conjecture 4.2 (with the printed series $b$) is false at $q=1/2$. No conjecture is
assumed here; the open conjectures live in a separate module that nothing imports.
-/

/-- Chebyshev bound for the deletion count at arbitrary `N`: the lower binomial tail below
`choose N 2` is `O(1/N^2)` when the number of trials is `⌊N^2 x⌋` with `x` above the critical
value `1/(2(1-q))`. -/
theorem tendsto_binom_tail_zero_all_N (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ}
    (hx : 1 / (2 * (1 - q)) < x) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (∑ k ∈ Finset.range (Nat.choose N 2),
          OffendedVoterModel.Foundations.Probability.binomProb ⌊(N : ℝ) ^ 2 * x⌋₊ (1 - q) k) ≤ B N := by
  have h1q : 0 < 1 - q := by linarith
  set e : ℝ := 4 * (1 - q) * (x - 1 / (2 * (1 - q))) with he
  have hepos : 0 < e := by
    have : 0 < x - 1 / (2 * (1 - q)) := by linarith
    positivity
  have he' : e = 4 * (1 - q) * x - 2 := by
    rw [he]; field_simp; ring
  have hxpos : 0 < x := lt_trans (by positivity) hx
  refine ⟨fun N => 64 * x / (e ^ 2 * (N : ℝ) ^ 2), ?_, ?_⟩
  · have h2 : Tendsto (fun N : ℕ => (e ^ 2) * (N : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_pow_atTop (two_ne_zero) |>.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop h2
  · filter_upwards [eventually_ge_atTop 1,
      eventually_ge_atTop (⌈8 * (1 - q) / e⌉₊ + 1)] with N hN1 hN2
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hNe : 8 * (1 - q) / e ≤ (N : ℝ) := by
      have h' : ((⌈8 * (1 - q) / e⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith [Nat.le_ceil (8 * (1 - q) / e)]
    have hN2e : 8 * (1 - q) ≤ e * (N : ℝ) ^ 2 := by
      have hmul : 8 * (1 - q) ≤ e * (N : ℝ) := by
        simpa [mul_comm] using (div_le_iff₀ hepos).mp hNe
      have hmono : e * 1 ≤ e * (N : ℝ) := mul_le_mul_of_nonneg_left hNr hepos.le
      nlinarith
    set n := ⌊(N : ℝ) ^ 2 * x⌋₊ with hn
    have hnle : (n : ℝ) ≤ (N : ℝ) ^ 2 * x := Nat.floor_le (by positivity)
    have hnge : (N : ℝ) ^ 2 * x - 1 ≤ n := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) ^ 2 * x)]
    have hm : ((Nat.choose N 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
      have h := Nat.div_mul_le_self (N * (N - 1)) 2
      rw [← Nat.choose_two_right] at h
      have h' : Nat.choose N 2 * 2 ≤ N * N :=
        h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have : ((Nat.choose N 2 : ℕ) : ℝ) * 2 ≤ (N : ℝ) * N := by exact_mod_cast h'
      nlinarith
    have hmean : e / 4 * (N : ℝ) ^ 2 - (1 - q) ≤
        (n : ℝ) * (1 - q) - (Nat.choose N 2 : ℕ) := by
      have hxq : x * (1 - q) = e / 4 + 1 / 2 := by rw [he']; ring
      have h1 : ((N : ℝ) ^ 2 * x - 1) * (1 - q) =
          (N : ℝ) ^ 2 * (e / 4 + 1 / 2) - (1 - q) := by
        rw [show ((N : ℝ) ^ 2 * x - 1) * (1 - q) =
            (N : ℝ) ^ 2 * (x * (1 - q)) - (1 - q) by ring, hxq]
      have h2 : ((N : ℝ) ^ 2 * x - 1) * (1 - q) ≤ (n : ℝ) * (1 - q) :=
        mul_le_mul_of_nonneg_right hnge h1q.le
      nlinarith
    have hgap : (e / 8) * (N : ℝ) ^ 2 ≤
        (n : ℝ) * (1 - q) - (Nat.choose N 2 : ℕ) := by
      have h1 : (e / 8) * (N : ℝ) ^ 2 ≤ e / 4 * (N : ℝ) ^ 2 - (1 - q) := by nlinarith
      linarith
    have hmpos : ((Nat.choose N 2 : ℕ) : ℝ) < (n : ℝ) * (1 - q) := by
      have hpos : 0 < (e / 8) * (N : ℝ) ^ 2 := by positivity
      linarith
    refine (OffendedVoterModel.Foundations.Probability.binom_lower_tail_le n (1 - q) h1q.le (by linarith) _
      hmpos).trans ?_
    have hnum : (n : ℝ) * (1 - q) * (1 - (1 - q)) ≤ (N : ℝ) ^ 2 * x := by
      have hpq : (1 - q) * (1 - (1 - q)) ≤ 1 := by nlinarith
      calc (n : ℝ) * (1 - q) * (1 - (1 - q)) = n * ((1 - q) * (1 - (1 - q))) := by ring
        _ ≤ n * 1 := by gcongr
        _ ≤ _ := by linarith
    have hden : ((e / 8) * (N : ℝ) ^ 2) ^ 2 ≤
        ((n : ℝ) * (1 - q) - (Nat.choose N 2 : ℕ)) ^ 2 := by
      gcongr
    have hdpos : 0 < ((e / 8) * (N : ℝ) ^ 2) ^ 2 := by positivity
    calc (n : ℝ) * (1 - q) * (1 - (1 - q)) /
          (((n : ℝ) * (1 - q) - (Nat.choose N 2 : ℕ)) ^ 2)
        ≤ ((N : ℝ) ^ 2 * x) / (((e / 8) * (N : ℝ) ^ 2) ^ 2) := by
          apply div_le_div₀ (by positivity) hnum hdpos hden
      _ = 64 * x / (e ^ 2 * (N : ℝ) ^ 2) := by
          have hNne : (N : ℝ) ≠ 0 := by positivity
          field_simp
          ring

/-- Chebyshev bound for the deletion count: the lower binomial tail below $\binom{2M}{2}$ is
$O(1/M^2)$ when the number of trials is $\lfloor 4M^2x\rfloor$ with $x$ above the critical value. -/
theorem tendsto_binom_tail_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ}
    (hx : 1 / (2 * (1 - q)) < x) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ M : ℕ in atTop,
        (∑ k ∈ Finset.range (Nat.choose (2 * M) 2),
          OffendedVoterModel.Foundations.Probability.binomProb ⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊ (1 - q) k) ≤ B M := by
  obtain ⟨B, hB0, hBle⟩ := tendsto_binom_tail_zero_all_N q hq0 hq1 hx
  have h2M : Tendsto (fun M : ℕ => 2 * M) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => by omega⟩
  exact ⟨fun M => B (2 * M), hB0.comp h2M, h2M.eventually hBle⟩

/-- **Theorem 3.1 (all-`N` form).** For $x_0=q/(2(1-q))$ and every $\varepsilon>0$, eventually
$S(x_0)-\varepsilon\le P(A_N)$, for every $N$ (both parities). -/
theorem theorem_3_1_eventually_ge_all_N (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      S (q / (2 * (1 - q))) - ε ≤ probA N q hq0.le hq1.le := by
  have h1q : 0 < 1 - q := by linarith
  set x0 : ℝ := q / (2 * (1 - q)) with hx0
  have hx0pos : 0 < x0 := by positivity
  -- continuity of S at x0
  have hcont : ContinuousAt S x0 :=
    continuousOn_S.continuousAt (Ioi_mem_nhds hx0pos)
  obtain ⟨δ, hδ, hδS⟩ := Metric.continuousAt_iff.mp hcont (ε / 4) (by positivity)
  set y : ℝ := x0 + δ / 2 with hy
  have hypos : 0 < y := by positivity
  have hSy : S x0 - ε / 4 ≤ S y := by
    have := hδS (x := y) (by
      rw [Real.dist_eq, hy]; rw [abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  set x1 : ℝ := y / q with hx1
  have hx1pos : 0 < x1 := by positivity
  have hcrit : 1 / (2 * (1 - q)) < x1 := by
    rw [hx1, lt_div_iff₀ hq0]
    have : x0 * 1 < y := by rw [hy]; linarith
    have e1 : 1 / (2 * (1 - q)) * q = x0 := by rw [hx0]; field_simp
    linarith
  have hlim := tendsto_survProb_midpoint_S_all_N q x1 hq0 hq1 hx1pos
  have hqx : q * x1 = y := by rw [hx1]; field_simp
  rw [hqx] at hlim
  obtain ⟨B, hB0, hBle⟩ := tendsto_binom_tail_zero_all_N q hq0 hq1 hcrit
  have ev1 : ∀ᶠ N : ℕ in atTop,
      S y - ε / 4 < OffendedVoterModel.Foundations.RandomWalk.survProb N (1 - q) ⌊(N : ℝ) ^ 2 * x1⌋₊ (N / 2) :=
    hlim.eventually (lt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ N : ℕ in atTop, B N < ε / 4 := hB0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [ev1, ev2, hBle] with N h1 h2 h3
  have hlow := probA_ge_survProb_sub_binom (N := N) q hq0.le hq1.le
    ⌊(N : ℝ) ^ 2 * x1⌋₊
  linarith

/-- **Theorem 3.1 (even-`N` form).** For $x_0=q/(2(1-q))$ and every $\varepsilon>0$, eventually
$S(x_0)-\varepsilon\le P(A_{2M})$. -/
theorem theorem_3_1_eventually_ge (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      S (q / (2 * (1 - q))) - ε ≤ probA (2 * M) q hq0.le hq1.le := by
  have h2M : Filter.Tendsto (fun M : ℕ => 2 * M) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => by omega⟩
  exact h2M.eventually (theorem_3_1_eventually_ge_all_N q hq0 hq1 hε)

/-- The segregation probability is nonnegative. -/
theorem probA_nonneg (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ probA N q hq0 hq1 := by
  unfold probA
  refine Finset.sum_nonneg fun _ _ => ?_
  unfold terminalStatePMF
  exact Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg)

/-- The disconnected-consensus probability is nonnegative. -/
theorem probB_nonneg (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ probB N q hq0 hq1 := by
  unfold probB
  refine Finset.sum_nonneg fun _ _ => ?_
  unfold terminalStatePMF
  exact Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg)

/-- The connected-consensus probability is nonnegative. -/
theorem probC_nonneg (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ probC N q hq0 hq1 := by
  unfold probC
  refine Finset.sum_nonneg fun _ _ => ?_
  unfold terminalStatePMF
  exact Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg)

theorem probA_le_one (N : ℕ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    probA N q hq0.le hq1.le ≤ 1 := by
  have h := prob_partition (N := N) q hq0 hq1
  have hB := probB_nonneg N q hq0.le hq1.le
  have hC := probC_nonneg N q hq0.le hq1.le
  linarith

/-- The connected-consensus probability is at most one. -/
theorem probC_le_one (N : ℕ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    probC N q hq0.le hq1.le ≤ 1 := by
  have h := prob_partition (N := N) q hq0 hq1
  have hA := probA_nonneg N q hq0.le hq1.le
  have hB := probB_nonneg N q hq0.le hq1.le
  linarith

/-- **Theorem 3.1 (even-$N$ liminf form).** $S(q/(2(1-q)))\le\liminf_M P(A_{2M})$. -/
theorem theorem_3_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    S (q / (2 * (1 - q))) ≤
      Filter.liminf (fun M : ℕ => probA (2 * M) q hq0.le hq1.le) Filter.atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := theorem_3_1_eventually_ge q hq0 hq1 hε
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun M : ℕ => probA (2 * M) q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, fun M : ℕ => probA_le_one (2 * M) q hq0 hq1⟩
  have := le_liminf_of_le hbdd.isCoboundedUnder_ge hev
  linarith

/-- **Theorem 3.1 (all-`N` liminf form).** $S(q/(2(1-q)))\le\liminf_N P(A_N)$. -/
theorem theorem_3_1_all_N (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    S (q / (2 * (1 - q))) ≤
      Filter.liminf (fun N : ℕ => probA N q hq0.le hq1.le) Filter.atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := theorem_3_1_eventually_ge_all_N q hq0 hq1 hε
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => probA N q hq0.le hq1.le) :=
    isBoundedUnder_of ⟨1, fun N : ℕ => probA_le_one N q hq0 hq1⟩
  have := le_liminf_of_le hbdd.isCoboundedUnder_ge hev
  linarith

/-- **The literal printed Conjecture 4.2 is false.** At $q=1/2$ the even-$N$ probabilities do
not converge to the printed series $b(1/2)$, because $S(1/2)>b(1/2)$ and Theorem 3.1 gives
the lower bound $S(1/2)$ up to $\varepsilon$. -/
theorem literal_conj_4_2_false :
    ¬ Filter.Tendsto
      (fun M : ℕ => probA (2 * M) (1 / 2) (by norm_num) (by norm_num))
      Filter.atTop (nhds (b (1 / 2))) := by
  intro h
  have hgap := S_half_gt_b_half
  set ε : ℝ := (S (1 / 2) - b (1 / 2)) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have h1 := theorem_3_1_eventually_ge (1 / 2) (by norm_num) (by norm_num) hεpos
  have h2 : ∀ᶠ M : ℕ in atTop,
      probA (2 * M) (1 / 2) (by norm_num) (by norm_num) < b (1 / 2) + ε :=
    h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨M, hM1, hM2⟩ := (h1.and h2).exists
  have hx : (1 / 2 : ℝ) / (2 * (1 - 1 / 2)) = 1 / 2 := by norm_num
  rw [hx] at hM1
  linarith

/-! ### The minority-count analogue of Proposition 3.3

EHS's Proposition 3.3 bounds $\mathbb{P}(C_N^\varepsilon)$ from below, where $C_N^\varepsilon$
is $\varepsilon$-consensus: minority count at most $\varepsilon N$ *and* a largest component of
size at least $(1-\varepsilon)N$. The results below are for the minority-count condition alone,
which is a strictly larger event; they therefore do **not** establish Proposition 3.3. The
deletion-count argument only needs the minority clause, so the bound here is the same, but
the event is different. -/

/-- Chebyshev bound for the upper binomial tail above $\lfloor c N^2 \rfloor$ when the
number of trials is $\lfloor N^2 x \rfloor$ with $x < c / (1 - q)$. -/
theorem tendsto_binom_upper_tail_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {c x : ℝ}
    (_hc : 0 < c) (hx0 : 0 < x) (hx : x < c / (1 - q)) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (∑ k ∈ Finset.Ico ⌊c * (N : ℝ) ^ 2⌋₊ (⌊(N : ℝ) ^ 2 * x⌋₊ + 1),
          OffendedVoterModel.Foundations.Probability.binomProb ⌊(N : ℝ) ^ 2 * x⌋₊ (1 - q) k) ≤ B N := by
  have h1q : 0 < 1 - q := by linarith
  set e : ℝ := c - (1 - q) * x with he
  have hepos : 0 < e := by
    have : (1 - q) * x < c := (lt_div_iff₀' h1q).mp hx
    linarith
  refine ⟨fun N => 4 * x / (e ^ 2 * (N : ℝ) ^ 2), ?_, ?_⟩
  · have h2 : Tendsto (fun N : ℕ => (e ^ 2) * (N : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_pow_atTop two_ne_zero |>.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop h2
  · filter_upwards [eventually_ge_atTop 1,
      eventually_ge_atTop (⌈2 / e⌉₊ + 1)] with N hN1 hN2
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hNe : 2 / e ≤ (N : ℝ) := by
      have : (⌈2 / e⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN2
      linarith [Nat.le_ceil (2 / e)]
    have hN2e : 2 ≤ e * (N : ℝ) ^ 2 := by
      have : 2 ≤ e * N := by
        calc 2 = e * (2 / e) := by field_simp
          _ ≤ e * N := by gcongr
      nlinarith
    set n := ⌊(N : ℝ) ^ 2 * x⌋₊ with hn
    set m := ⌊c * (N : ℝ) ^ 2⌋₊ with hm
    have hnle : (n : ℝ) ≤ (N : ℝ) ^ 2 * x := Nat.floor_le (by positivity)
    have hmgt : c * (N : ℝ) ^ 2 - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one (c * (N : ℝ) ^ 2)]
    have hdiff : (e / 2) * (N : ℝ) ^ 2 ≤ (m : ℝ) - (n : ℝ) * (1 - q) := by
      have : (n : ℝ) * (1 - q) ≤ (N : ℝ) ^ 2 * x * (1 - q) := by gcongr
      nlinarith
    have hmpos : (n : ℝ) * (1 - q) < (m : ℝ) := by
      have : 0 < (e / 2) * (N : ℝ) ^ 2 := by positivity
      linarith
    refine (OffendedVoterModel.Foundations.Probability.binom_upper_tail_le n (1 - q) h1q.le (by linarith) m hmpos).trans ?_
    have hnum : (n : ℝ) * (1 - q) * (1 - (1 - q)) ≤ (N : ℝ) ^ 2 * x := by
      have hpq : (1 - q) * (1 - (1 - q)) ≤ 1 := by nlinarith
      calc (n : ℝ) * (1 - q) * (1 - (1 - q)) = n * ((1 - q) * (1 - (1 - q))) := by ring
        _ ≤ n * 1 := by gcongr
        _ ≤ _ := by linarith
    have hden : (e / 2 * (N : ℝ) ^ 2) ^ 2 ≤ ((m : ℝ) - (n : ℝ) * (1 - q)) ^ 2 := by
      gcongr
    have hdpos : 0 < (e / 2 * (N : ℝ) ^ 2) ^ 2 := by positivity
    calc (n : ℝ) * (1 - q) * (1 - (1 - q)) / (((m : ℝ) - (n : ℝ) * (1 - q)) ^ 2)
        ≤ ((N : ℝ) ^ 2 * x) / ((e / 2 * (N : ℝ) ^ 2) ^ 2) := by
          apply div_le_div₀ (by positivity) hnum hdpos hden
      _ = 4 * x / (e ^ 2 * (N : ℝ) ^ 2) := by
          have : (N : ℝ) ≠ 0 := by positivity
          field_simp
          ring

/-- **Minority-count lower bound (eventual).** For fixed $q \in (0,1)$,
$\varepsilon \in (0, 1/2)$, and any sequence of initial opinion-1 sets on the complete graph,
eventually $1 - S(\frac{q}{1-q}\varepsilon(1-\varepsilon)) - \delta$ is at most the probability
that the terminal minority count is at most $\varepsilon N$.

This is the minority-count part of the Proposition 3.3 argument; the paper's event also
requires a largest component of size at least $(1-\varepsilon)N$. -/
theorem minorityAtMostEps_eventually_ge (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ones : ∀ N : ℕ, Finset (Fin N)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      1 - S (q / (1 - q) * (ε * (1 - ε))) - δ ≤
        probMinorityAtMostEps N q hq0.le hq1.le (ones N) ε := by
  have h1q : 0 < 1 - q := by linarith
  set c : ℝ := ε * (1 - ε) with hc
  have hcpos : 0 < c := by nlinarith
  set x0 : ℝ := q / (1 - q) * c with hx0
  have hx0pos : 0 < x0 := by positivity
  have hcont : ContinuousAt S x0 :=
    continuousOn_S.continuousAt (Ioi_mem_nhds hx0pos)
  obtain ⟨η, hη, hηS⟩ := Metric.continuousAt_iff.mp hcont (δ / 3) (by positivity)
  set r : ℝ := max (1 / 2) (1 - η / (2 * x0)) with hr
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrlt1 : r < 1 := max_lt (by norm_num) (by
    have : 0 < η / (2 * x0) := by positivity
    linarith)
  set y1 : ℝ := r * x0 with hy1
  have hy1pos : 0 < y1 := by positivity
  have hSy1 : S y1 < S x0 + δ / 3 := by
    have hdist : dist y1 x0 < η := by
      rw [Real.dist_eq, hy1]
      have hrge : 1 - η / (2 * x0) ≤ r := le_max_right _ _
      have h1 : x0 - r * x0 ≤ η / 2 := by
        have : 1 - r ≤ η / (2 * x0) := by linarith
        calc x0 - r * x0 = (1 - r) * x0 := by ring
          _ ≤ (η / (2 * x0)) * x0 := by gcongr
          _ = η / 2 := by field_simp
      rw [abs_of_neg (by nlinarith)]
      linarith
    have := hηS hdist
    rw [Real.dist_eq, abs_lt] at this
    linarith
  set r' : ℝ := (1 + r) / 2 with hr'
  have hrr' : r < r' := by linarith
  have hr'1 : r' < 1 := by linarith
  have hr'pos : 0 < r' := by linarith
  set x1 : ℝ := r' * c / (1 - q) with hx1
  have hx1pos : 0 < x1 := by positivity
  have hx1lt : x1 < c / (1 - q) := by
    rw [hx1]
    exact div_lt_div_of_pos_right (by nlinarith) h1q
  set x_walk : ℝ := r * c / (1 - q) with hx_walk
  have hx_walk_pos : 0 < x_walk := by positivity
  have hqx_walk : q * x_walk = y1 := by
    rw [hx_walk, hy1, hx0]
    field_simp
  have hlim_M := tendsto_survProb_midpoint_S q x_walk hq0 hq1 hx_walk_pos
  rw [hqx_walk] at hlim_M
  have hM_top : Tendsto (fun N : ℕ => (N + 1) / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b, fun N hN => by omega⟩
  have hlim_N : Tendsto (fun N : ℕ =>
      OffendedVoterModel.Foundations.RandomWalk.survProb (2 * ((N + 1) / 2)) (1 - q)
        ⌊((2 * ((N + 1) / 2) : ℕ) : ℝ) ^ 2 * x_walk⌋₊ ((N + 1) / 2))
      atTop (𝓝 (S y1)) :=
    hlim_M.comp hM_top
  have ev_walk : ∀ᶠ N : ℕ in atTop,
      OffendedVoterModel.Foundations.RandomWalk.survProb (2 * ((N + 1) / 2)) (1 - q)
        ⌊((2 * ((N + 1) / 2) : ℕ) : ℝ) ^ 2 * x_walk⌋₊ ((N + 1) / 2) < S x0 + 2 * (δ / 3) :=
    hlim_N.eventually (gt_mem_nhds (by linarith))
  obtain ⟨B, hB0, hBle⟩ := tendsto_binom_upper_tail_zero q hq0 hq1 hcpos hx1pos hx1lt
  have ev_B : ∀ᶠ N : ℕ in atTop, B N < δ / 3 := hB0.eventually (gt_mem_nhds (by positivity))
  have ev_scale : ∀ᶠ N : ℕ in atTop,
      ((2 * ((N + 1) / 2) : ℕ) : ℝ) ^ 2 * x_walk ≤ (N : ℝ) ^ 2 * x1 := by
    have hratio : Tendsto (fun N : ℕ => (((N : ℝ) + 1) / (N : ℝ)) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat)
      have h2 : Tendsto (fun N : ℕ => ((1 : ℝ) + 1 / (N : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
        h1.pow 2
      simp only [add_zero, one_pow] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      rw [show ((N : ℝ) + 1) / (N : ℝ) = 1 + 1 / (N : ℝ) by field_simp]
    have hlt : 1 < r' / r := (one_lt_div hrpos).mpr hrr'
    filter_upwards [eventually_ge_atTop 1, hratio.eventually (gt_mem_nhds hlt)] with N hN1 hNratio
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hMle : ((2 * ((N + 1) / 2) : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : 2 * ((N + 1) / 2) ≤ N + 1 := Nat.mul_div_le (N + 1) 2
      exact_mod_cast this
    have hsq : ((2 * ((N + 1) / 2) : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
      gcongr
    have hsq2 : ((N : ℝ) + 1) ^ 2 ≤ (r' / r) * (N : ℝ) ^ 2 := by
      have hdiv : ((N : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2 < r' / r := by
        simpa [div_pow] using hNratio
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).mp hdiv
      linarith
    calc ((2 * ((N + 1) / 2) : ℕ) : ℝ) ^ 2 * x_walk
        ≤ ((N : ℝ) + 1) ^ 2 * x_walk := by gcongr
      _ ≤ ((r' / r) * (N : ℝ) ^ 2) * x_walk := by gcongr
      _ = (N : ℝ) ^ 2 * x1 := by
          rw [hx_walk, hx1]
          field_simp
  filter_upwards [ev_walk, ev_B, hBle, ev_scale] with N hW hBN hBtail hSc
  set n := ⌊(N : ℝ) ^ 2 * x1⌋₊
  set m := ⌊c * (N : ℝ) ^ 2⌋₊
  have hm_le : (m : ℝ) ≤ c * (N : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hlow := probMinorityAtMostEps_ge_one_sub_survProb_sub_binom (N := N) q hq0.le hq1.le
    (ones N) ε n m hm_le hε0 hε1
  have hn_ge : ⌊((2 * ((N + 1) / 2) : ℕ) : ℝ) ^ 2 * x_walk⌋₊ ≤ n :=
    Nat.floor_mono hSc
  have hsurv1 : OffendedVoterModel.Foundations.RandomWalk.survProb N (1 - q) n (ones N).card ≤
      OffendedVoterModel.Foundations.RandomWalk.survProb (2 * ((N + 1) / 2)) (1 - q) n ((N + 1) / 2) :=
    OffendedVoterModel.Foundations.RandomWalk.survProb_le_even_midpoint (by linarith) (by linarith) n (ones N).card
  have hsurv2 : OffendedVoterModel.Foundations.RandomWalk.survProb (2 * ((N + 1) / 2)) (1 - q) n ((N + 1) / 2) ≤
      OffendedVoterModel.Foundations.RandomWalk.survProb (2 * ((N + 1) / 2)) (1 - q)
        ⌊((2 * ((N + 1) / 2) : ℕ) : ℝ) ^ 2 * x_walk⌋₊ ((N + 1) / 2) :=
    OffendedVoterModel.Foundations.RandomWalk.survProb_antitone (by linarith) (by linarith) ((N + 1) / 2) hn_ge
  linarith

/-- **Minority-count lower bound (liminf form).** For fixed $q \in (0,1)$,
$\varepsilon \in (0, 1/2)$, and any sequence of initial opinion-1 sets on the complete graph,
$1 - S(\frac{q}{1-q}\varepsilon(1-\varepsilon)) \le \liminf_N \mathbb{P}(Z^{\min}_\infty \le \varepsilon N)$.

Again the minority-count condition only; see the section note above. -/
theorem minorityAtMostEps_liminf_ge (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (ones : ∀ N : ℕ, Finset (Fin N)) :
    1 - S (q / (1 - q) * (ε * (1 - ε))) ≤
      Filter.liminf (fun N : ℕ => probMinorityAtMostEps N q hq0.le hq1.le (ones N) ε)
        Filter.atTop := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hev := minorityAtMostEps_eventually_ge q hq0 hq1 ε hε0 hε1 ones hδ
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => probMinorityAtMostEps N q hq0.le hq1.le (ones N) ε) :=
    isBoundedUnder_of ⟨1, fun N : ℕ => probMinorityAtMostEps_le_one q hq0.le hq1.le (ones N) ε⟩
  have := le_liminf_of_le hbdd.isCoboundedUnder_ge hev
  linarith

end OffendedVoterModel.Proof
