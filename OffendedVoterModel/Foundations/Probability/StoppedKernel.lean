module

public import OffendedVoterModel.Foundations.Probability.PMF

open scoped BigOperators

public section

namespace OffendedVoterModel.Foundations.Probability

/-!
# First-entry comparison for a kernel frozen on a stopping set

This file proves the finite-horizon estimate underlying the multi-epoch bootstrap:
if a kernel `K` is frozen on a stopping set `stop`, and `stop` is covered by a "bad"
region (terminal mass at most `1`), a "near" region (terminal mass at most `Cb`), and a
"zero" region (terminal mass `0`), then the terminal mass of the original kernel `P`
is bounded by the stopped-kernel masses on the bad and near regions.

No strong Markov property is needed: the proof is a direct induction on the horizon,
using only the one-step recursion and the fact that `K` fixes `stop`.
-/

/-- Mass of a singleton under `PMF.pure`. -/
theorem massOf_pure {α : Type*} [Fintype α] [DecidableEq α] (a : α) (s : Finset α) :
    massOf (PMF.pure a) s = if a ∈ s then 1 else 0 := by
  classical
  by_cases ha : a ∈ s
  · rw [ite_eq_left ha]
    unfold massOf
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [PMF.pure_apply]
    · intro b _ hba
      simp [PMF.pure_apply, hba]
  · rw [ite_eq_right ha]
    unfold massOf
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b ≠ a := by
      intro h
      subst h
      exact ha hb
    simp [PMF.pure_apply, hba]

theorem massOf_le_one {α : Type*} [Fintype α] (p : PMF α) (s : Finset α) :
    massOf p s ≤ 1 := by
  have h := massOf_le_massOf p (Finset.subset_univ s)
  rwa [massOf_univ] at h

/-- A state fixed by the kernel is fixed by every iterate. -/
theorem iterateKernel_fixed_of_fixed {α : Type*} (K : α → PMF α) {a : α}
    (h : K a = PMF.pure a) (n : ℕ) : iterateKernel K n a = PMF.pure a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateKernel, ih, PMF.pure_bind, h]

/-- Peeling the first step of an iterate. -/
theorem iterateKernel_succ_eq_bind {α : Type*} (K : α → PMF α) (n : ℕ) (a : α) :
    iterateKernel K (n + 1) a = (K a).bind (iterateKernel K n) := by
  rw [show n + 1 = 1 + n by omega, ← iterateKernel_bind_iterateKernel]
  simp [iterateKernel]

/-- **Finite-horizon first-entry comparison.** Let `K` be frozen on `stop`, agree with `P`
off `stop`, and let `stop` be covered by `Bad`, `Near`, and a zero region. If the
terminal mass of `D` from `Near` is at most `Cb` and from the zero region is `0`, then
the horizon-`n` mass of `D` under `P` is bounded by the stopped-kernel masses on `Bad`
and `Near`. -/
theorem massOf_iterate_le_stopped
    {α : Type*} [Fintype α] [DecidableEq α]
    (P K : α → PMF α) (stop Bad Near : α → Prop)
    [DecidablePred stop] [DecidablePred Bad] [DecidablePred Near]
    (hK_stop : ∀ a, stop a → K a = PMF.pure a)
    (hK_off : ∀ a, ¬ stop a → K a = P a)
    (hBad_stop : ∀ a, Bad a → stop a)
    (hNear_stop : ∀ a, Near a → stop a)
    (hdisj : ∀ a, ¬ (Bad a ∧ Near a))
    (D : Finset α) (hD : ∀ a ∈ D, stop a)
    (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hNear : ∀ a, Near a → ∀ n, massOf (iterateKernel P n a) D ≤ Cb)
    (hZero : ∀ a, stop a → ¬ Bad a → ¬ Near a → ∀ n, massOf (iterateKernel P n a) D = 0)
    {s₀ : α} (hs₀ : ¬ stop s₀) (n : ℕ) :
    massOf (iterateKernel P n s₀) D ≤
      massOf (iterateKernel K n s₀) (Finset.univ.filter Bad) +
        Cb * massOf (iterateKernel K n s₀) (Finset.univ.filter Near) := by
  classical
  induction n generalizing s₀ with
  | zero =>
      have hD0 : massOf (PMF.pure s₀) D = 0 := by
        rw [massOf_pure, ite_eq_right]
        intro hs
        exact hs₀ (hD s₀ hs)
      have hB0 : massOf (PMF.pure s₀) (Finset.univ.filter Bad) = 0 := by
        rw [massOf_pure, ite_eq_right]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hB
        exact hs₀ (hBad_stop s₀ hB)
      have hN0 : massOf (PMF.pure s₀) (Finset.univ.filter Near) = 0 := by
        rw [massOf_pure, ite_eq_right]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hN
        exact hs₀ (hNear_stop s₀ hN)
      simp [iterateKernel, hD0, hB0, hN0]
  | succ n ih =>
      have hP : iterateKernel P (n + 1) s₀ = (P s₀).bind (iterateKernel P n) :=
        iterateKernel_succ_eq_bind P n s₀
      have hK : iterateKernel K (n + 1) s₀ = (K s₀).bind (iterateKernel K n) :=
        iterateKernel_succ_eq_bind K n s₀
      rw [hP, hK, hK_off s₀ hs₀]
      simp only [massOf_bind]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro t _
      by_cases hB : Bad t
      · have hstop_t : stop t := hBad_stop t hB
        have hfix : iterateKernel K n t = PMF.pure t :=
          iterateKernel_fixed_of_fixed K (hK_stop t hstop_t) n
        have hM : massOf (iterateKernel K n t) (Finset.univ.filter Bad) = 1 := by
          rw [hfix, massOf_pure, ite_eq_left]
          simp [hB]
        have hN : massOf (iterateKernel K n t) (Finset.univ.filter Near) = 0 := by
          rw [hfix, massOf_pure, ite_eq_right]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hNt
          exact hdisj t ⟨hB, hNt⟩
        have hF : massOf (iterateKernel P n t) D ≤ 1 := by
          have hle := massOf_le_massOf (iterateKernel P n t) (Finset.subset_univ D)
          rw [massOf_univ] at hle
          exact hle
        rw [hM, hN]
        have hp : 0 ≤ (P s₀ t).toReal := ENNReal.toReal_nonneg
        have h1 : (P s₀ t).toReal * 1 + Cb * ((P s₀ t).toReal * 0) = (P s₀ t).toReal := by ring
        rw [h1]
        exact mul_le_of_le_one_right hp hF
      · by_cases hN : Near t
        · have hstop_t : stop t := hNear_stop t hN
          have hfix : iterateKernel K n t = PMF.pure t :=
            iterateKernel_fixed_of_fixed K (hK_stop t hstop_t) n
          have hM : massOf (iterateKernel K n t) (Finset.univ.filter Bad) = 0 := by
            rw [hfix, massOf_pure, ite_eq_right]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hBt
            exact hdisj t ⟨hBt, hN⟩
          have hNmass : massOf (iterateKernel K n t) (Finset.univ.filter Near) = 1 := by
            rw [hfix, massOf_pure, ite_eq_left]
            simp [hN]
          have hF := hNear t hN n
          rw [hM, hNmass]
          have hp : 0 ≤ (P s₀ t).toReal := ENNReal.toReal_nonneg
          calc (P s₀ t).toReal * massOf (iterateKernel P n t) D
              ≤ (P s₀ t).toReal * Cb := mul_le_mul_of_nonneg_left hF hp
            _ = (P s₀ t).toReal * 0 + Cb * ((P s₀ t).toReal * 1) := by ring
        · by_cases hstop_t : stop t
          · have hF := hZero t hstop_t hB hN n
            have hM : 0 ≤ massOf (iterateKernel K n t) (Finset.univ.filter Bad) :=
              massOf_nonneg _ _
            have hNmass : 0 ≤ massOf (iterateKernel K n t) (Finset.univ.filter Near) :=
              massOf_nonneg _ _
            have hp : 0 ≤ (P s₀ t).toReal := ENNReal.toReal_nonneg
            rw [hF]
            have h1 : 0 ≤ (P s₀ t).toReal * massOf (iterateKernel K n t) (Finset.univ.filter Bad) :=
              mul_nonneg hp hM
            have h2 : 0 ≤ Cb * ((P s₀ t).toReal * massOf (iterateKernel K n t) (Finset.univ.filter Near)) :=
              mul_nonneg hCb (mul_nonneg hp hNmass)
            nlinarith
          · have ih' := ih hstop_t
            have hp : 0 ≤ (P s₀ t).toReal := ENNReal.toReal_nonneg
            calc (P s₀ t).toReal * massOf (iterateKernel P n t) D
                ≤ (P s₀ t).toReal * (massOf (iterateKernel K n t) (Finset.univ.filter Bad) +
                    Cb * massOf (iterateKernel K n t) (Finset.univ.filter Near)) :=
                  mul_le_mul_of_nonneg_left ih' hp
              _ = (P s₀ t).toReal * massOf (iterateKernel K n t) (Finset.univ.filter Bad) +
                    Cb * ((P s₀ t).toReal * massOf (iterateKernel K n t) (Finset.univ.filter Near)) := by ring

/-- One-step monotonicity of the frozen bad mass. -/
theorem massOf_stopped_bad_succ_ge {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → PMF α) (stop Bad : Finset α)
    (hBad : Bad ⊆ stop) (hfrozen : ∀ s ∈ stop, K s = PMF.pure s)
    (s0 : α) (n : ℕ) :
    massOf (iterateKernel K n s0) Bad ≤ massOf (iterateKernel K (n + 1) s0) Bad := by
  classical
  rw [iterateKernel, massOf_bind]
  have hleft : massOf (iterateKernel K n s0) Bad =
      ∑ t, (iterateKernel K n s0 t).toReal * (if t ∈ Bad then 1 else 0) := by
    have hterm : ∀ x, (iterateKernel K n s0 x).toReal * (if x ∈ Bad then 1 else 0) =
        if x ∈ Bad then (iterateKernel K n s0 x).toReal else 0 := by
      intro x
      by_cases hx : x ∈ Bad <;> simp [hx]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    rw [massOf]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hleft]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t ∈ Bad
  · have hfix : K t = PMF.pure t := hfrozen t (hBad ht)
    rw [hfix, massOf_pure]
  · rw [ite_eq_right ht, mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (massOf_nonneg _ _)

/-- The frozen bad mass is monotone in time. -/
theorem massOf_stopped_bad_mono {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → PMF α) (stop Bad : Finset α)
    (hBad : Bad ⊆ stop) (hfrozen : ∀ s ∈ stop, K s = PMF.pure s)
    (s0 : α) {n m : ℕ} (hnm : n ≤ m) :
    massOf (iterateKernel K n s0) Bad ≤ massOf (iterateKernel K m s0) Bad := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
      exact le_trans (ih (Nat.le_add_right n d))
        (massOf_stopped_bad_succ_ge K stop Bad hBad hfrozen s0 (n + d))

/-- **Pointwise dominance of the stopped kernel.** If `K` is frozen on `stop` and agrees
with `P` off `stop`, then for every state `u` outside `stop`, the mass at `u` under the
stopped kernel is at most the mass under the original kernel. -/
theorem iterateKernel_stopped_le_of_not_mem
    {α : Type*} [Fintype α] [DecidableEq α]
    (P K : α → PMF α) (stop : Finset α)
    (hfrozen : ∀ s ∈ stop, K s = PMF.pure s)
    (hagree : ∀ s ∉ stop, K s = P s)
    (s0 : α) (n : ℕ) {u : α} (hu : u ∉ stop) :
    iterateKernel K n s0 u ≤ iterateKernel P n s0 u := by
  classical
  induction n generalizing s0 with
  | zero =>
      simp [iterateKernel]
  | succ n ih =>
      by_cases hs0 : s0 ∈ stop
      · have hfix : iterateKernel K (n + 1) s0 = PMF.pure s0 :=
          iterateKernel_fixed_of_fixed K (hfrozen s0 hs0) (n + 1)
        rw [hfix, PMF.pure_apply]
        split_ifs with hus
        · exact False.elim (hu (hus ▸ hs0))
        · exact bot_le
      · rw [iterateKernel_succ_eq_bind, iterateKernel_succ_eq_bind, hagree s0 hs0]
        rw [PMF.bind_apply, PMF.bind_apply]
        apply tsum_le_tsum
        intro t
        by_cases ht : t ∈ stop
        · have hfix : iterateKernel K n t = PMF.pure t :=
            iterateKernel_fixed_of_fixed K (hfrozen t ht) n
          change (P s0 t) * (iterateKernel K n t) u ≤ (P s0 t) * (iterateKernel P n t) u
          rw [hfix, PMF.pure_apply]
          split_ifs with hut
          · exact False.elim (hu (hut ▸ ht))
          · simp
        · exact mul_le_mul_of_nonneg_left (ih t) (by simp)

/-- **Stopped-kernel tail comparison.** If `K` freezes on `stop` and `Bad ⊆ stop`, then
the bad mass at any later time is at most the bad mass at time `T` plus the mass outside
`stop` at time `T`. -/
theorem massOf_stopped_add_le {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → PMF α) (stop Bad : Finset α)
    (hBad : Bad ⊆ stop) (hfrozen : ∀ s ∈ stop, K s = PMF.pure s)
    (s0 : α) (T m : ℕ) :
    massOf (iterateKernel K (T + m) s0) Bad ≤
      massOf (iterateKernel K T s0) Bad + massOf (iterateKernel K T s0) stopᶜ := by
  classical
  rw [← iterateKernel_bind_iterateKernel]
  rw [massOf_bind]
  have hpoint : ∀ t, massOf (iterateKernel K m t) Bad ≤
      (if t ∈ Bad then 1 else 0) + (if t ∈ stopᶜ then 1 else 0) := by
    intro t
    by_cases htB : t ∈ Bad
    · have htstop : t ∈ stop := hBad htB
      have hfix := iterateKernel_fixed_of_fixed K (hfrozen t htstop) m
      rw [hfix, massOf_pure, ite_eq_left htB]
      split_ifs <;> norm_num
    · by_cases htstop : t ∈ stop
      · have hfix := iterateKernel_fixed_of_fixed K (hfrozen t htstop) m
        have hnotcomp : t ∉ stopᶜ := by simpa using htstop
        rw [hfix, massOf_pure, ite_eq_right htB]
        simp [hnotcomp]
      · have htcomp : t ∈ stopᶜ := by simpa using htstop
        have hle : massOf (iterateKernel K m t) Bad ≤ 1 := by
          have h := massOf_le_massOf (iterateKernel K m t) (Finset.subset_univ Bad)
          rwa [massOf_univ] at h
        rw [ite_eq_right htB, ite_eq_left htcomp]
        linarith
  have h1 : ∑ t, (iterateKernel K T s0 t).toReal * massOf (iterateKernel K m t) Bad ≤
      ∑ t, (iterateKernel K T s0 t).toReal *
        ((if t ∈ Bad then 1 else 0) + (if t ∈ stopᶜ then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_mul_of_nonneg_left (hpoint t) ENNReal.toReal_nonneg
  have hBadTerm : ∑ t, (iterateKernel K T s0 t).toReal * (if t ∈ Bad then 1 else 0) =
      massOf (iterateKernel K T s0) Bad := by
    have hterm : ∀ x, (iterateKernel K T s0 x).toReal * (if x ∈ Bad then 1 else 0) =
        if x ∈ Bad then (iterateKernel K T s0 x).toReal else 0 := by
      intro x
      by_cases hx : x ∈ Bad <;> simp [hx]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    rw [massOf]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hCompTerm : ∑ t, (iterateKernel K T s0 t).toReal * (if t ∈ stopᶜ then 1 else 0) =
      massOf (iterateKernel K T s0) stopᶜ := by
    have hterm : ∀ x, (iterateKernel K T s0 x).toReal * (if x ∈ stopᶜ then 1 else 0) =
        if x ∈ stopᶜ then (iterateKernel K T s0 x).toReal else 0 := by
      intro x
      by_cases hx : x ∈ stopᶜ <;> simp [hx]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    rw [massOf]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ t, (iterateKernel K T s0 t).toReal *
        ((if t ∈ Bad then 1 else 0) + (if t ∈ stopᶜ then 1 else 0)) =
      massOf (iterateKernel K T s0) Bad + massOf (iterateKernel K T s0) stopᶜ := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, hBadTerm, hCompTerm]
  linarith

/-- **Comparison of two stopped kernels.** If `stop₂ ⊆ stop₁` and the difference
`stop₁ \ stop₂` is contained in `Bad`, then the `Bad`-mass of the `stop₂`-stopped chain is
at most the `Bad`-mass of the `stop₁`-stopped chain. (The `stop₁`-chain freezes on the
difference, where it contributes full mass to `Bad`.) -/
theorem massOf_iterate_stopped_le_of_stop_subset
    {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → PMF α) {stop₁ stop₂ : α → Prop}
    [DecidablePred stop₁] [DecidablePred stop₂]
    (Bad : Finset α)
    (hsub : ∀ a, stop₂ a → stop₁ a)
    (hbad : ∀ a, stop₁ a → ¬ stop₂ a → a ∈ Bad)
    (n : ℕ) (a₀ : α) :
    massOf (iterateKernel (fun a => if stop₂ a then PMF.pure a else P a) n a₀) Bad ≤
      massOf (iterateKernel (fun a => if stop₁ a then PMF.pure a else P a) n a₀) Bad := by
  classical
  induction n generalizing a₀ with
  | zero => simp [iterateKernel]
  | succ n ih =>
    rw [iterateKernel_succ_eq_bind, iterateKernel_succ_eq_bind]
    by_cases h1 : stop₁ a₀
    · by_cases h2 : stop₂ a₀
      · rw [ite_eq_left h2, ite_eq_left h1, PMF.pure_bind, PMF.pure_bind]
        exact ih a₀
      · have hmem : a₀ ∈ Bad := hbad a₀ h1 h2
        have hfix₁ : iterateKernel (fun a => if stop₁ a then PMF.pure a else P a) n a₀ =
            PMF.pure a₀ :=
          iterateKernel_fixed_of_fixed _ (by simp [h1]) n
        have hR : massOf (iterateKernel (fun a => if stop₁ a then PMF.pure a else P a) n a₀)
            Bad = 1 := by
          rw [hfix₁, massOf_pure, ite_eq_left hmem]
        rw [ite_eq_right h2, ite_eq_left h1, PMF.pure_bind, hR, massOf_bind]
        have hsum : (∑ t : α, (P a₀ t).toReal) = 1 := by
          simpa [massOf] using massOf_univ (P a₀)
        calc ∑ t : α, (P a₀ t).toReal *
              massOf (iterateKernel (fun a => if stop₂ a then PMF.pure a else P a) n t) Bad
            ≤ ∑ t : α, (P a₀ t).toReal * 1 :=
              Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (massOf_le_one _ _) ENNReal.toReal_nonneg
          _ = 1 := by simp [hsum]
    · have h2 : ¬ stop₂ a₀ := fun h => h1 (hsub a₀ h)
      rw [ite_eq_right h1, ite_eq_right h2, massOf_bind, massOf_bind]
      exact Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (ih t) ENNReal.toReal_nonneg

end OffendedVoterModel.Foundations.Probability
