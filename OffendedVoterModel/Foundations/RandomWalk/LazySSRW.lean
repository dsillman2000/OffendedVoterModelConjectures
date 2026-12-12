module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

namespace OffendedVoterModel.Foundations.RandomWalk

/-!
# Killed lazy simple symmetric random walk (generic library layer)

Reusable finite-dimensional facts about the walk on $\{1,\dots,N-1\}$ with absorbing
boundaries $0$ and $N$. The laziness parameter $\alpha \in [0,1]$ is the probability of
staying put; $(1-\alpha)/2$ is the probability of moving to each neighbour.

This layer mentions nothing about the offended voter model and defines no paper-specific
constants. No Brownian motion or Donsker invariance principle is used: the discrete sine
modes below are the elementary substitute.
-/

/-- Indicator of the interior $\{1,\dots,N-1\}$: the survival state at time zero. -/
@[expose] def interiorIndicator (N x : ℕ) : ℝ :=
  if 0 < x ∧ x < N then 1 else 0

/-- One step of the walk killed at $0$ and $N$. Outside the interior the value is $0$,
which implements absorption. -/
@[expose] noncomputable def step (N : ℕ) (α : ℝ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if 0 < x ∧ x < N then
    α * f x + ((1 - α) / 2) * (f (x - 1) + f (x + 1))
  else 0

/-- Probability that the walk started at $x$ is still in the interior after $n$ steps. -/
@[expose] noncomputable def survProb (N : ℕ) (α : ℝ) (n : ℕ) (x : ℕ) : ℝ :=
  (step N α)^[n] (interiorIndicator N) x

/-- Dirichlet sine mode $\sin(k\pi x/N)$ on the interior, zero at the boundaries. -/
@[expose] noncomputable def sinMode (N k x : ℕ) : ℝ :=
  if 0 < x ∧ x < N then Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) else 0

/-- Eigenvalue of `step` on `sinMode N k`: $\alpha + (1-\alpha)\cos(k\pi/N)$. -/
@[expose] noncomputable def eigval (N k : ℕ) (α : ℝ) : ℝ :=
  α + (1 - α) * Real.cos ((k : ℝ) * Real.pi / (N : ℝ))

theorem interiorIndicator_nonneg (N x : ℕ) : 0 ≤ interiorIndicator N x := by
  unfold interiorIndicator
  split <;> norm_num

theorem interiorIndicator_le_one (N x : ℕ) : interiorIndicator N x ≤ 1 := by
  unfold interiorIndicator
  split <;> norm_num

theorem step_nonneg {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℕ) : 0 ≤ step N α f x := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    have hstay : 0 ≤ α * f x := mul_nonneg h0 (hf x)
    have hmove : 0 ≤ ((1 - α) / 2) * (f (x - 1) + f (x + 1)) := by
      have hβ : 0 ≤ (1 - α) / 2 := by nlinarith
      exact mul_nonneg hβ (add_nonneg (hf (x - 1)) (hf (x + 1)))
    linarith
  · simp [h]

theorem step_mono {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f g : ℕ → ℝ} (hfg : ∀ x, f x ≤ g x) (x : ℕ) : step N α f x ≤ step N α g x := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    have hβ : 0 ≤ (1 - α) / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (hfg x) h0,
      mul_le_mul_of_nonneg_left (add_le_add (hfg (x - 1)) (hfg (x + 1))) hβ]
  · simp [h]

theorem step_le_one {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ x, f x ≤ 1) (x : ℕ) : step N α f x ≤ 1 := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    have hβ : 0 ≤ (1 - α) / 2 := by nlinarith
    have hsum : f (x - 1) + f (x + 1) ≤ 2 := by nlinarith [hf (x - 1), hf (x + 1)]
    nlinarith [mul_le_mul_of_nonneg_left (hf x) h0, mul_le_mul_of_nonneg_left hsum hβ]
  · simp [h]

theorem survProb_nonneg {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n x : ℕ) :
    0 ≤ survProb N α n x := by
  unfold survProb
  induction n generalizing x with
  | zero => exact interiorIndicator_nonneg N x
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_nonneg h0 h1 ih x

theorem survProb_le_one {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n x : ℕ) :
    survProb N α n x ≤ 1 := by
  unfold survProb
  induction n generalizing x with
  | zero => exact interiorIndicator_le_one N x
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_le_one h0 h1 ih x

private theorem step_iterate_succ_le {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∀ n x : ℕ, step N α ((step N α)^[n] (interiorIndicator N)) x ≤
      (step N α)^[n] (interiorIndicator N) x
  | 0, x => by
      unfold interiorIndicator
      by_cases hx : 0 < x ∧ x < N
      · simp [hx]
        exact step_le_one h0 h1 (interiorIndicator_le_one N) x
      · simp [step, hx]
  | n + 1, x => by
      rw [Function.iterate_succ_apply']
      exact step_mono h0 h1 (step_iterate_succ_le h0 h1 n) x

theorem survProb_antitone {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : ℕ) :
    Antitone (fun n => survProb N α n x) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  unfold survProb
  rw [Function.iterate_succ_apply']
  exact step_iterate_succ_le h0 h1 n x

private lemma sinMode_pred {N k x : ℕ} (hx0 : 0 < x) (hxN : x < N) :
    sinMode N k (x - 1) = Real.sin ((k : ℝ) * Real.pi * ((x : ℝ) - 1) / (N : ℝ)) := by
  unfold sinMode
  by_cases h : 0 < x - 1
  · have hlt : x - 1 < N := by omega
    simp [h, hlt, Nat.cast_sub (by omega : 1 ≤ x)]
  · have hx1 : x = 1 := by omega
    subst x
    simp

private lemma sinMode_succ {N k x : ℕ} (hx0 : 0 < x) (hxN : x < N) :
    sinMode N k (x + 1) = Real.sin ((k : ℝ) * Real.pi * ((x : ℝ) + 1) / (N : ℝ)) := by
  unfold sinMode
  by_cases h : x + 1 < N
  · simp [h, show 0 < x + 1 by omega]
  · have hxN' : x + 1 = N := by omega
    have hN0 : N ≠ 0 := by omega
    subst N
    have hdiv : (k : ℝ) * Real.pi * ((x : ℝ) + 1) / ((x + 1 : ℕ) : ℝ) =
        (k : ℝ) * Real.pi := by
      push_cast
      field_simp
    rw [hdiv, Real.sin_nat_mul_pi]
    simp

private lemma sin_add_pred_succ {N k x : ℕ} (hx0 : 0 < x) (hxN : x < N) :
    Real.sin ((k : ℝ) * Real.pi * ((x : ℝ) - 1) / (N : ℝ)) +
      Real.sin ((k : ℝ) * Real.pi * ((x : ℝ) + 1) / (N : ℝ)) =
    2 * Real.cos ((k : ℝ) * Real.pi / (N : ℝ)) *
      Real.sin ((k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    exact_mod_cast (ne_of_gt this)
  have hpred : (k : ℝ) * Real.pi * ((x : ℝ) - 1) / (N : ℝ) =
      (k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ) - (k : ℝ) * Real.pi / (N : ℝ) := by
    field_simp
  have hsucc : (k : ℝ) * Real.pi * ((x : ℝ) + 1) / (N : ℝ) =
      (k : ℝ) * Real.pi * (x : ℝ) / (N : ℝ) + (k : ℝ) * Real.pi / (N : ℝ) := by
    field_simp
  rw [hpred, hsucc, Real.sin_sub, Real.sin_add]
  ring

theorem step_sinMode (N k : ℕ) (α : ℝ) (x : ℕ) :
    step N α (sinMode N k) x = eigval N k α * sinMode N k x := by
  by_cases hx : 0 < x ∧ x < N
  · unfold step eigval
    rw [sinMode_pred hx.1 hx.2, sinMode_succ hx.1 hx.2]
    simp [hx, sinMode]
    rw [sin_add_pred_succ hx.1 hx.2]
    ring
  · simp [step, sinMode, hx]

theorem step_smul_apply (N : ℕ) (α c : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    step N α (fun y => c * f y) x = c * step N α f x := by
  unfold step
  by_cases h : 0 < x ∧ x < N
  · simp [h]
    ring
  · simp [h]

theorem step_iterate_sinMode (N k n : ℕ) (α : ℝ) (x : ℕ) :
    (step N α)^[n] (sinMode N k) x = (eigval N k α) ^ n * sinMode N k x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hfun : (step N α)^[n] (sinMode N k) =
          fun y => (eigval N k α) ^ n * sinMode N k y := by
        funext y
        exact ih y
      rw [hfun, step_smul_apply, step_sinMode]
      ring

/-- Increasing the interval cannot decrease one step of a nonnegative function. -/
theorem step_le_step_succ_N {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℕ) :
    step N α f x ≤ step (N + 1) α f x := by
  unfold step
  split_ifs with h₁ h₂
  · rfl
  · exfalso
    omega
  · have hxN : x = N := by omega
    subst x
    have hβ : 0 ≤ (1 - α) / 2 := by nlinarith
    have hstay : 0 ≤ α * f N := mul_nonneg h0 (hf N)
    have hmove : 0 ≤ ((1 - α) / 2) * (f (N - 1) + f (N + 1)) :=
      mul_nonneg hβ (add_nonneg (hf (N - 1)) (hf (N + 1)))
    linarith
  · rfl

/-- The chain mass stays zero outside the interior. -/
private theorem iterate_interior_eq_zero_of_ge {N n y : ℕ} {α : ℝ} (hy : N ≤ y) :
    (step N α)^[n] (interiorIndicator N) y = 0 := by
  induction n with
  | zero =>
      have hnot : ¬ y < N := by omega
      simp [interiorIndicator, hnot]
  | succ n ih =>
      have hnot : ¬ y < N := by omega
      rw [Function.iterate_succ_apply']
      simp [step, hnot]

/-- The survival probability is monotone in the interval size. -/
theorem survProb_mono_N {N n x : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hx : x ≤ N) :
    survProb N α n x ≤ survProb (N + 1) α n x := by
  induction n generalizing x with
  | zero =>
      simp only [survProb, Function.iterate_zero_apply]
      unfold interiorIndicator
      split_ifs with h₁ h₂
      · rfl
      · exfalso
        omega
      · simp
      · rfl
  | succ n ih =>
      rw [survProb, Function.iterate_succ_apply', survProb, Function.iterate_succ_apply']
      let fN := (step N α)^[n] (interiorIndicator N)
      let fN' := (step (N + 1) α)^[n] (interiorIndicator (N + 1))
      calc
        step N α fN x ≤ step N α fN' x := by
          apply step_mono h0 h1
          intro y
          by_cases hybig : y ≤ N + 1
          · by_cases hy : y ≤ N
            · exact ih hy
            · have hyN : y = N + 1 := by omega
              subst y
              have hzero : fN (N + 1) = 0 := by
                dsimp [fN]
                exact iterate_interior_eq_zero_of_ge (α := α) (by omega)
              rw [hzero]
              dsimp [fN']
              exact survProb_nonneg h0 h1 n (N + 1)
          · have hzeroN : fN y = 0 := by
              dsimp [fN]
              exact iterate_interior_eq_zero_of_ge (α := α) (by omega)
            have hzeroN' : fN' y = 0 := by
              dsimp [fN']
              exact iterate_interior_eq_zero_of_ge (α := α) (by omega)
            rw [hzeroN, hzeroN']
        _ ≤ step (N + 1) α fN' x := by
          apply step_le_step_succ_N h0 h1
          intro y
          exact survProb_nonneg h0 h1 n y

/-- Reflection of a function about the midpoint of $\{1,\dots,N-1\}$. -/
private theorem step_reflect {N : ℕ} {α : ℝ} (f : ℕ → ℝ) (x : ℕ) :
    step N α (fun y => f (N - y)) x = step N α f (N - x) := by
  unfold step
  split_ifs with h₁ h₂
  · have hNx : 0 < N - x ∧ N - x < N := by omega
    simp
    have h1 : N - (x - 1) = N - x + 1 := by omega
    have h2 : N - (x + 1) = N - x - 1 := by omega
    rw [h1, h2]
    left
    ring_nf
  · exfalso
    omega
  · exfalso
    omega
  · rfl

/-- The walk is symmetric under reflection of the interior. -/
theorem survProb_reflect {N n x : ℕ} {α : ℝ} (hx : x < N) :
    survProb N α n x = survProb N α n (N - x) := by
  induction n generalizing x with
  | zero =>
      simp only [survProb, Function.iterate_zero_apply]
      unfold interiorIndicator
      split_ifs with h₁ h₂
      · rfl
      · exfalso
        omega
      · exfalso
        omega
      · rfl
  | succ n ih =>
      rw [survProb, Function.iterate_succ_apply', survProb, Function.iterate_succ_apply']
      have hfun : (step N α)^[n] (interiorIndicator N) =
          fun y => ((step N α)^[n] (interiorIndicator N)) (N - y) := by
        funext y
        by_cases hy : y < N
        · exact ih hy
        · have hy0 : N - y = 0 := by omega
          rw [hy0]
          have hzero : ((step N α)^[n] (interiorIndicator N)) 0 = 0 := by
            induction n with
            | zero => simp [interiorIndicator]
            | succ n ih0 =>
                rw [Function.iterate_succ_apply']
                simp [step]
          rw [hzero]
          have hyzero : ((step N α)^[n] (interiorIndicator N)) y = 0 := by
            induction n with
            | zero => simp [interiorIndicator, hy]
            | succ n ih0 =>
                rw [Function.iterate_succ_apply']
                simp [step, hy]
          rw [hyzero]
      rw [hfun]
      trans step N α ((step N α)^[n] (interiorIndicator N)) (N - x)
      · exact step_reflect ((step N α)^[n] (interiorIndicator N)) x
      · rw [← hfun]

/-- Survival probability is monotone in the domain size $N$. -/
theorem survProb_mono_N_le {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (n x : ℕ) : survProb N₁ α n x ≤ survProb N₂ α n x := by
  unfold survProb
  induction n generalizing x with
  | zero =>
      simp only [Function.iterate_zero_apply]
      unfold interiorIndicator
      by_cases hx : 0 < x ∧ x < N₁
      · have hx2 : 0 < x ∧ x < N₂ := ⟨hx.1, lt_of_lt_of_le hx.2 hN⟩
        simp [hx, hx2]
      · simp only [hx, ↓reduceIte]
        split_ifs <;> norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hstep : ∀ g : ℕ → ℝ, (∀ y, 0 ≤ g y) →
          ∀ y, step N₁ α g y ≤ step N₂ α g y := by
        intro g hg y
        unfold step
        by_cases hy : 0 < y ∧ y < N₁
        · have hy2 : 0 < y ∧ y < N₂ := ⟨hy.1, lt_of_lt_of_le hy.2 hN⟩
          simp [hy, hy2]
        · simp only [hy, ↓reduceIte]
          exact step_nonneg h0 h1 hg y
      have hnonneg : ∀ y, 0 ≤ (step N₁ α)^[n] (interiorIndicator N₁) y :=
        fun y => survProb_nonneg h0 h1 n y
      exact le_trans (hstep _ hnonneg x) (step_mono h0 h1 ih x)

private structure ConcaveSymm (M : ℕ) (f : ℕ → ℝ) : Prop where
  zero_val : f 0 = 0
  ge_val : ∀ y, 2 * M ≤ y → f y = 0
  nonneg : ∀ y, 0 ≤ f y
  symm : ∀ y, y ≤ 2 * M → f (2 * M - y) = f y
  concave : ∀ y, 0 < y → y < 2 * M → f (y - 1) + f (y + 1) ≤ 2 * f y

private theorem concaveSymm_interiorIndicator (M : ℕ) :
    ConcaveSymm M (interiorIndicator (2 * M)) where
  zero_val := by simp [interiorIndicator]
  ge_val y hy := by simp [interiorIndicator]; omega
  nonneg y := interiorIndicator_nonneg (2 * M) y
  symm y hy := by
    unfold interiorIndicator
    by_cases h : 0 < y ∧ y < 2 * M
    · have h2 : 0 < 2 * M - y ∧ 2 * M - y < 2 * M := by omega
      simp [h, h2]
    · have h2 : ¬(0 < 2 * M - y ∧ 2 * M - y < 2 * M) := by omega
      simp only [h, h2, ↓reduceIte]
  concave y hy0 hyM := by
    unfold interiorIndicator
    have h1 : 0 < y ∧ y < 2 * M := ⟨hy0, hyM⟩
    simp only [h1, and_self, ↓reduceIte]
    split_ifs <;> norm_num

private theorem concaveSymm_step {M : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : ℕ → ℝ} (hf : ConcaveSymm M f) :
    ConcaveSymm M (step (2 * M) α f) where
  zero_val := by simp [step]
  ge_val y hy := by simp [step]; omega
  nonneg y := step_nonneg h0 h1 hf.nonneg y
  symm y hy := by
    unfold step
    by_cases h : 0 < y ∧ y < 2 * M
    · have h2 : 0 < 2 * M - y ∧ 2 * M - y < 2 * M := by omega
      simp only [h, h2]
      have hs0 := hf.symm y hy
      have hs1 := hf.symm (y + 1) (by omega)
      have hs2 := hf.symm (y - 1) (by omega)
      rw [show 2 * M - y - 1 = 2 * M - (y + 1) by omega]
      rw [show 2 * M - y + 1 = 2 * M - (y - 1) by omega]
      rw [hs0, hs1, hs2]
      ring_nf
    · have h2 : ¬(0 < 2 * M - y ∧ 2 * M - y < 2 * M) := by omega
      simp only [h, h2, ↓reduceIte]
  concave y hy0 hyM := by
    have hstep_eq : ∀ z, 0 < z → z < 2 * M →
        step (2 * M) α f z = f z + ((1 - α) / 2) * (f (z - 1) + f (z + 1) - 2 * f z) := by
      intro z hz0 hzM
      unfold step
      simp only [hz0, hzM, and_self, ↓reduceIte]
      ring
    have hD : ∀ z, 0 < z → z < 2 * M → f (z - 1) + f (z + 1) - 2 * f z ≤ 0 :=
      fun z hz0 hzM => sub_nonpos.mpr (hf.concave z hz0 hzM)
    have hD0 : ∀ z, z = 0 ∨ z = 2 * M →
        step (2 * M) α f z = f z := by
      intro z hz
      rcases hz with rfl | rfl
      · simp [step, hf.zero_val]
      · simp [step, hf.ge_val (2 * M) le_rfl]
    have hleft : step (2 * M) α f (y - 1) = f (y - 1) +
        (if 1 < y then ((1 - α) / 2) * (f (y - 2) + f y - 2 * f (y - 1)) else 0) := by
      by_cases hy1 : 1 < y
      · simp only [hy1, ↓reduceIte]
        have := hstep_eq (y - 1) (by omega) (by omega)
        rwa [show y - 1 - 1 = y - 2 by omega, show y - 1 + 1 = y by omega] at this
      · have hy_eq : y - 1 = 0 := by omega
        simp only [hy1, ↓reduceIte, add_zero]
        exact hD0 (y - 1) (Or.inl hy_eq)
    have hright : step (2 * M) α f (y + 1) = f (y + 1) +
        (if y + 1 < 2 * M then ((1 - α) / 2) * (f y + f (y + 2) - 2 * f (y + 1)) else 0) := by
      by_cases hy2 : y + 1 < 2 * M
      · simp only [hy2, ↓reduceIte]
        have := hstep_eq (y + 1) (by omega) hy2
        rwa [show y + 1 - 1 = y by omega, show y + 1 + 1 = y + 2 by omega] at this
      · have hy_eq : y + 1 = 2 * M := by omega
        simp only [hy2, ↓reduceIte, add_zero]
        exact hD0 (y + 1) (Or.inr hy_eq)
    have hmid := hstep_eq y hy0 hyM
    have hc : 0 ≤ (1 - α) / 2 := by linarith
    have hterm1 : (if 1 < y then ((1 - α) / 2) * (f (y - 2) + f y - 2 * f (y - 1)) else 0) ≤ 0 := by
      split_ifs with hy1
      · exact mul_nonpos_of_nonneg_of_nonpos hc (hD (y - 1) (by omega) (by omega) |> fun h => by
          rwa [show y - 1 - 1 = y - 2 by omega, show y - 1 + 1 = y by omega] at h)
      · exact le_rfl
    have hterm2 : (if y + 1 < 2 * M then ((1 - α) / 2) * (f y + f (y + 2) - 2 * f (y + 1)) else 0) ≤ 0 := by
      split_ifs with hy2
      · exact mul_nonpos_of_nonneg_of_nonpos hc (hD (y + 1) (by omega) hy2 |> fun h => by
          rwa [show y + 1 - 1 = y by omega, show y + 1 + 1 = y + 2 by omega] at h)
      · exact le_rfl
    have hmid_bound : -2 * ((1 - α) / 2) * (f (y - 1) + f (y + 1) - 2 * f y) ≤
        -(f (y - 1) + f (y + 1) - 2 * f y) := by
      have h12 : 2 * ((1 - α) / 2) = 1 - α := by ring
      have hnonpos := hD y hy0 hyM
      nlinarith
    linarith

private theorem concaveSymm_le_mid {M : ℕ} {f : ℕ → ℝ} (hf : ConcaveSymm M f) (x : ℕ) :
    f x ≤ f M := by
  have hmono : ∀ a b, a ≤ b → b ≤ M → f a ≤ f b := by
    have hstep : ∀ y, y < M → f y ≤ f (y + 1) := by
      have hdown : ∀ k, k < M → f (M - k - 1) ≤ f (M - k) := by
        intro k hk
        induction k with
        | zero =>
            have hM0 : 0 < M := by omega
            have hc := hf.concave M hM0 (by omega)
            have hs := hf.symm (M - 1) (by omega)
            rw [show 2 * M - (M - 1) = M + 1 by omega] at hs
            rw [hs] at hc
            simp only [Nat.sub_zero]
            linarith
        | succ k ih =>
            have hk' : k < M := by omega
            have hstep_prev := ih hk'
            have hpos : 0 < M - (k + 1) := by omega
            have hc := hf.concave (M - (k + 1)) hpos (by omega)
            rw [show M - (k + 1) - 1 = M - (k + 1) - 1 by rfl,
                show M - (k + 1) + 1 = M - k by omega] at hc
            rw [show M - k - 1 = M - (k + 1) by omega] at hstep_prev
            linarith
      intro y hy
      have h1 := hdown (M - 1 - y) (by omega)
      rwa [show M - (M - 1 - y) - 1 = y by omega,
           show M - (M - 1 - y) = y + 1 by omega] at h1
    intro a b hab hbM
    induction b with
    | zero =>
        have ha : a = 0 := by omega
        subst ha; exact le_rfl
    | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (ih (by omega) (by omega)) (hstep b (by omega))
  by_cases hxM : x ≤ M
  · exact hmono x M hxM le_rfl
  · by_cases hx2M : x ≤ 2 * M
    · rw [← hf.symm x hx2M]
      exact hmono (2 * M - x) M (by omega) le_rfl
    · rw [hf.ge_val x (by omega)]
      exact hf.nonneg M

/-- On an even interval $\{0,\dots,2M\}$, the survival probability is maximized at the midpoint $M$. -/
theorem survProb_even_le_midpoint {M : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n x : ℕ) :
    survProb (2 * M) α n x ≤ survProb (2 * M) α n M := by
  have hcs : ConcaveSymm M ((step (2 * M) α)^[n] (interiorIndicator (2 * M))) := by
    induction n with
    | zero => exact concaveSymm_interiorIndicator M
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact concaveSymm_step h0 h1 ih
  exact concaveSymm_le_mid hcs x

/-- Any survival probability on $\{0,\dots,N\}$ is bounded above by the midpoint survival
probability on $\{0,\dots,2\lceil N/2\rceil\}$. -/
theorem survProb_le_even_midpoint {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n x : ℕ) :
    survProb N α n x ≤ survProb (2 * ((N + 1) / 2)) α n ((N + 1) / 2) :=
  le_trans (survProb_mono_N_le (by omega) h0 h1 n x) (survProb_even_le_midpoint h0 h1 n x)

end OffendedVoterModel.Foundations.RandomWalk
