module

public import OffendedVoterModel.Proof.EpochDegreeSharp3

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# μ-stability tail bound

Bounds the probability that the mean spin `stateMeanSpin` moves by more than `δμ`
anywhere during the first `L` steps of the bootstrap-stopped chain.
-/

/-- Restrict a path to its first `n+1` states. -/
@[expose] def pathPrefix {α : Type*} {L n : ℕ} (hn : n ≤ L) (ω : Fin (L + 1) → α) :
    Fin (n + 1) → α :=
  fun k => ω ⟨k.1, by omega⟩

private lemma pathPMF_map_prefix {α : Type*} (K : α → PMF α) {L n : ℕ} (hn : n ≤ L) (s0 : α) :
    (OffendedVoterModel.Foundations.Probability.pathPMF K L s0).map (pathPrefix hn) =
      OffendedVoterModel.Foundations.Probability.pathPMF K n s0 := by
  induction L generalizing n s0 with
  | zero =>
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      simp only [OffendedVoterModel.Foundations.Probability.pathPMF_zero, PMF.pure_map]
      rfl
  | succ L ih =>
      cases n with
      | zero =>
          rw [OffendedVoterModel.Foundations.Probability.pathPMF_succ, PMF.map_bind]
          have hconst : ∀ s1 : α,
              ((OffendedVoterModel.Foundations.Probability.pathPMF K L s1).map (fun ω => Fin.cons s0 ω)).map
                (pathPrefix hn) = PMF.pure (fun _ : Fin 1 => s0) := by
            intro s1
            rw [PMF.map_comp]
            have hfun : (pathPrefix hn ∘ fun ω : Fin (L + 1) → α => Fin.cons s0 ω) =
                fun _ => (fun _ : Fin 1 => s0) := by
              funext ω k
              have hk : k = 0 := Fin.eq_zero k
              subst hk
              simp [pathPrefix]
            rw [hfun]
            exact PMF.map_const _ _
          simp_rw [hconst]
          rw [PMF.bind_const]
          rfl
      | succ n =>
          have hn' : n ≤ L := Nat.le_of_succ_le_succ hn
          rw [OffendedVoterModel.Foundations.Probability.pathPMF_succ, OffendedVoterModel.Foundations.Probability.pathPMF_succ, PMF.map_bind]
          apply congrArg (fun f => (K s0).bind f)
          funext s1
          rw [PMF.map_comp]
          have hfun : (pathPrefix hn ∘ fun ω : Fin (L + 1) → α => Fin.cons s0 ω) =
              (fun ω : Fin (n + 1) → α => Fin.cons s0 ω) ∘ pathPrefix hn' := by
            funext ω k
            refine Fin.cases ?_ ?_ k
            · simp [pathPrefix]
            · intro i
              let j : Fin (L + 1) := ⟨i.1, by omega⟩
              exact Fin.cons_succ (α := fun _ => α) s0 ω j
          rw [hfun, ← PMF.map_comp, ih hn' s1]

private lemma massOf_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : PMF α) (f : α → β) (S : Finset β) :
    OffendedVoterModel.Foundations.Probability.massOf (p.map f) S =
      OffendedVoterModel.Foundations.Probability.massOf p (Finset.univ.filter (fun x : α => f x ∈ S)) := by
  change OffendedVoterModel.Foundations.Probability.massOf (p.bind (fun x => PMF.pure (f x))) S = _
  rw [OffendedVoterModel.Foundations.Probability.massOf_bind]
  unfold OffendedVoterModel.Foundations.Probability.massOf
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x ∈ S
  · rw [ite_eq_left hx]
    rw [Finset.sum_eq_single (f x) (fun b _ hb => by simp [PMF.pure_apply, hb])
      (fun h => (h hx).elim)]
    simp [PMF.pure_apply]
  · rw [ite_eq_right hx]
    have h0 : ∑ a ∈ S, ((PMF.pure (f x)) a).toReal = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ f x := fun h => hx (h ▸ ha)
      simp [PMF.pure_apply, hne]
    rw [h0, mul_zero]

/-- **Prefix marginal of the path measure.** -/
theorem massOf_pathPMF_prefix {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → PMF α) {L n : ℕ} (hn : n ≤ L) (s0 : α) (S : Finset (Fin (n + 1) → α)) :
    OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0)
      (Finset.univ.filter (fun ω : Fin (L + 1) → α => pathPrefix hn ω ∈ S))
      = OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K n s0) S := by
  rw [← pathPMF_map_prefix K hn s0, massOf_map]

/-- The mean-spin increment, as a `1×1` matrix. -/
@[expose] noncomputable def muIncrement {N : ℕ} (s t : State N) : Matrix (Fin 1) (Fin 1) ℝ :=
  scalarMatrix (stateMeanSpin t - stateMeanSpin s)

/-- The mean-spin increment has zero conditional mean. -/
theorem expect_muIncrement {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) (hne : s.discordantEdges.Nonempty) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s) (muIncrement s) = 0 := by
  ext i j
  change OffendedVoterModel.Foundations.Probability.expect (stepPMF q hq0 hq1 s)
    (fun t => stateMeanSpin t - stateMeanSpin s) = 0
  exact expect_stepPMF_meanSpin q hq0 hq1 s hne

/-- The mean-spin increment is `O(1/N)`. -/
theorem norm_muIncrement_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : State N) (ht : t ∈ (stepPMF q hq0 hq1 s).support) :
    ‖muIncrement s t‖ ≤ 4 / (N : ℝ) := by
  refine (norm_scalarMatrix_le _).trans ?_
  have hsub : stateMeanSpin t - stateMeanSpin s =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (spinVec t i - spinVec s i) := by
    simp only [stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin, ← mul_sub,
      Finset.sum_sub_distrib]
  rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, (spinVec t i - spinVec s i)|
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |spinVec t i - spinVec s i| := by
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * 4 := by
        exact mul_le_mul_of_nonneg_left (sum_abs_spinVec_sub_le q hq0 hq1 s t ht) (by positivity)
    _ = 4 / (N : ℝ) := by ring

/-- **Prefix Freedman tail for the mean-spin martingale.** -/
theorem mass_muIncrement_prefix_tail_le {N : ℕ} (hF : External.DiscreteMatrixFreedmanStatement)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hN : 2 ≤ N)
    {ε η γ γt : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (n : ℕ) (s0 : State N) {t : ℝ} (ht : 0 < t) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) n s0)
      {ω : Fin (n + 1) → State N |
        t ≤ ‖∑ k : Fin n,
          stoppedIncrement (bootstrapStop q ε η γ γt N) (muIncrement)
            (ω k.castSucc) (ω k.succ)‖}
      ≤ 2 * Real.exp (-(t ^ 2) /
          (2 * ((n : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * t / 3))) := by
  have _ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨hq, hN, hε0, hη0, hη1, hγ0, hγ, hNbig⟩
  let W : FreedmanWitness (bootstrapStop q ε η γ γt N) q hq0 hq1 1 :=
    { Y := muIncrement
      R := 4 / (N : ℝ)
      hR := by positivity
      hsym := fun s t' => scalarMatrix_isSymm _
      hmean := fun s hs => expect_muIncrement q hq0 hq1 s
        (discordantEdges_nonempty_of_not_bootstrapStop hs)
      hjump := fun s t' _ ht' => norm_muIncrement_le q hq0 hq1 s t' ht' }
  simpa [W] using mass_freedman_stopped_tail_le hF W n s0 ht

lemma massOf_biUnion_le {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (p : PMF α) (I : Finset ι) (f : ι → Finset α) :
    OffendedVoterModel.Foundations.Probability.massOf p (I.biUnion f) ≤ ∑ i ∈ I, OffendedVoterModel.Foundations.Probability.massOf p (f i) := by
  induction I using Finset.induction_on with
  | empty =>
      simp [OffendedVoterModel.Foundations.Probability.massOf]
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (OffendedVoterModel.Foundations.Probability.massOf_union_le p (f a) (s.biUnion f)).trans
        (add_le_add le_rfl ih)

/-- **μ-stability tail.** The probability that the mean spin moves by more than `δμ`
anywhere in the first `L` steps is at most `(L+1)` Freedman tails. -/
theorem mass_muStability_tail_le {N L : ℕ} (hF : External.DiscreteMatrixFreedmanStatement)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 0 < q) (hN : 2 ≤ N)
    {ε η γ γt : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) {δμ : ℝ} (hδμ : 0 < δμ) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.pathPMF
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0)
      {ω : Fin (L + 1) → State N |
        ∃ k : Fin (L + 1),
          δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|}
      ≤ ((L : ℝ) + 1) *
          (2 * Real.exp (-(δμ ^ 2) /
            (2 * ((L : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3)))) := by
  let stop := bootstrapStop q ε η γ γt N
  let K := stoppedStep q hq0 hq1 stop
  have hsub :
      ({ω : Fin (L + 1) → State N |
          ∃ k : Fin (L + 1), δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|} :
        Finset (Fin (L + 1) → State N))
      ⊆ Finset.univ.biUnion (fun k : Fin (L + 1) =>
          Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
            δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
    exact hω
  have hterm : ∀ k : Fin (L + 1),
      OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0)
        (Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
          δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|))
      ≤ 2 * Real.exp (-(δμ ^ 2) /
          (2 * ((L : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3))) := by
    intro k
    have hk : k.1 ≤ L := Nat.le_of_lt_succ k.2
    let Sk : Finset (Fin (k.1 + 1) → State N) :=
      Finset.univ.filter (fun ω' : Fin (k.1 + 1) → State N =>
        δμ ≤ |stateMeanSpin (ω' (Fin.last k.1)) - stateMeanSpin (ω' 0)|)
    have heq_set :
        Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
          δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|)
        = Finset.univ.filter (fun ω : Fin (L + 1) → State N => pathPrefix hk ω ∈ Sk) := by
      ext ω
      simp [Sk, pathPrefix]
    rw [heq_set, massOf_pathPMF_prefix K hk s0 Sk]
    have hmono_supp :
        OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K k.1 s0) Sk
        ≤ OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K k.1 s0)
            {ω' : Fin (k.1 + 1) → State N |
              δμ ≤ ‖∑ j : Fin k.1,
                stoppedIncrement stop muIncrement (ω' j.castSucc) (ω' j.succ)‖} := by
      refine OffendedVoterModel.Foundations.Probability.massOf_filter_mono_support
        (OffendedVoterModel.Foundations.Probability.pathPMF K k.1 s0) _ _ ?_
      intro ω' hsupp hδ
      have htel := sum_stoppedIncrement_eq q hq0 hq1 (stop := stop)
        (fun s => scalarMatrix (stateMeanSpin s)) (fun _ => 0) k.1 s0 hsupp
      have hinc : (fun s t : State N =>
          (scalarMatrix (stateMeanSpin t) - scalarMatrix (stateMeanSpin s)) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ)) = muIncrement := by
        funext s t
        ext i j
        simp [muIncrement, scalarMatrix]
      rw [hinc] at htel
      simp only [ite_self, Finset.sum_const_zero, add_zero] at htel
      rw [htel]
      have hdiff : scalarMatrix (stateMeanSpin (ω' (Fin.last k.1))) -
          scalarMatrix (stateMeanSpin (ω' 0)) =
          scalarMatrix (stateMeanSpin (ω' (Fin.last k.1)) - stateMeanSpin (ω' 0)) := by
        ext i j
        simp [scalarMatrix]
      rw [hdiff, norm_scalarMatrix]
      exact hδ
    have hfreedman := mass_muIncrement_prefix_tail_le hF q hq0 hq1 hq hN
      (γt := γt) hε0 hη0 hη1 hγ0 hγ hNbig k.1 s0 hδμ
    have hexp_mono :
        2 * Real.exp (-(δμ ^ 2) /
          (2 * ((k.1 : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3)))
        ≤ 2 * Real.exp (-(δμ ^ 2) /
          (2 * ((L : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3))) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hden1 : 0 < 2 * ((k.1 : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3) := by
        positivity
      have hden_le :
          2 * ((k.1 : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3)
          ≤ 2 * ((L : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3) := by
        have hkR : (k.1 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hk
        gcongr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg δμ) hden1 hden_le
    exact (hmono_supp.trans hfreedman).trans hexp_mono
  calc OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0)
        {ω : Fin (L + 1) → State N |
          ∃ k : Fin (L + 1), δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|}
      ≤ OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0)
          (Finset.univ.biUnion (fun k : Fin (L + 1) =>
            Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
              δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|))) :=
        OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub
    _ ≤ ∑ k : Fin (L + 1),
          OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0)
            (Finset.univ.filter (fun ω : Fin (L + 1) → State N =>
              δμ ≤ |stateMeanSpin (ω k) - stateMeanSpin (ω 0)|)) :=
        massOf_biUnion_le _ _ _
    _ ≤ ∑ _k : Fin (L + 1),
          (2 * Real.exp (-(δμ ^ 2) /
            (2 * ((L : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3)))) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((L : ℝ) + 1) *
          (2 * Real.exp (-(δμ ^ 2) /
            (2 * ((L : ℝ) * (4 / (N : ℝ)) ^ 2 + (4 / (N : ℝ)) * δμ / 3)))) := by
        simp [Finset.sum_const, Finset.card_univ]

end OffendedVoterModel.Proof
