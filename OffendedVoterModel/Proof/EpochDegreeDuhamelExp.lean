module

public import OffendedVoterModel.Proof.EpochDegreeDuhamel

open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Exact `d`/`λ` formulas and deterministic Duhamel expansion of `W_v`

Establishes the zero-mass identity for `E_A`, the exact formulas for the discordant-edge count
`d` and contraction rate `λ` in terms of `μ` and `σᵀ E_A σ`, and the deterministic Duhamel
expansion of `W_v = (E_A φ)_v` along active steps.
-/

/-- The frozen contraction rate at the epoch start (`2q/(N(1 - μ_0^2))`). -/
@[expose] noncomputable def lambdaRate0 {N : ℕ} (q : ℝ) (s : State N) : ℝ :=
  2 * q / ((N : ℝ) * (1 - (stateMeanSpin s) ^ 2))

private lemma sum_adjMatrix_eq {N : ℕ} (s : State N) :
    (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) = 2 * (s.edges.card : ℝ) := by
  have h1 : ∀ i j : Fin N,
      adjMatrix s i j = ∑ e ∈ s.edges, (if s(i, j) = e then (1 : ℝ) else 0) := by
    intro i j
    unfold adjMatrix
    rw [Finset.sum_ite_eq]
  simp_rw [h1]
  trans ∑ e ∈ s.edges, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)
  · calc ∑ i : Fin N, ∑ j : Fin N, ∑ e ∈ s.edges, (if s(i, j) = e then (1 : ℝ) else 0)
        = ∑ i : Fin N, ∑ e ∈ s.edges, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e ∈ s.edges, ∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0) :=
            Finset.sum_comm
  · have h2 : ∀ e ∈ s.edges,
        (∑ i : Fin N, ∑ j : Fin N, (if s(i, j) = e then (1 : ℝ) else 0)) = 2 := by
      intro e he
      have hnd := s.loopless e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
        have hsplit : ∀ i j : Fin N,
            (if s(i, j) = s(a, b) then (1 : ℝ) else 0) =
              (if i = a ∧ j = b then (1 : ℝ) else 0) +
                (if i = b ∧ j = a then (1 : ℝ) else 0) := by
          intro i j
          simp only [Sym2.eq_iff]
          by_cases h1 : i = a ∧ j = b
          · simp [h1, hab]
          · by_cases h2 : i = b ∧ j = a
            · simp [h2, hab.symm]
            · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp [ite_and]
        norm_num
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    ring

private lemma sum_onesMatrix_sub_one {N : ℕ} :
    (∑ i : Fin N, ∑ j : Fin N, (onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) i j) =
      (N : ℝ) * ((N : ℝ) - 1) := by
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, (onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) i j) = (N : ℝ) - 1 := by
    intro i
    simp [onesMatrix, Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib]
  simp_rw [hrow]
  simp
  ring

/-- The perturbation `E_A` has total mass zero. -/
theorem sum_adjPerturb_eq_zero {N : ℕ} (s : State N) :
    (∑ i : Fin N, ∑ j : Fin N, adjPerturb s i j) = 0 := by
  have hsub : ∀ i j : Fin N,
      adjPerturb s i j = adjMatrix s i j - edgeDensity N s * (onesMatrix N - 1) i j :=
    fun _ _ => rfl
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_adjMatrix_eq s, sum_onesMatrix_sub_one]
  by_cases hN : 2 ≤ N
  · have hC : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
      rw [Nat.cast_div h1 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
        Nat.cast_one, Nat.cast_ofNat]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    unfold edgeDensity
    rw [hC]
    field_simp [hNne, hNm1]
    ring
  · have hempty : s.edges = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hnd := s.loopless e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
        omega
    have hN01 : (N : ℝ) * ((N : ℝ) - 1) = 0 := by
      have : N = 0 ∨ N = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    simp [hempty, hN01]

/-- **Exact formula for the discordant-edge count.** -/
theorem discCard_eq_four {N : ℕ} (s : State N) (hN : 0 < N) :
    (s.discordantEdges.card : ℝ) =
      (edgeDensity N s * (N : ℝ) ^ 2 * (1 - (stateMeanSpin s) ^ 2) -
          spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s)) / 4 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_spin : (∑ i : Fin N, spinVec s i) = (N : ℝ) * stateMeanSpin s := by
    simp only [stateMeanSpin, OffendedVoterModel.Proof.SpinProduct.meanSpin]
    field_simp [hNR]
  have hsum_sq : (∑ i : Fin N, (spinVec s i) ^ 2) = (N : ℝ) := by
    have h1 : ∀ i : Fin N, (spinVec s i) ^ 2 = 1 := by
      intro i
      unfold spinVec
      split_ifs <;> norm_num
    simp [h1]
  have hA : adjMatrix s = edgeDensity N s • (onesMatrix N - 1) + adjPerturb s := by
    unfold adjPerturb
    abel
  have hsumA : (∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) =
      edgeDensity N s * ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [hA]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_onesMatrix_sub_one, sum_adjPerturb_eq_zero, add_zero]
  have hquad_JI :
      spinVec s ⬝ᵥ ((onesMatrix N - (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ spinVec s) =
        (N : ℝ) ^ 2 * (stateMeanSpin s) ^ 2 - (N : ℝ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h1 : spinVec s ⬝ᵥ (onesMatrix N *ᵥ spinVec s) = (∑ i : Fin N, spinVec s i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, onesMatrix, Matrix.of_apply, one_mul,
        ← Finset.sum_mul, sq]
    have h2 : spinVec s ⬝ᵥ spinVec s = ∑ i : Fin N, (spinVec s i) ^ 2 := by
      simp only [dotProduct, sq]
    rw [h1, h2, hsum_spin, hsum_sq]
    ring
  have hquadA :
      spinVec s ⬝ᵥ (adjMatrix s *ᵥ spinVec s) =
        edgeDensity N s * ((N : ℝ) ^ 2 * (stateMeanSpin s) ^ 2 - (N : ℝ)) +
          spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s) := by
    rw [hA, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hquad_JI]
  have hdisc2 : 2 * (s.discordantEdges.card : ℝ) =
      (1 / 2 : ℝ) * ((∑ i : Fin N, ∑ j : Fin N, adjMatrix s i j) -
        spinVec s ⬝ᵥ (adjMatrix s *ᵥ spinVec s)) := by
    rw [← sum_discAdjMatrix_eq s, discAdjMatrix_eq_half_sub_conj s]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsumA, hquadA] at hdisc2
  linarith

/-- **Contraction rate in terms of `μ` and `σᵀ E_A σ`.** -/
theorem lambdaRate_eq_four {N : ℕ} (q : ℝ) (s : State N) (hN : 0 < N)
    (hd : (s.discordantEdges.card : ℝ) ≠ 0) :
    lambdaRate q s =
      2 * q / ((N : ℝ) * (1 - (stateMeanSpin s) ^ 2 -
        (spinVec s ⬝ᵥ ((adjPerturb s) *ᵥ spinVec s)) /
          (edgeDensity N s * (N : ℝ) ^ 2))) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_pos : 0 < s.discordantEdges.card := by
    by_contra h
    have : s.discordantEdges.card = 0 := by omega
    exact hd (by simp [this])
  have he_ne : s.edges.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hd_pos
    exact ⟨e, (Finset.mem_filter.mp he).1⟩
  have hN2 : 2 ≤ N := by
    obtain ⟨e, he⟩ := he_ne
    have hnd := s.loopless e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
      omega
  have hp_ne : edgeDensity N s ≠ 0 := by
    unfold edgeDensity
    have h1 : (s.edges.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr he_ne).ne'
    have h2 : (Nat.choose N 2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hN2).ne'
    exact div_ne_zero h1 h2
  have hpN2_ne : edgeDensity N s * (N : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero hp_ne (pow_ne_zero 2 hNR)
  have hdisc := discCard_eq_four s hN
  unfold lambdaRate
  rw [hdisc] at hd ⊢
  field_simp [hd, hp_ne, hNR, hpN2_ne]
  ring

/-- **Exact Duhamel expansion of `W_v`.** On a supported stopped path, for `n ≤ L` with
all steps before `n` active, the recursion `expect_Wcoord_step` iterates to
`W_v(n) = r^n W_v(0) + Σ r^{n-1-k}((λ_0 - λ_k)W_v(k) + R_v(k)) + Σ r^{n-1-k} ξ_v(k+1)`. -/
theorem Wcoord_duhamel {N L : ℕ} {q γ γt ε η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (_hq : 0 < q) (hN : 2 ≤ N)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ η * (1 - η)) (hNbig : 1 / (η * (1 - η)) ≤ (N : ℝ))
    (s0 : State N) (ω : Fin (L + 1) → State N)
    (_hsupp : ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF
      (stoppedStep q hq0 hq1 (bootstrapStop q ε η γ γt N)) L s0).support)
    (v : Fin N) (n : ℕ) (hn : n ≤ L)
    (hact : ∀ k : ℕ, (_ : k < n) → ¬ bootstrapStop q ε η γ γt N (ω ⟨k, by omega⟩)) :
    Wcoord (ω ⟨n, by omega⟩) v =
      (1 - lambdaRate0 q s0) ^ n * Wcoord (ω 0) v
      + (∑ k : Fin n,
          (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
            ((lambdaRate0 q s0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                Wcoord (ω ⟨k.1, by omega⟩) v
              + Rcoord q (ω ⟨k.1, by omega⟩) v))
      + (∑ k : Fin n,
          (1 - lambdaRate0 q s0) ^ (n - 1 - k.1) *
            (Wcoord (ω ⟨k.1 + 1, by omega⟩) v - Wcoord (ω ⟨k.1, by omega⟩) v
              - OffendedVoterModel.Foundations.Probability.expect
                  (stepPMF q hq0 hq1 (ω ⟨k.1, by omega⟩))
                  (fun t => Wcoord t v - Wcoord (ω ⟨k.1, by omega⟩) v))) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hm : m ≤ L := by omega
    have hact_m : ∀ k : ℕ, (_ : k < m) → ¬ bootstrapStop q ε η γ γt N (ω ⟨k, by omega⟩) :=
      fun k hk => hact k (by omega)
    have hact_last : ¬ bootstrapStop q ε η γ γt N (ω ⟨m, by omega⟩) :=
      hact m (by omega)
    have hγt0 : 0 ≤ γt := by
      have hns : ¬ Sparse N ε (ω ⟨m, by omega⟩) := fun h => hact_last (Or.inr (Or.inl h))
      have hgood : GoodGraph N γ γt (ω ⟨m, by omega⟩) :=
        not_not.mp fun h => hact_last (Or.inr (Or.inr (Or.inr h)))
      have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hN)
      have hp_pos : 0 < edgeDensity N (ω ⟨m, by omega⟩) := by
        have hge : ε * (Nat.choose N 2 : ℝ) ≤ ((ω ⟨m, by omega⟩).edges.card : ℝ) := not_lt.mp hns
        have hεp : ε ≤ edgeDensity N (ω ⟨m, by omega⟩) := by
          unfold edgeDensity
          exact (le_div_iff₀ hCpos).mpr hge
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdeg := le_trans (abs_nonneg _) (hgood.degree_bound ⟨0, by omega⟩)
      have hprod : 0 < edgeDensity N (ω ⟨m, by omega⟩) * (N : ℝ) := mul_pos hp_pos hNpos
      nlinarith
    have hstep := expect_Wcoord_step hq0 hq1 hN hε0 hη0 hη1 hγ0 hγt0 hγ hNbig hact_last v
    have hrec :
        Wcoord (ω ⟨m + 1, by omega⟩) v =
          (1 - lambdaRate0 q s0) * Wcoord (ω ⟨m, by omega⟩) v
          + ((lambdaRate0 q s0 - lambdaRate q (ω ⟨m, by omega⟩)) *
                Wcoord (ω ⟨m, by omega⟩) v
              + Rcoord q (ω ⟨m, by omega⟩) v)
          + (Wcoord (ω ⟨m + 1, by omega⟩) v - Wcoord (ω ⟨m, by omega⟩) v
              - OffendedVoterModel.Foundations.Probability.expect
                  (stepPMF q hq0 hq1 (ω ⟨m, by omega⟩))
                  (fun t => Wcoord t v - Wcoord (ω ⟨m, by omega⟩) v)) := by
      rw [hstep]
      ring
    rw [hrec]
    nth_rw 1 [ih hm hact_m]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hexp : ∀ k : Fin m, m - k.1 = (m - 1 - k.1) + 1 := fun k => by omega
    have hsum1 :
        (1 - lambdaRate0 q s0) *
          (∑ k : Fin m,
            (1 - lambdaRate0 q s0) ^ (m - 1 - k.1) *
              ((lambdaRate0 q s0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                  Wcoord (ω ⟨k.1, by omega⟩) v
                + Rcoord q (ω ⟨k.1, by omega⟩) v)) =
          ∑ k : Fin m,
            (1 - lambdaRate0 q s0) ^ (m - k.1) *
              ((lambdaRate0 q s0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                  Wcoord (ω ⟨k.1, by omega⟩) v
                + Rcoord q (ω ⟨k.1, by omega⟩) v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hexp k, pow_succ]
      ring
    have hsum2 :
        (1 - lambdaRate0 q s0) *
          (∑ k : Fin m,
            (1 - lambdaRate0 q s0) ^ (m - 1 - k.1) *
              (Wcoord (ω ⟨k.1 + 1, by omega⟩) v - Wcoord (ω ⟨k.1, by omega⟩) v
                - OffendedVoterModel.Foundations.Probability.expect
                    (stepPMF q hq0 hq1 (ω ⟨k.1, by omega⟩))
                    (fun t => Wcoord t v - Wcoord (ω ⟨k.1, by omega⟩) v))) =
          ∑ k : Fin m,
            (1 - lambdaRate0 q s0) ^ (m - k.1) *
              (Wcoord (ω ⟨k.1 + 1, by omega⟩) v - Wcoord (ω ⟨k.1, by omega⟩) v
                - OffendedVoterModel.Foundations.Probability.expect
                    (stepPMF q hq0 hq1 (ω ⟨k.1, by omega⟩))
                    (fun t => Wcoord t v - Wcoord (ω ⟨k.1, by omega⟩) v)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hexp k, pow_succ]
      ring
    calc (1 - lambdaRate0 q s0) *
          ((1 - lambdaRate0 q s0) ^ m * Wcoord (ω 0) v + _ + _) + _ + _
        = (1 - lambdaRate0 q s0) ^ (m + 1) * Wcoord (ω 0) v
          + (1 - lambdaRate0 q s0) *
              (∑ k : Fin m,
                (1 - lambdaRate0 q s0) ^ (m - 1 - k.1) *
                  ((lambdaRate0 q s0 - lambdaRate q (ω ⟨k.1, by omega⟩)) *
                      Wcoord (ω ⟨k.1, by omega⟩) v
                    + Rcoord q (ω ⟨k.1, by omega⟩) v))
          + (1 - lambdaRate0 q s0) *
              (∑ k : Fin m,
                (1 - lambdaRate0 q s0) ^ (m - 1 - k.1) *
                  (Wcoord (ω ⟨k.1 + 1, by omega⟩) v - Wcoord (ω ⟨k.1, by omega⟩) v
                    - OffendedVoterModel.Foundations.Probability.expect
                        (stepPMF q hq0 hq1 (ω ⟨k.1, by omega⟩))
                        (fun t => Wcoord t v - Wcoord (ω ⟨k.1, by omega⟩) v)))
          + ((lambdaRate0 q s0 - lambdaRate q (ω ⟨m, by omega⟩)) *
                Wcoord (ω ⟨m, by omega⟩) v
              + Rcoord q (ω ⟨m, by omega⟩) v)
          + (Wcoord (ω ⟨m + 1, by omega⟩) v - Wcoord (ω ⟨m, by omega⟩) v
              - OffendedVoterModel.Foundations.Probability.expect
                  (stepPMF q hq0 hq1 (ω ⟨m, by omega⟩))
                  (fun t => Wcoord t v - Wcoord (ω ⟨m, by omega⟩) v)) := by
            rw [pow_succ]
            ring
      _ = _ := by
            rw [hsum1, hsum2]
            ring

end OffendedVoterModel.Proof
