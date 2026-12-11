module

public import OffendedVoterModel.Proof.EpochBootstrap
public import OffendedVoterModel.Proof.EpochCut
public import OffendedVoterModel.Foundations.Probability.StoppedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Multi-epoch bootstrap induction

This file proves the stopped-kernel union bound: starting from a good non-stopped state,
after `k` epochs of length `L N` the mass on the bad region `¬GoodGraph` is at most
`k * err N`. The key point is that `¬GoodGraph` is itself in the stopping region, so the
stopped kernel freezes there; the per-epoch error therefore controls the total mass that
ever leaves the good region, not just the endpoint mass.
-/

/-- **Multi-epoch bad-mass bound, nested schedule.** From a state in `G_0` and outside
the stopping region, the stopped kernel after `K` epochs has mass at most `K * err N`
on `¬G_K`. -/
theorem massOf_bad_le_epochs {N : ℕ} {q ε η γmax γtmax : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {γs γts : ℕ → ℕ → ℝ} {L : ℕ → ℕ} {err : ℕ → ℝ}
    (hEpoch : OneEpochBootstrapProp q hq0 hq1 ε η γmax γtmax γs γts L err)
    (hsched : GoodGraphSchedule γs γts)
    {s₀ : State N} (hgood : GoodGraph N (γs N 0) (γts N 0) s₀)
    (hnotstop : ¬ bootstrapStop q ε η γmax γtmax N s₀) (K : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
        (Finset.univ.filter (fun t : State N => ¬ GoodGraph N (γs N K) (γts N K) t)) ≤
      (K : ℝ) * err N := by
  classical
  have herr : 0 ≤ err N := by
    have h := hEpoch 0 N s₀ hgood hnotstop
    exact le_trans (OffendedVoterModel.Foundations.Probability.massOf_nonneg _ _) h
  have hstep : ∀ (k : ℕ) (t : State N),
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel
          (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) t)
        (Finset.univ.filter (fun u : State N => ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) u)) ≤
      (if ¬ GoodGraph N (γs N k) (γts N k) t then 1 else err N) := by
    intro k t
    by_cases htB : ¬ GoodGraph N (γs N k) (γts N k) t
    · rw [ite_eq_left htB]
      exact OffendedVoterModel.Foundations.Probability.massOf_le_one _ _
    · rw [ite_eq_right htB]
      have hGk : GoodGraph N (γs N k) (γts N k) t := by
        by_contra h
        exact htB h
      by_cases htstop : bootstrapStop q ε η γmax γtmax N t
      · have hGnext : GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t :=
          GoodGraph.mono (hsched N k).1 (hsched N k).2 hGk
        have hfixn : OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) t = PMF.pure t :=
          OffendedVoterModel.Foundations.Probability.iterateKernel_fixed_of_fixed
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N))
            (stoppedStep_of_stop q hq0 hq1 htstop) (L N)
        rw [hfixn, OffendedVoterModel.Foundations.Probability.massOf_pure]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ite_eq_right (by simp [hGnext])]
        exact herr
      · exact hEpoch k N t hGk htstop
  induction K with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      rw [OffendedVoterModel.Foundations.Probability.iterateKernel, OffendedVoterModel.Foundations.Probability.massOf_pure]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ite_eq_right (by simp [hgood])]
  | succ K ih =>
      rw [show (K + 1) * L N = K * L N + L N by ring]
      rw [← OffendedVoterModel.Foundations.Probability.iterateKernel_bind_iterateKernel]
      rw [OffendedVoterModel.Foundations.Probability.massOf_bind]
      have h1 : ∑ t, (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ t).toReal *
          OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) t)
            (Finset.univ.filter (fun u : State N => ¬ GoodGraph N (γs N (K + 1)) (γts N (K + 1)) u)) ≤
          ∑ t, (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ t).toReal *
            (if ¬ GoodGraph N (γs N K) (γts N K) t then 1 else err N) := by
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_left (hstep K t) ENNReal.toReal_nonneg
      have h2 : ∑ t, (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ t).toReal *
          (if ¬ GoodGraph N (γs N K) (γts N K) t then 1 else err N) ≤
          OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
            (Finset.univ.filter (fun t : State N => ¬ GoodGraph N (γs N K) (γts N K) t)) + err N := by
        have hterm : ∀ x, (OffendedVoterModel.Foundations.Probability.iterateKernel
              (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal *
            (if ¬ GoodGraph N (γs N K) (γts N K) x then 1 else err N) =
            (if ¬ GoodGraph N (γs N K) (γts N K) x then
              (OffendedVoterModel.Foundations.Probability.iterateKernel
                (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal
              else 0) +
            (if ¬ GoodGraph N (γs N K) (γts N K) x then 0 else
              (OffendedVoterModel.Foundations.Probability.iterateKernel
                (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal * err N) := by
          intro x
          by_cases hx : ¬ GoodGraph N (γs N K) (γts N K) x <;> simp [hx]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        have hleft : ∑ x, (if ¬ GoodGraph N (γs N K) (γts N K) x then
              (OffendedVoterModel.Foundations.Probability.iterateKernel
                (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal
              else 0) =
            OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel
              (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
              (Finset.univ.filter (fun t : State N => ¬ GoodGraph N (γs N K) (γts N K) t)) := by
          rw [← Finset.sum_filter]
          rw [OffendedVoterModel.Foundations.Probability.massOf]
        have hright : ∑ x, (if ¬ GoodGraph N (γs N K) (γts N K) x then 0 else
              (OffendedVoterModel.Foundations.Probability.iterateKernel
                (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal * err N) ≤ err N := by
          have hle : ∑ x, (if ¬ GoodGraph N (γs N K) (γts N K) x then 0 else
                (OffendedVoterModel.Foundations.Probability.iterateKernel
                  (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal * err N) ≤
              ∑ x, (OffendedVoterModel.Foundations.Probability.iterateKernel
                (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal * err N := by
            apply Finset.sum_le_sum
            intro x _
            by_cases hx : ¬ GoodGraph N (γs N K) (γts N K) x
            · simp [hx]
              exact mul_nonneg ENNReal.toReal_nonneg herr
            · simp [hx]
          have hsum : ∑ x, (OffendedVoterModel.Foundations.Probability.iterateKernel
                (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal * err N = err N := by
            rw [← Finset.sum_mul]
            have h := OffendedVoterModel.Foundations.Probability.massOf_univ
              (OffendedVoterModel.Foundations.Probability.iterateKernel
                (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
            have h' : (∑ x, (OffendedVoterModel.Foundations.Probability.iterateKernel
                (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ x).toReal) = 1 := by
              simpa [OffendedVoterModel.Foundations.Probability.massOf] using h
            rw [h', one_mul]
          linarith
        rw [hleft]
        linarith
      calc ∑ t, (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ t).toReal *
            OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel
              (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) t)
              (Finset.univ.filter (fun u : State N => ¬ GoodGraph N (γs N (K + 1)) (γts N (K + 1)) u))
          ≤ ∑ t, (OffendedVoterModel.Foundations.Probability.iterateKernel
              (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀ t).toReal *
              (if ¬ GoodGraph N (γs N K) (γts N K) t then 1 else err N) := h1
        _ ≤ OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel
              (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
              (Finset.univ.filter (fun t : State N => ¬ GoodGraph N (γs N K) (γts N K) t)) + err N := h2
        _ ≤ (K : ℝ) * err N + err N := by linarith [ih]
        _ = ((K + 1 : ℕ) : ℝ) * err N := by push_cast; ring

/-- Every state in the support of a voter step has an edge set contained in the
previous edge set. -/
theorem stepPMF_support_edges_subset {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s t : State N} (ht : t ∈ (stepPMF q hq0 hq1 s).support) : t.edges ⊆ s.edges := by
  classical
  by_cases hne : s.discordantEdges.Nonempty
  · rw [stepPMF, dite_eq_left hne] at ht
    rw [PMF.mem_support_bind_iff] at ht
    obtain ⟨e, _he, ht⟩ := ht
    rw [PMF.mem_support_bind_iff] at ht
    obtain ⟨i, _hi, ht⟩ := ht
    rw [PMF.mem_support_pure_iff] at ht
    rw [ht]
    fin_cases i <;> simp [State.adoptOne, State.adoptZero, State.deleteEdge, Finset.erase_subset]
  · rw [stepPMF, dite_eq_right hne] at ht
    rw [PMF.mem_support_pure_iff] at ht
    rw [ht]

/-- Sparsity is forward-invariant: voting preserves edges and deletion removes them. -/
theorem Sparse_of_stepPMF_support {N : ℕ} {q ε : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {s t : State N} (hs : Sparse N ε s)
    (ht : t ∈ (stepPMF q hq0 hq1 s).support) : Sparse N ε t := by
  have hsub := stepPMF_support_edges_subset q hq0 hq1 ht
  have hcard : t.edges.card ≤ s.edges.card := Finset.card_le_card hsub
  unfold Sparse at hs ⊢
  have hcast : (t.edges.card : ℝ) ≤ (s.edges.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- From a sparse state the chain can never reach a dense state, so the dense-disconnected
mass is zero at every horizon. -/
theorem massOf_chain_dense_zero_of_sparse {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε : ℝ} {s : State N} (hs : Sparse N ε s) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n s)
      (absDenseDisconnected N ε) = 0 := by
  classical
  induction n generalizing s with
  | zero =>
      rw [OffendedVoterModel.Foundations.Probability.iterateKernel, OffendedVoterModel.Foundations.Probability.massOf_pure, ite_eq_right]
      intro hmem
      have hdense : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) :=
        (Finset.mem_filter.mp hmem).2
      unfold Sparse at hs
      linarith
  | succ n ih =>
      rw [OffendedVoterModel.Foundations.Probability.iterateKernel_succ_eq_bind, OffendedVoterModel.Foundations.Probability.massOf_bind]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ (stepPMF q hq0 hq1 s).support
      · rw [ih (Sparse_of_stepPMF_support hs ht), mul_zero]
      · have hzero : (stepPMF q hq0 hq1 s) t = 0 := by
          by_contra h
          exact ht ((PMF.mem_support_iff _ _).mpr h)
        simp [hzero]

/-- An absorbed state that is not in the dense-disconnected set stays there, so the
dense-disconnected mass is zero. -/
theorem massOf_chain_dense_zero_of_absorbed_notMem {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ε : ℝ} {s : State N} (habs : s.IsAbsorbed) (hnotD : s ∉ absDenseDisconnected N ε) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n s)
      (absDenseDisconnected N ε) = 0 := by
  rw [show OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n s = PMF.pure s from
    OffendedVoterModel.Foundations.Probability.iterateKernel_fixed_of_fixed (stepPMF q hq0 hq1)
      (stepPMF_fixed_of_absorbed q hq0 hq1 s habs) n]
  rw [OffendedVoterModel.Foundations.Probability.massOf_pure, ite_eq_right hnotD]

/-- **Zero region of the stopping set.** A stopped state that is still good and is neither
bad nor near-boundary is either absorbed outside the dense-disconnected set, or sparse.
In both cases the dense-disconnected mass is zero at every horizon. -/
theorem massOf_chain_dense_zero_of_stop_notBad_notNear {N : ℕ} {q ε η γ γt : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {hγ : γ + γt ≤ 1 / 4} {hN : 8 ≤ N}
    {hε0 : 0 < ε} {s : State N}
    (hstop : bootstrapStop q ε η γ γt N s)
    (hnotBad : ¬ BadGraph N γ γt s)
    (hnotNear : ¬ NearBoundaryGood N ε η γ γt s) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n s)
      (absDenseDisconnected N ε) = 0 := by
  classical
  have hgood : GoodGraph N γ γt s := by
    by_contra h
    exact hnotBad h
  rcases hstop with habs | hsparse | hnear | hnotgood
  · -- absorbed: if it were dense-disconnected, the cut bound would make it connected
    apply massOf_chain_dense_zero_of_absorbed_notMem q hq0 hq1 habs
    intro hmem
    have hmem' := Finset.mem_filter.mp hmem
    have hmemAbs := Finset.mem_filter.mp hmem'.1
    have hchoose : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ N)
    have hdense : ε ≤ edgeDensity N s := by
      unfold edgeDensity
      rw [le_div_iff₀ hchoose]
      exact hmem'.2
    exact hmemAbs.2.2 (connected_of_goodGraph_dense hgood hε0 hdense hγ hN)
  · exact massOf_chain_dense_zero_of_sparse q hq0 hq1 hsparse n
  · by_cases hsp : Sparse N ε s
    · exact massOf_chain_dense_zero_of_sparse q hq0 hq1 hsp n
    · exfalso
      apply hnotNear
      refine ⟨hnear, hgood, ?_⟩
      unfold Sparse at hsp
      unfold edgeDensity
      have hchoose : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : 2 ≤ N)
      rw [le_div_iff₀ hchoose]
      linarith
  · exact False.elim (hnotgood hgood)

/-- The finite-horizon dense-disconnected mass from an arbitrary state is at most its
terminal mass. -/
theorem massOf_chain_le_probDenseDisconnectedFrom {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε : ℝ) (s : State N) (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 s n) (absDenseDisconnected N ε) ≤
      probDenseDisconnectedFrom N q hq0 hq1 ε s := by
  classical
  unfold probDenseDisconnectedFrom
  apply Finset.sum_le_sum
  intro t _
  let f : ℕ → ℝ := fun m => ((chainPMF q hq0 hq1 s m) t).toReal
  have hbdd : BddAbove (f '' Set.univ) := by
    refine ⟨1, ?_⟩
    rintro y ⟨m, -, rfl⟩
    have hle : OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 s m) {t} ≤
        OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 s m) Finset.univ :=
      OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ (by simp)
    unfold f
    unfold OffendedVoterModel.Foundations.Probability.massOf at hle
    simp at hle
    have huniv := OffendedVoterModel.Foundations.Probability.massOf_univ (chainPMF q hq0 hq1 s m)
    unfold OffendedVoterModel.Foundations.Probability.massOf at huniv
    linarith
  have hmem : f n ∈ f '' Set.univ := ⟨n, Set.mem_univ n, rfl⟩
  change ((chainPMF q hq0 hq1 s n) t).toReal ≤ sSup (f '' Set.univ)
  exact le_csSup hbdd hmem

/-- **Finite-horizon no-dense-disconnection bound, nested schedule.** Assuming the
nested one-epoch bootstrap, the near-boundary exit, and the deterministic zero-region
facts, the dense-disconnected mass after `K` epochs is at most
`K * err N + C sqrt(eta) + err N`. -/
theorem chain_dense_le_epoch_bound {N : ℕ} {q ε η γmax γtmax C : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {hγ : γmax + γtmax ≤ 1 / 4} {hN : 8 ≤ N} {hε0 : 0 < ε}
    {γs γts : ℕ → ℕ → ℝ} {L : ℕ → ℕ} {err : ℕ → ℝ} {K : ℕ}
    (hEpoch : OneEpochBootstrapProp q hq0 hq1 ε η γmax γtmax γs γts L err)
    (hsched : GoodGraphSchedule γs γts)
    (henv : GoodGraphEnvelope γmax γtmax γs γts N K)
    (hBoundary : NearBoundaryExitProp q hq0 hq1 ε η γmax γtmax C err)
    (hC : 0 ≤ C) (herr : 0 ≤ err N)
    {s₀ : State N} (hgood : GoodGraph N (γs N 0) (γts N 0) s₀)
    (hnotstop : ¬ bootstrapStop q ε η γmax γtmax N s₀) :
    OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0 hq1 s₀ (K * L N))
      (absDenseDisconnected N ε) ≤
      (K : ℝ) * err N + (C * Real.sqrt η + err N) := by
  classical
  have hCb : 0 ≤ C * Real.sqrt η + err N := by
    have := Real.sqrt_nonneg η
    nlinarith
  have hNear : ∀ a, NearBoundaryGood N ε η γmax γtmax a → ∀ n,
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n a)
        (absDenseDisconnected N ε) ≤ C * Real.sqrt η + err N := by
    intro a ha n
    exact le_trans (massOf_chain_le_probDenseDisconnectedFrom q hq0 hq1 ε a n)
      (hBoundary N a ha.2.1 ha.2.2 ha.1)
  have hZero : ∀ a, bootstrapStop q ε η γmax γtmax N a → ¬ BadGraph N γmax γtmax a →
      ¬ NearBoundaryGood N ε η γmax γtmax a → ∀ n,
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n a)
        (absDenseDisconnected N ε) = 0 := by
    intro a hstop hbad hnear n
    exact massOf_chain_dense_zero_of_stop_notBad_notNear
      (hγ := hγ) (hN := hN) (hε0 := hε0) hstop hbad hnear n
  have hBad_stop : ∀ a, ¬ GoodGraph N γmax γtmax a → bootstrapStop q ε η γmax γtmax N a :=
    fun a h => bootstrapStop_of_not_good h
  have hNear_stop : ∀ a, NearBoundaryGood N ε η γmax γtmax a →
      bootstrapStop q ε η γmax γtmax N a :=
    fun a h => bootstrapStop_of_nearBoundary h.1
  have hdisj : ∀ a, ¬ (¬ GoodGraph N γmax γtmax a ∧ NearBoundaryGood N ε η γmax γtmax a) := by
    intro a h
    exact h.1 h.2.2.1
  have hD : ∀ a ∈ absDenseDisconnected N ε, bootstrapStop q ε η γmax γtmax N a := by
    intro a ha
    have hmem := Finset.mem_filter.mp ha
    have habs := (Finset.mem_filter.mp hmem.1).2.1
    exact bootstrapStop_of_absorbed habs
  have hFirst := OffendedVoterModel.Foundations.Probability.massOf_iterate_le_stopped
    (stepPMF q hq0 hq1)
    (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N))
    (bootstrapStop q ε η γmax γtmax N) (fun t => ¬ GoodGraph N γmax γtmax t)
    (NearBoundaryGood N ε η γmax γtmax)
    (fun a h => stoppedStep_of_stop q hq0 hq1 h)
    (fun a h => stoppedStep_of_not_stop q hq0 hq1 h)
    hBad_stop hNear_stop hdisj
    (absDenseDisconnected N ε) hD
    (C * Real.sqrt η + err N) hCb hNear hZero hnotstop (K * L N)
  have hBadK := massOf_bad_le_epochs hEpoch hsched hgood hnotstop K
  have hGKmax : ∀ t, GoodGraph N (γs N K) (γts N K) t → GoodGraph N γmax γtmax t :=
    fun t ht => GoodGraph.mono (henv.1 K le_rfl) (henv.2 K le_rfl) ht
  have hBad : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
      (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t)) ≤
      (K : ℝ) * err N := by
    have hsub : Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t) ⊆
        Finset.univ.filter (fun t : State N => ¬ GoodGraph N (γs N K) (γts N K) t) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact fun hGK => ht (hGKmax t hGK)
    exact le_trans (OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub) hBadK
  have hNearMass : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
      (Finset.univ.filter (fun t : State N => NearBoundaryGood N ε η γmax γtmax t)) ≤ 1 := by
    have hle := OffendedVoterModel.Foundations.Probability.massOf_le_massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
      (Finset.subset_univ (Finset.univ.filter (fun t : State N => NearBoundaryGood N ε η γmax γtmax t)))
    rw [OffendedVoterModel.Foundations.Probability.massOf_univ] at hle
    exact hle
  have hchain : chainPMF q hq0 hq1 s₀ (K * L N) =
      OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) (K * L N) s₀ := rfl
  rw [hchain]
  calc OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) (K * L N) s₀)
        (absDenseDisconnected N ε)
      ≤ OffendedVoterModel.Foundations.Probability.massOf
          (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
          (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t)) +
        (C * Real.sqrt η + err N) *
          OffendedVoterModel.Foundations.Probability.massOf
            (OffendedVoterModel.Foundations.Probability.iterateKernel
              (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
            (Finset.univ.filter (fun t : State N => NearBoundaryGood N ε η γmax γtmax t)) := hFirst
    _ ≤ (K : ℝ) * err N + (C * Real.sqrt η + err N) * 1 := by
        nlinarith [hBad, hNearMass, hCb]
    _ = (K : ℝ) * err N + (C * Real.sqrt η + err N) := by ring

/-- Unabsorbed coupled mass truncated at deletion count `m` is at most the binomial
lower tail. -/
theorem coupledChain_notAbsorbed_delLt_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n m : ℕ) (hm : m ≤ Nat.choose N 2) :
    OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0 hq1 n)
      (Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed ∧ c.2.2.1 < m)) ≤
    ∑ k ∈ Finset.range m, OffendedVoterModel.Foundations.Probability.binomProb n (1 - q) k := by
  classical
  set μ := coupledChain (N := N) q hq0 hq1 n with hμ
  set NAd : Finset (Coupled N) :=
    (Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed)).filter
      (fun c => c.2.2.1 < m) with hNAd
  have hset : Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed ∧ c.2.2.1 < m) = NAd := by
    ext c
    simp [NAd]
  rw [hset]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := NAd) (t := Finset.range m)
    (g := fun c : Coupled N => c.2.2.1)
    (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2) (fun c => (μ c).toReal)
  unfold OffendedVoterModel.Foundations.Probability.massOf
  rw [← hfib]
  apply Finset.sum_le_sum
  intro j hj
  have hjC := Finset.mem_range.mp hj
  have hset' : NAd.filter (fun c => c.2.2.1 = j) = notAbsAt N j := by
    ext c
    simp only [hNAd, Finset.mem_filter, Finset.mem_univ, true_and, mem_notAbsAt]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by omega⟩, h2⟩
  rw [hset']
  exact notAbsAt_mass_le_binom q hq0 hq1 n j (by omega)

/-- **Binomial lower-tail bound on the stopped-kernel tail.** The mass of the stopped
kernel outside the stopping region is at most the binomial lower tail of the deletion
count below `(1 - eps) C(N,2)`. -/
theorem massOf_stopped_compl_le_binom_lower_tail {N : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (ε η γmax γtmax : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hN : 2 ≤ N) (T : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0.le hq1.le (bootstrapStop q ε η γmax γtmax N)) T
        (State.balancedInit N))
      (Finset.univ.filter (fun t : State N => ¬ bootstrapStop q ε η γmax γtmax N t)) ≤
    ∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
      OffendedVoterModel.Foundations.Probability.binomProb T (1 - q) k := by
  classical
  let stop : State N → Prop := bootstrapStop q ε η γmax γtmax N
  let stopSet : Finset (State N) := Finset.univ.filter stop
  let Kker : State N → PMF (State N) := stoppedStep q hq0.le hq1.le stop
  let P : State N → PMF (State N) := stepPMF q hq0.le hq1.le
  let m : ℕ := Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1
  have hcompl : stopSetᶜ = Finset.univ.filter (fun t : State N => ¬ stop t) := by
    ext t
    simp [stopSet]
  have hdom : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel Kker T (State.balancedInit N)) stopSetᶜ ≤
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel P T (State.balancedInit N)) stopSetᶜ := by
    unfold OffendedVoterModel.Foundations.Probability.massOf
    apply Finset.sum_le_sum
    intro u hu
    have hu' : u ∉ stopSet := by simpa using hu
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (OffendedVoterModel.Foundations.Probability.iterateKernel_stopped_le_of_not_mem P Kker stopSet
        (fun s hs => stoppedStep_of_stop q hq0.le hq1.le (by simpa [stopSet] using hs))
        (fun s hs => stoppedStep_of_not_stop q hq0.le hq1.le (by simpa [stopSet] using hs))
        (State.balancedInit N) T hu')
  have hpre : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel P T (State.balancedInit N)) stopSetᶜ ≤
      OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le T)
        (Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed ∧ c.2.2.1 < m)) := by
    have hP : OffendedVoterModel.Foundations.Probability.iterateKernel P T (State.balancedInit N) =
        chainPMF q hq0.le hq1.le (State.balancedInit N) T := rfl
    rw [hP]
    rw [← massOf_coupledChain_preimage (N := N) q hq0.le hq1.le T stopSetᶜ]
    apply massOf_le_of_support
    intro c hc hcS
    simp only [coupledPreimage, Finset.mem_filter, Finset.mem_univ, true_and] at hcS
    have hstop : c.1 ∉ stopSet := by simpa using hcS
    have hstop' : ¬ stop c.1 := by simpa [stopSet] using hstop
    have hnotabs : ¬ c.1.IsAbsorbed := fun h => hstop' (bootstrapStop_of_absorbed h)
    have hnotsparse : ¬ Sparse N ε c.1 := fun h => hstop' (bootstrapStop_of_sparse h)
    unfold Sparse at hnotsparse
    have hsum := coupled_support_edges_add_deletions q hq0.le hq1.le T c hc
    have hchoose_pos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hN
    have hdel_le : (c.2.2.1 : ℝ) ≤ (1 - ε) * (Nat.choose N 2 : ℝ) := by
      have hge : ε * (Nat.choose N 2 : ℝ) ≤ (c.1.edges.card : ℝ) := le_of_not_gt hnotsparse
      have hsum' : (c.1.edges.card : ℝ) + (c.2.2.1 : ℝ) = (Nat.choose N 2 : ℝ) := by
        exact_mod_cast hsum
      nlinarith
    have hdel_lt : c.2.2.1 < m := by
      unfold m
      rw [Nat.lt_succ_iff]
      exact Nat.le_floor hdel_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotabs, hdel_lt⟩
  have hm : m ≤ Nat.choose N 2 := by
    unfold m
    have hMpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
    have hlt : (1 - ε) * (Nat.choose N 2 : ℝ) < (Nat.choose N 2 : ℝ) := by nlinarith
    have hfloor : Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) < Nat.choose N 2 := by
      rw [Nat.floor_lt (by nlinarith [hε, hε1, hMpos])]
      exact_mod_cast hlt
    omega
  have hcount := coupledChain_notAbsorbed_delLt_le q hq0.le hq1.le T m hm
  rw [← hcompl]
  linarith

/-- **Uniform-in-time dense-disconnection bound.** For every horizon `n`, the
dense-disconnected mass of the original chain is at most
`K * err N + binomial lower tail + C sqrt(eta) + err N`. -/
theorem chain_dense_le_uniform_epoch_bound {N : ℕ} {q ε η γmax γtmax C : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {hγ : γmax + γtmax ≤ 1 / 4} {hN : 8 ≤ N} {hε0 : 0 < ε} {hε1 : ε < 1}
    {γs γts : ℕ → ℕ → ℝ} {L : ℕ → ℕ} {err : ℕ → ℝ} {K : ℕ}
    (hEpoch : OneEpochBootstrapProp q hq0 hq1 ε η γmax γtmax γs γts L err)
    (hsched : GoodGraphSchedule γs γts)
    (henv : GoodGraphEnvelope γmax γtmax γs γts N K)
    (hBoundary : NearBoundaryExitProp q hq0 hq1 ε η γmax γtmax C err)
    (hC : 0 ≤ C) (herr : 0 ≤ err N)
    {s₀ : State N} (hgood : GoodGraph N (γs N 0) (γts N 0) s₀)
    (hnotstop : ¬ bootstrapStop q ε η γmax γtmax N s₀)
    (hTail : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (K * L N) s₀)
      (Finset.univ.filter (fun t : State N => ¬ bootstrapStop q ε η γmax γtmax N t)) ≤
      ∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
        OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k)
    (n : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n s₀)
      (absDenseDisconnected N ε) ≤
      (K : ℝ) * err N +
      (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
        OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k) +
      (C * Real.sqrt η + err N) := by
  classical
  let T : ℕ := K * L N
  let Cb : ℝ := C * Real.sqrt η + err N
  have hCb : 0 ≤ Cb := by
    have := Real.sqrt_nonneg η
    unfold Cb
    nlinarith
  have hNear : ∀ a, NearBoundaryGood N ε η γmax γtmax a → ∀ n,
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n a)
        (absDenseDisconnected N ε) ≤ Cb := by
    intro a ha n
    exact le_trans (massOf_chain_le_probDenseDisconnectedFrom q hq0 hq1 ε a n)
      (hBoundary N a ha.2.1 ha.2.2 ha.1)
  have hZero : ∀ a, bootstrapStop q ε η γmax γtmax N a → ¬ BadGraph N γmax γtmax a →
      ¬ NearBoundaryGood N ε η γmax γtmax a → ∀ n,
      OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n a)
        (absDenseDisconnected N ε) = 0 := by
    intro a hstop hbad hnear n
    exact massOf_chain_dense_zero_of_stop_notBad_notNear
      (hγ := hγ) (hN := hN) (hε0 := hε0) hstop hbad hnear n
  have hBad_stop : ∀ a, ¬ GoodGraph N γmax γtmax a → bootstrapStop q ε η γmax γtmax N a :=
    fun a h => bootstrapStop_of_not_good h
  have hNear_stop : ∀ a, NearBoundaryGood N ε η γmax γtmax a →
      bootstrapStop q ε η γmax γtmax N a :=
    fun a h => bootstrapStop_of_nearBoundary h.1
  have hdisj : ∀ a, ¬ (¬ GoodGraph N γmax γtmax a ∧ NearBoundaryGood N ε η γmax γtmax a) := by
    intro a h
    exact h.1 h.2.2.1
  have hD : ∀ a ∈ absDenseDisconnected N ε, bootstrapStop q ε η γmax γtmax N a := by
    intro a ha
    have hmem := Finset.mem_filter.mp ha
    have habs := (Finset.mem_filter.mp hmem.1).2.1
    exact bootstrapStop_of_absorbed habs
  have hFirst := OffendedVoterModel.Foundations.Probability.massOf_iterate_le_stopped
    (stepPMF q hq0 hq1)
    (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N))
    (bootstrapStop q ε η γmax γtmax N) (fun t => ¬ GoodGraph N γmax γtmax t)
    (NearBoundaryGood N ε η γmax γtmax)
    (fun a h => stoppedStep_of_stop q hq0 hq1 h)
    (fun a h => stoppedStep_of_not_stop q hq0 hq1 h)
    hBad_stop hNear_stop hdisj
    (absDenseDisconnected N ε) hD Cb hCb hNear hZero hnotstop n
  have hBadT := massOf_bad_le_epochs hEpoch hsched hgood hnotstop K
  have hGKmax : ∀ t, GoodGraph N (γs N K) (γts N K) t → GoodGraph N γmax γtmax t :=
    fun t ht => GoodGraph.mono (henv.1 K le_rfl) (henv.2 K le_rfl) ht
  have hBadTmax : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) T s₀)
      (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t)) ≤
      (K : ℝ) * err N := by
    have hsub : Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t) ⊆
        Finset.univ.filter (fun t : State N => ¬ GoodGraph N (γs N K) (γts N K) t) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact fun hGK => ht (hGKmax t hGK)
    exact le_trans (OffendedVoterModel.Foundations.Probability.massOf_le_massOf _ hsub) hBadT
  have hBadn : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) n s₀)
      (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t)) ≤
      (K : ℝ) * err N +
      (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
        OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k) := by
    by_cases hn : n ≤ T
    · have hmono := OffendedVoterModel.Foundations.Probability.massOf_stopped_bad_mono
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N))
        (Finset.univ.filter (fun t : State N => bootstrapStop q ε η γmax γtmax N t))
        (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t))
        (by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact bootstrapStop_of_not_good ht)
        (by
          intro t ht
          exact stoppedStep_of_stop q hq0 hq1 (by simpa using ht))
        s₀ hn
      have hnonneg : (0 : ℝ) ≤
          ∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
            OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k :=
        Finset.sum_nonneg fun k _ =>
          binomProb_nonneg' _ _ (by linarith) (by linarith) k
      exact le_trans hmono (le_trans hBadTmax (le_add_of_nonneg_right hnonneg))
    · have hn' : T ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn'
      have htail := OffendedVoterModel.Foundations.Probability.massOf_stopped_add_le
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N))
        (Finset.univ.filter (fun t : State N => bootstrapStop q ε η γmax γtmax N t))
        (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t))
        (by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact bootstrapStop_of_not_good ht)
        (by
          intro t ht
          exact stoppedStep_of_stop q hq0 hq1 (by simpa using ht))
        s₀ T m
      have hcompl : (Finset.univ.filter (fun t : State N => bootstrapStop q ε η γmax γtmax N t))ᶜ =
          Finset.univ.filter (fun t : State N => ¬ bootstrapStop q ε η γmax γtmax N t) := by
        ext t
        simp
      rw [hcompl] at htail
      exact le_trans htail (add_le_add hBadTmax hTail)
  have hBadFinal : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) n s₀)
      (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t)) ≤
      (K : ℝ) * err N +
      (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
        OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k) := hBadn
  have hNearMass : OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) n s₀)
      (Finset.univ.filter (fun t : State N => NearBoundaryGood N ε η γmax γtmax t)) ≤ 1 :=
    OffendedVoterModel.Foundations.Probability.massOf_le_one _ _
  calc OffendedVoterModel.Foundations.Probability.massOf
        (OffendedVoterModel.Foundations.Probability.iterateKernel (stepPMF q hq0 hq1) n s₀)
        (absDenseDisconnected N ε)
      ≤ OffendedVoterModel.Foundations.Probability.massOf
          (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) n s₀)
          (Finset.univ.filter (fun t : State N => ¬ GoodGraph N γmax γtmax t)) +
        Cb * OffendedVoterModel.Foundations.Probability.massOf
          (OffendedVoterModel.Foundations.Probability.iterateKernel
            (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) n s₀)
          (Finset.univ.filter (fun t : State N => NearBoundaryGood N ε η γmax γtmax t)) := hFirst
    _ ≤ ((K : ℝ) * err N +
          (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
            OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k)) + Cb * 1 := by
        nlinarith [hBadFinal, hNearMass, hCb]
    _ = (K : ℝ) * err N +
          (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
            OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k) +
          (C * Real.sqrt η + err N) := by
        unfold Cb
        ring

/-- The dense-disconnected terminal mass is at most the disconnected terminal mass. -/
theorem probDenseDisconnected_le_probDisconnected {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε : ℝ) :
    probDenseDisconnected N q hq0 hq1 ε ≤ probDisconnected N q hq0 hq1 := by
  classical
  unfold probDenseDisconnected probDisconnected
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    simp only [absDenseDisconnected, absDisconnected, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs ⊢
    exact hs.1
  · intro s _ _
    unfold terminalStatePMF
    exact Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg)

/-- **Terminal dense-disconnection bound from the uniform epoch bound.** The terminal
mass is the limit of the finite-horizon dense masses, so the uniform bound passes to
the limit. This removes the separate `hSplit` decomposition. -/
theorem probDenseDisconnected_le_uniform_epoch_bound {N : ℕ} {q ε η γmax γtmax C : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    {hγ : γmax + γtmax ≤ 1 / 4} {hN : 8 ≤ N} {hε0 : 0 < ε} {hε1 : ε < 1}
    {γs γts : ℕ → ℕ → ℝ} {L : ℕ → ℕ} {err : ℕ → ℝ} {K : ℕ}
    (hEpoch : OneEpochBootstrapProp q hq0 hq1 ε η γmax γtmax γs γts L err)
    (hsched : GoodGraphSchedule γs γts)
    (henv : GoodGraphEnvelope γmax γtmax γs γts N K)
    (hBoundary : NearBoundaryExitProp q hq0 hq1 ε η γmax γtmax C err)
    (hq0' : 0 < q) (hq1' : q < 1) (hN2 : 2 ≤ N)
    (hC : 0 ≤ C) (herr : 0 ≤ err N)
    (hgood : GoodGraph N (γs N 0) (γts N 0) (State.balancedInit N))
    (hnotstop : ¬ bootstrapStop q ε η γmax γtmax N (State.balancedInit N)) :
    probDenseDisconnected N q hq0 hq1 ε ≤
      (K : ℝ) * err N +
      (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
        OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k) +
      (C * Real.sqrt η + err N) := by
  classical
  have hTail := massOf_stopped_compl_le_binom_lower_tail (N := N) q hq0' hq1'
    ε η γmax γtmax hε0 hε1 hN2 (K * L N)
  have hbound : ∀ n, OffendedVoterModel.Foundations.Probability.massOf
      (chainPMF q hq0 hq1 (State.balancedInit N) n) (absDenseDisconnected N ε) ≤
      (K : ℝ) * err N +
      (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
        OffendedVoterModel.Foundations.Probability.binomProb (K * L N) (1 - q) k) +
      (C * Real.sqrt η + err N) := by
    intro n
    exact chain_dense_le_uniform_epoch_bound (hγ := hγ) (hN := hN) (hε0 := hε0) (hε1 := hε1)
      hEpoch hsched henv hBoundary hC herr hgood hnotstop hTail n
  have hss : ∀ s ∈ absDenseDisconnected N ε, s.IsAbsorbed := by
    intro s hs
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have htend := tendsto_massOf_chain_absorbed q hq0 hq1 (State.balancedInit N)
    (absDenseDisconnected N ε) hss
  have hlim : (∑ s ∈ absDenseDisconnected N ε,
      terminalStatePMF q hq0 hq1 (State.balancedInit N) s) =
      probDenseDisconnected N q hq0 hq1 ε := rfl
  rw [hlim] at htend
  exact le_of_tendsto htend (Filter.Eventually.of_forall hbound)

/-- **Finite-horizon dense-disconnection bridge.** The terminal dense-disconnected
probability is at most the horizon-`n` dense mass plus the binomial upper tail of the
deletion count and the walk survival probability. -/
theorem probDenseDisconnected_le_chainDense_add_binom_tail {N : ℕ} (hN : 2 ≤ N) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    probDenseDisconnected N q hq0.le hq1.le ε ≤
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
        (absDenseDisconnected N ε) +
      (∑ k ∈ Finset.Ico ⌈(1 - ε) * (Nat.choose N 2 : ℝ)⌉₊ (n + 1),
        OffendedVoterModel.Foundations.Probability.binomProb n (1 - q) k) +
      OffendedVoterModel.Foundations.RandomWalk.survProb N (1 - q) n (N / 2) := by
  classical
  let M : ℕ := Nat.choose N 2
  let m : ℕ := ⌈(1 - ε) * (M : ℝ)⌉₊
  let A : Finset (Coupled N) := coupledPreimage N (absDisconnected N)
  let D : Finset (Coupled N) := coupledPreimage N (absDenseDisconnected N ε)
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ N))
  have hDsub : D ⊆ A := by
    intro c hc
    simp only [D, A, coupledPreimage, absDenseDisconnected, Finset.mem_filter,
      Finset.mem_univ, true_and] at hc ⊢
    exact hc.1
  have hAD : A = D ∪ (A \ D) := by
    rw [Finset.union_comm]
    exact (Finset.sdiff_union_of_subset hDsub).symm
  have hDmass : OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n) D ≤
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
        (absDenseDisconnected N ε) := by
    change OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n)
      (coupledPreimage N (absDenseDisconnected N ε)) ≤ _
    rw [massOf_coupledChain_preimage (N := N) q hq0.le hq1.le n (absDenseDisconnected N ε)]
  have hSparse : OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n) (A \ D) ≤
      OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n) (delGe N m) := by
    apply massOf_le_of_support
    intro c hc hcAD
    have hcA : c ∈ A := (Finset.mem_sdiff.mp hcAD).1
    have hcD : c ∉ D := (Finset.mem_sdiff.mp hcAD).2
    have hcAbs : c.1 ∈ absDisconnected N := by
      simpa only [A, coupledPreimage, Finset.mem_filter, Finset.mem_univ, true_and] using hcA
    have hcNotDense : ¬ ε * (M : ℝ) ≤ (c.1.edges.card : ℝ) := by
      intro hge
      apply hcD
      simp only [D, coupledPreimage, absDenseDisconnected, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hcAbs, hge⟩
    have hcard := coupled_support_edges_add_deletions (N := N) q hq0.le hq1.le n c hc
    have hlt : (c.1.edges.card : ℝ) < ε * (M : ℝ) := not_le.mp hcNotDense
    have hcast : (c.1.edges.card : ℝ) + (c.2.2.1 : ℝ) = (M : ℝ) := by
      exact_mod_cast hcard
    have hd : (1 - ε) * (M : ℝ) < (c.2.2.1 : ℝ) := by nlinarith
    rw [mem_delGe]
    rw [show m = ⌈(1 - ε) * (M : ℝ)⌉₊ from rfl, Nat.ceil_le]
    exact le_of_lt hd
  have hA : OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
      (absDisconnected N) ≤
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
        (absDenseDisconnected N ε) +
        OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n) (delGe N m) := by
    rw [← massOf_coupledChain_preimage (N := N) q hq0.le hq1.le n (absDisconnected N)]
    rw [show coupledPreimage N (absDisconnected N) = A from rfl, hAD]
    unfold OffendedVoterModel.Foundations.Probability.massOf
    rw [Finset.sum_union Finset.disjoint_sdiff]
    exact add_le_add hDmass hSparse
  have hm1 : 1 ≤ m := by
    rw [show m = ⌈(1 - ε) * (M : ℝ)⌉₊ from rfl]
    exact Nat.succ_le_of_lt (by
      rw [Nat.lt_ceil]
      simpa using mul_pos (by linarith : (0 : ℝ) < 1 - ε) hMpos)
  have hmM : m ≤ M := by
    rw [show m = ⌈(1 - ε) * (M : ℝ)⌉₊ from rfl, Nat.ceil_le]
    exact mul_le_of_le_one_left (le_of_lt hMpos) (by linarith : 1 - ε ≤ 1)
  have htail := massOf_coupledChain_delGe_le (N := N) q hq0.le hq1.le n m hm1 hmM
  have hsurv := coupled_notAbsorbed_le_survProb (N := N) q hq0.le hq1.le n (coupledStart N)
    (by simp [coupledStart, State.balancedInit_zCount])
  have hnotAbs : OffendedVoterModel.Foundations.Probability.massOf
      (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
      (Finset.univ.filter (fun s : State N => ¬ s.IsAbsorbed)) =
      OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n)
        (Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed)) := by
    rw [← massOf_coupledChain_preimage (N := N) q hq0.le hq1.le n
      (Finset.univ.filter (fun s : State N => ¬ s.IsAbsorbed))]
    congr 1
    ext c
    simp [coupledPreimage]
  have htail' :
      OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n)
        (delGe N ⌈(1 - ε) * (Nat.choose N 2 : ℝ)⌉₊) ≤
      ∑ k ∈ Finset.Ico ⌈(1 - ε) * (Nat.choose N 2 : ℝ)⌉₊ (n + 1),
        OffendedVoterModel.Foundations.Probability.binomProb n (1 - q) k := by
    simpa [m, M] using htail
  have hsurv' :
      OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n)
        (Finset.univ.filter (fun c : Coupled N => ¬ c.1.IsAbsorbed)) ≤
      OffendedVoterModel.Foundations.RandomWalk.survProb N (1 - q) n (N / 2) := by
    simpa [coupledChain, coupledStart] using hsurv
  have hA' :
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
        (absDisconnected N) ≤
      OffendedVoterModel.Foundations.Probability.massOf (chainPMF q hq0.le hq1.le (State.balancedInit N) n)
        (absDenseDisconnected N ε) +
        OffendedVoterModel.Foundations.Probability.massOf (coupledChain (N := N) q hq0.le hq1.le n)
          (delGe N ⌈(1 - ε) * (Nat.choose N 2 : ℝ)⌉₊) := by
    simpa [m, M] using hA
  have hbase := probDisconnected_le_mass_add_notAbsorbed (N := N) q hq0 hq1 n
  have hPD := probDenseDisconnected_le_probDisconnected (N := N) q hq0.le hq1.le ε
  linarith [hbase, hA', htail', hsurv', hnotAbs, hPD]

/-- For `ε ≥ 1` the dense-disconnected set is empty: a state with at least
`C(N,2)` edges is the complete graph, hence connected. -/
theorem absDenseDisconnected_eq_empty_of_one_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 1 ≤ ε) :
    absDenseDisconnected N ε = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  have hmem := Finset.mem_filter.mp hs
  have hdense : ε * (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := hmem.2
  have hsub : s.edges ⊆ State.completeEdges N := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, s.loopless e he⟩
  have hcard_le : s.edges.card ≤ Nat.choose N 2 := by
    calc s.edges.card ≤ (State.completeEdges N).card := Finset.card_le_card hsub
      _ = Nat.choose N 2 := State.completeEdges_card N
  have hcard_ge : (Nat.choose N 2 : ℝ) ≤ (s.edges.card : ℝ) := by
    have hpos : (0 : ℝ) ≤ (Nat.choose N 2 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcard_eq : s.edges.card = Nat.choose N 2 := by
    have hle : (s.edges.card : ℝ) ≤ (Nat.choose N 2 : ℝ) := by exact_mod_cast hcard_le
    exact_mod_cast le_antisymm hcard_le (by exact_mod_cast hcard_ge)
  have hedge : s.edges = State.completeEdges N :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, State.completeEdges_card])
  have hconn : s.toSimpleGraph.Connected := by
    have htop : s.toSimpleGraph = ⊤ := by
      ext u v
      rw [SimpleGraph.top_adj]
      have h : s.toSimpleGraph.Adj u v ↔ u ≠ v := by
        change s(u, v) ∈ s.edges ↔ u ≠ v
        rw [hedge]
        simp [State.completeEdges, Sym2.mk_isDiag_iff]
      exact h
    rw [htop]
    exact SimpleGraph.connected_top_iff.mpr ⟨⟨0, by omega⟩⟩
  have hnotconn : ¬ s.toSimpleGraph.Connected := (Finset.mem_filter.mp hmem.1).2.2
  exact hnotconn hconn

/-- **Final assembly, modulo the two explicit Props.** If for every `eps` and `delta`
there are parameters satisfying the nested epoch hypotheses and making the proved
uniform bound smaller than `delta`, then `NoDenseDisconnection` holds. The remaining
inputs are exactly `OneEpochBootstrapProp` (Part B) and `NearBoundaryExitProp` (Part C),
plus the numerical rate conditions. -/
theorem noDenseDisconnection_of_epoch_and_boundary {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hMain : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ →
      ∃ (η γmax γtmax C : ℝ) (γs γts : ℕ → ℕ → ℝ) (K L : ℕ → ℕ) (err : ℕ → ℝ),
        γmax + γtmax ≤ 1 / 4 ∧ 0 ≤ C ∧
        (∀ᶠ N : ℕ in Filter.atTop,
          8 ≤ N ∧ 2 ≤ N ∧
          GoodGraph N (γs N 0) (γts N 0) (State.balancedInit N) ∧
          ¬ bootstrapStop q ε η γmax γtmax N (State.balancedInit N) ∧
          GoodGraphSchedule γs γts ∧
          GoodGraphEnvelope γmax γtmax γs γts N (K N) ∧
          OneEpochBootstrapProp q hq0.le hq1.le ε η γmax γtmax γs γts L err ∧
          NearBoundaryExitProp q hq0.le hq1.le ε η γmax γtmax C err ∧
          0 ≤ err N ∧
          (K N : ℝ) * err N +
            (∑ k ∈ Finset.range (Nat.floor ((1 - ε) * (Nat.choose N 2 : ℝ)) + 1),
              OffendedVoterModel.Foundations.Probability.binomProb (K N * L N) (1 - q) k) +
            (C * Real.sqrt η + err N) < δ)) :
    NoDenseDisconnection q := by
  unfold NoDenseDisconnection
  intro hq0' hq1' ε hε
  by_cases hε1 : ε < 1
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨η, γmax, γtmax, C, γs, γts, K, L, err, hγ, hC, hEv⟩ := hMain ε hε hε1 δ hδ
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEv
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hN8, hN2, hgood, hnotstop, hsched, henv, hEpoch, hBoundary, herr, hbound⟩ := hN₀ N hN
    have hterm := probDenseDisconnected_le_uniform_epoch_bound (hγ := hγ) (hN := hN8)
      (hε0 := hε) (hε1 := hε1)
      hEpoch hsched henv hBoundary hq0 hq1 hN2 hC herr hgood hnotstop
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (show 0 ≤ probDenseDisconnected N q hq0' hq1' ε from by
        unfold probDenseDisconnected
        exact Finset.sum_nonneg fun s _ =>
          Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg))]
    linarith
  · have hεge : 1 ≤ ε := le_of_not_gt hε1
    rw [Metric.tendsto_atTop]
    intro δ hδ
    refine ⟨2, fun N hN => ?_⟩
    have hN' : 1 ≤ N := by omega
    have hempty := absDenseDisconnected_eq_empty_of_one_le (N := N) hN' hεge
    have hzero : probDenseDisconnected N q hq0' hq1' ε = 0 := by
      unfold probDenseDisconnected
      simp [hempty]
    rw [hzero, Real.dist_eq, sub_zero, abs_zero]
    exact hδ

end OffendedVoterModel.Proof
