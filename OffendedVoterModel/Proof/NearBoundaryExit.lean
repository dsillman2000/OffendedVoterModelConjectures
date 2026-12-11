module

public import OffendedVoterModel.Proof.EpochCut
public import OffendedVoterModel.Proof.DeletionGraphCut
public import OffendedVoterModel.Proof.Delayed
public import OffendedVoterModel.Proof.DenseConsensus
public import OffendedVoterModel.Proof.EpochBootstrap

open scoped BigOperators

public section

attribute [local instance] Classical.propDecidable

namespace OffendedVoterModel.Proof

/-!
# Near-boundary exit: deterministic deletion bridges

If `t` is obtained from a good dense graph `s` by deleting edges, the surviving graph `t`
is connected as soon as no vertex loses too many incident edges. This module isolates the
deterministic core of the Part C near-boundary exit; the probabilistic per-vertex deletion
bounds are proved elsewhere.
-/

namespace State

/-- Membership in `incidentEdges` for a complete-graph edge. -/
theorem mem_incidentEdges_iff {N : ℕ} {v : Fin N} {e : Sym2 (Fin N)}
    (he : e ∈ completeEdges N) : e ∈ incidentEdges N v ↔ v ∈ e := by
  simp [incidentEdges, he]

/-- A cut edge of `s` has exactly one endpoint in `S`, and that endpoint is joined to it
by a complete-graph edge. -/
theorem exists_endpoint_mem_cutEdges {N : ℕ} {s : State N} {S : Finset (Fin N)}
    {e : Sym2 (Fin N)} (he : e ∈ s.cutEdges S) :
    ∃ v ∈ S, e ∈ completeEdges N ∧ v ∈ e := by
  classical
  revert he
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    change s(x, y) ∈ OffendedVoterModel.Foundations.FinGraph.cutEdges s.toSimpleGraph S at he
    rw [OffendedVoterModel.Foundations.FinGraph.mem_cutEdges] at he
    obtain ⟨hedge, hcross⟩ := he
    rw [toSimpleGraph_edgeFinset] at hedge
    rw [OffendedVoterModel.Foundations.FinGraph.cutSet_mk] at hcross
    have hloop : ¬ s(x, y).IsDiag := s.loopless s(x, y) hedge
    rw [Sym2.mk_isDiag_iff] at hloop
    have hmemC : s(x, y) ∈ completeEdges N :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Sym2.mk_isDiag_iff] using hloop⟩
    by_cases hx : x ∈ S
    · exact ⟨x, hx, hmemC, Sym2.mem_mk_left _ _⟩
    · have hy : y ∈ S := by
        by_contra hy
        have : (decide (x ∈ S) != decide (y ∈ S)) = false := by simp [hx, hy]
        rw [this] at hcross
        exact Bool.false_ne_true hcross
      exact ⟨y, hy, hmemC, Sym2.mem_mk_right _ _⟩

/-- Every cut edge of `s` that is absent from `t` is a deleted edge crossing `S`. -/
theorem cutEdges_sdiff_subset_deleted_crossing {N : ℕ} (s t : State N) (S : Finset (Fin N))
    (_hsub : t.edges ⊆ s.edges) :
    s.cutEdges S \ t.cutEdges S ⊆
      (s.edges \ t.edges).filter (fun e => ∃ v ∈ S, e ∈ incidentEdges N v) := by
  classical
  intro e he
  rw [Finset.mem_sdiff] at he
  have hcut : e ∈ s.cutEdges S := he.1
  have hlost : e ∉ t.cutEdges S := he.2
  have hcutmem := hcut
  change e ∈ OffendedVoterModel.Foundations.FinGraph.cutEdges s.toSimpleGraph S at hcut
  rw [OffendedVoterModel.Foundations.FinGraph.mem_cutEdges] at hcut
  obtain ⟨hedge, hcross⟩ := hcut
  rw [toSimpleGraph_edgeFinset] at hedge
  have hnotT : e ∉ t.edges := by
    intro het
    apply hlost
    change e ∈ OffendedVoterModel.Foundations.FinGraph.cutEdges t.toSimpleGraph S
    rw [OffendedVoterModel.Foundations.FinGraph.mem_cutEdges]
    exact ⟨by rwa [toSimpleGraph_edgeFinset], hcross⟩
  obtain ⟨v, hv, hcomp, hve⟩ := exists_endpoint_mem_cutEdges hcutmem
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hedge, hnotT⟩, ⟨v, hv, (mem_incidentEdges_iff hcomp).mpr hve⟩⟩

/-- **Per-vertex deletion bound on a cut.** If `t` is a subgraph of `s`, then the cut
across `S` loses at most the deleted edges incident to vertices of `S`. -/
theorem cutEdges_card_le_add_sum_degIn {N : ℕ} (s t : State N) (S : Finset (Fin N))
    (hsub : t.edges ⊆ s.edges) :
    (s.cutEdges S).card ≤
      (t.cutEdges S).card + ∑ v ∈ S, degIn N v (s.edges \ t.edges) := by
  classical
  have hmono : t.cutEdges S ⊆ s.cutEdges S := cutEdges_mono_of_edges_subset hsub S
  have hcard : (s.cutEdges S \ t.cutEdges S).card =
      (s.cutEdges S).card - (t.cutEdges S).card := by
    rw [Finset.card_sdiff]
    have hinter : t.cutEdges S ∩ s.cutEdges S = t.cutEdges S :=
      Finset.inter_eq_left.mpr hmono
    rw [hinter]
  have hcard' : (s.cutEdges S).card =
      (t.cutEdges S).card + (s.cutEdges S \ t.cutEdges S).card := by
    have hle : (t.cutEdges S).card ≤ (s.cutEdges S).card := Finset.card_le_card hmono
    omega
  have hmain : (s.cutEdges S \ t.cutEdges S).card ≤
      ∑ v ∈ S, degIn N v (s.edges \ t.edges) := by
    have hcover := cutEdges_sdiff_subset_deleted_crossing s t S hsub
    refine (Finset.card_le_card hcover).trans ?_
    have hunion : (s.edges \ t.edges).filter
          (fun e => ∃ v ∈ S, e ∈ State.incidentEdges N v) =
        S.biUnion (fun v =>
          (s.edges \ t.edges).filter (fun e => e ∈ State.incidentEdges N v)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨he, v, hv, hve⟩
        exact ⟨v, hv, he, hve⟩
      · rintro ⟨v, hv, he, hve⟩
        exact ⟨he, v, hv, hve⟩
    rw [hunion]
    exact Finset.card_biUnion_le
  omega

end State

end OffendedVoterModel.Proof

namespace OffendedVoterModel.Proof

/-! ## The entropy potential `z log(H/z)` -/

/-- The entropy-like potential `z log(H/z)`, clamped to `0` at `z = 0` and `z ≥ H`. -/
@[expose] noncomputable def logPot (H : ℕ) (z : ℕ) : ℝ :=
  if z = 0 then 0 else if H ≤ z then 0 else (z : ℝ) * Real.log ((H : ℝ) / (z : ℝ))

theorem logPot_zero (H : ℕ) : logPot H 0 = 0 := by simp [logPot]

theorem logPot_eq_mul_log {H z : ℕ} (hz0 : z ≠ 0) (hzH : z < H) :
    logPot H z = (z : ℝ) * Real.log ((H : ℝ) / (z : ℝ)) := by
  simp [logPot, hz0, Nat.not_le.mpr hzH]

/-- For `z ≤ H` (including `z = 0` and `z = H`), the potential is `z log(H/z)`. -/
theorem logPot_eq_mul_log' {H z : ℕ} (hz : z ≤ H) :
    logPot H z = (z : ℝ) * Real.log ((H : ℝ) / (z : ℝ)) := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [logPot]
  · rcases Nat.eq_zero_or_pos z with rfl | hz0
    · simp [logPot]
    · rw [logPot_eq_mul_log hz0.ne' hlt]

theorem logPot_nonneg {H z : ℕ} (hzH : z ≤ H) : 0 ≤ logPot H z := by
  rw [logPot_eq_mul_log' hzH]
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  · have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    have hHle : (z : ℝ) ≤ (H : ℝ) := by exact_mod_cast hzH
    have h1 : (1 : ℝ) ≤ (H : ℝ) / (z : ℝ) := by
      rw [le_div_iff₀ hzR]
      simpa using hHle
    have hlog := Real.log_nonneg h1
    positivity

/-- The elementary second-difference inequality behind the uniform drift:
`Δ(z log z) ≥ 1/(3z)` for `z ≥ 2`. -/
theorem log_second_diff_ge {z : ℕ} (hz : 2 ≤ z) :
    (1 / (3 * (z : ℝ))) ≤
      ((z : ℝ) + 1) * Real.log (1 + 1 / (z : ℝ)) +
        ((z : ℝ) - 1) * Real.log (1 - 1 / (z : ℝ)) := by
  have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz1 : (0 : ℝ) < (z : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hlog1 : 2 / (2 * (z : ℝ) + 1) ≤ Real.log (1 + 1 / (z : ℝ)) := by
    have h := Real.le_log_one_add_of_nonneg (x := 1 / (z : ℝ)) (by positivity)
    have heq : 2 * (1 / (z : ℝ)) / (1 / (z : ℝ) + 2) = 2 / (2 * (z : ℝ) + 1) := by
      field_simp
      ring
    rwa [heq] at h
  have hlog2 : -1 / ((z : ℝ) - 1) ≤ Real.log (1 - 1 / (z : ℝ)) := by
    have h1 : (1 : ℝ) - 1 / (z : ℝ) = ((z : ℝ) - 1) / (z : ℝ) := by field_simp
    rw [h1]
    have h2 : ((z : ℝ) - 1) / (z : ℝ) = ((z : ℝ) / ((z : ℝ) - 1))⁻¹ := by
      field_simp
    rw [h2, Real.log_inv]
    have hx : (0 : ℝ) < (z : ℝ) / ((z : ℝ) - 1) := by positivity
    have h := Real.log_le_sub_one_of_pos hx
    have harg : (z : ℝ) / ((z : ℝ) - 1) - 1 = 1 / ((z : ℝ) - 1) := by
      field_simp
      ring
    rw [harg] at h
    have hgoal : -1 / ((z : ℝ) - 1) = -(1 / ((z : ℝ) - 1)) := by ring
    rw [hgoal]
    linarith
  have h1 : ((z : ℝ) + 1) * (2 / (2 * (z : ℝ) + 1)) ≤
      ((z : ℝ) + 1) * Real.log (1 + 1 / (z : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog1 (by positivity)
  have h2 : ((z : ℝ) - 1) * (-1 / ((z : ℝ) - 1)) ≤
      ((z : ℝ) - 1) * Real.log (1 - 1 / (z : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog2 (le_of_lt hz1)
  have h2' : ((z : ℝ) - 1) * (-1 / ((z : ℝ) - 1)) = -1 := by
    field_simp
  have hsum : ((z : ℝ) + 1) * (2 / (2 * (z : ℝ) + 1)) - 1 =
      1 / (2 * (z : ℝ) + 1) := by
    field_simp
    ring
  have hfin : (1 / (3 * (z : ℝ))) ≤ 1 / (2 * (z : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  linarith [h1, h2, h2', hsum, hfin]

/-- The second difference of `z log(H/z)` equals minus the `D` expression. -/
theorem log_div_second_diff (H z : ℝ) (hH : 0 < H) (hz : 1 < z) :
    (z + 1) * Real.log (H / (z + 1)) - 2 * (z * Real.log (H / z)) +
        (z - 1) * Real.log (H / (z - 1)) =
      -((z + 1) * Real.log (1 + 1 / z) + (z - 1) * Real.log (1 - 1 / z)) := by
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < z - 1 := by linarith
  have hp : 0 < z + 1 := by linarith
  rw [Real.log_div hH.ne' hp.ne', Real.log_div hH.ne' hz0.ne',
    Real.log_div hH.ne' hz1.ne']
  rw [show (1 : ℝ) + 1 / z = (z + 1) / z by field_simp,
    show (1 : ℝ) - 1 / z = (z - 1) / z by field_simp]
  rw [Real.log_div hp.ne' hz0.ne', Real.log_div hz1.ne' hz0.ne']
  ring

/-- **Second-difference bound for `logPot`.** For `1 ≤ z < H`,
`logPot (z+1) - 2 logPot z + logPot (z-1) ≤ -1/(3z)`. -/
theorem logPot_second_diff_le {H z : ℕ} (hH : 2 ≤ H) (hz1 : 1 ≤ z) (hzH : z < H) :
    logPot H (z + 1) - 2 * logPot H z + logPot H (z - 1) ≤ -(1 / (3 * (z : ℝ))) := by
  rcases eq_or_lt_of_le hz1 with rfl | hz2
  · -- z = 1
    have h2 : logPot H 2 = 2 * Real.log ((H : ℝ) / 2) := by
      rw [logPot_eq_mul_log' (by omega : 2 ≤ H)]
      norm_num
    have h1 : logPot H 1 = Real.log (H : ℝ) := by
      rw [logPot_eq_mul_log' (by omega : 1 ≤ H)]
      simp
    have h0 : logPot H 0 = 0 := logPot_zero H
    have hdelta : logPot H 2 - 2 * logPot H 1 + logPot H 0 =
        -2 * Real.log 2 := by
      have hHne : (H : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
        exact this.ne'
      rw [h2, h1, h0, Real.log_div hHne (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [hdelta, show -(1 / (3 * ((1 : ℕ) : ℝ))) = -(1 / 3) by norm_num]
    have hlog2pos : (1 / 6 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  · -- z ≥ 2
    have hzR : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz2
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    rw [logPot_eq_mul_log' (by omega : z + 1 ≤ H),
      logPot_eq_mul_log' (le_of_lt hzH), logPot_eq_mul_log' (by omega : z - 1 ≤ H)]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hz1, Nat.cast_one]
    rw [log_div_second_diff (H : ℝ) (z : ℝ) hHpos hzR]
    have hD := log_second_diff_ge hz2
    linarith

end OffendedVoterModel.Proof

namespace OffendedVoterModel.Proof
namespace State

theorem zCount_le (s : State N) : s.zCount ≤ N := by
  simpa [zCount] using Finset.card_le_univ s.ones

theorem zMin_eq_min_zCount (s : State N) : s.zMin = min s.zCount (N - s.zCount) := rfl

theorem zCount_pos_of_discordant {N : ℕ} {s : State N} {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) : 0 < s.zCount := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [isDiscordant_mk] at he
    unfold zCount
    apply Finset.card_pos.mpr
    by_cases hx : x ∈ s.ones
    · exact ⟨x, hx⟩
    · have hy : y ∈ s.ones := by
        by_contra hy
        simp [hx, hy] at he
      exact ⟨y, hy⟩

theorem zCount_lt_of_discordant {N : ℕ} {s : State N} {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) : s.zCount < N := by
  have hle := zCount_le s
  have hne : s.zCount ≠ N := by
    intro h
    induction e using Sym2.ind with
    | _ x y =>
      rw [isDiscordant_mk] at he
      have huniv : s.ones = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [zCount, Fintype.card_fin] using h)
      have hx : x ∈ s.ones := by rw [huniv]; simp
      have hy : y ∈ s.ones := by rw [huniv]; simp
      simp [hx, hy] at he
  omega

theorem zMin_adoptOne_of_le {N : ℕ} {s : State N} {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) (hZ : 2 * (s.zCount + 1) ≤ N) :
    (s.adoptOne e).zMin = s.zMin + 1 := by
  have hzc : (s.adoptOne e).zCount = s.zCount + 1 := zCount_adoptOne s he
  have hle : s.zCount ≤ N - s.zCount := by omega
  have hz : s.zMin = s.zCount := by rw [zMin_eq_min_zCount, min_eq_left hle]
  rw [zMin_eq_min_zCount, hzc, hz, min_eq_left]
  omega

theorem zMin_adoptZero_of_le {N : ℕ} {s : State N} {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) (hZ : 2 * s.zCount ≤ N) (hpos : 0 < s.zCount) :
    (s.adoptZero e).zMin = s.zMin - 1 := by
  have hzc : (s.adoptZero e).zCount = s.zCount - 1 := zCount_adoptZero s he
  have hle : s.zCount ≤ N - s.zCount := by omega
  have hz : s.zMin = s.zCount := by rw [zMin_eq_min_zCount, min_eq_left hle]
  rw [zMin_eq_min_zCount, hzc, hz, min_eq_left]
  omega

theorem zMin_adoptOne_of_gt {N : ℕ} {s : State N} {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) (hZ : N < 2 * s.zCount)
    (hsmall : 2 * (N - s.zCount) + 2 ≤ N) :
    (s.adoptOne e).zMin = s.zMin - 1 := by
  have hzc : (s.adoptOne e).zCount = s.zCount + 1 := zCount_adoptOne s he
  have hN := zCount_le s
  have hgt : N - s.zCount ≤ s.zCount := by omega
  have hz : s.zMin = N - s.zCount := by rw [zMin_eq_min_zCount, min_eq_right hgt]
  rw [zMin_eq_min_zCount, hzc, hz]
  have hN1 : N - (s.zCount + 1) = N - s.zCount - 1 := by omega
  rw [hN1, min_eq_right (by omega)]

theorem zMin_adoptZero_of_gt {N : ℕ} {s : State N} {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) (hZ : N < 2 * s.zCount)
    (hsmall : 2 * (N - s.zCount) + 2 ≤ N) :
    (s.adoptZero e).zMin = s.zMin + 1 := by
  have hzc : (s.adoptZero e).zCount = s.zCount - 1 := zCount_adoptZero s he
  have hN := zCount_le s
  have hgt : N - s.zCount ≤ s.zCount := by omega
  have hz : s.zMin = N - s.zCount := by rw [zMin_eq_min_zCount, min_eq_right hgt]
  rw [zMin_eq_min_zCount, hzc, hz]
  have hN1 : N - (s.zCount - 1) = N - s.zCount + 1 := by omega
  rw [hN1, min_eq_right (by omega)]

/-- Small-minority vote: the two voting outcomes move `zMin` to `zMin ± 1`. -/
theorem zMin_vote_of_small {N : ℕ} {s : State N} {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) {H : ℕ} (hzH : s.zMin < H) (hH : 2 * H ≤ N) :
    ((s.adoptOne e).zMin = s.zMin + 1 ∧ (s.adoptZero e).zMin = s.zMin - 1) ∨
      ((s.adoptOne e).zMin = s.zMin - 1 ∧ (s.adoptZero e).zMin = s.zMin + 1) := by
  have hz1 : s.zMin + 1 ≤ H := hzH
  by_cases hle : 2 * s.zCount ≤ N
  · left
    have hZ : s.zMin = s.zCount := by
      rw [zMin_eq_min_zCount, min_eq_left]; omega
    have hpos : 0 < s.zCount := zCount_pos_of_discordant he
    have hz1' : s.zCount + 1 ≤ H := by rw [← hZ]; exact hz1
    have hZ2 : 2 * (s.zCount + 1) ≤ N :=
      (Nat.mul_le_mul_left 2 hz1').trans hH
    refine ⟨?_, ?_⟩
    · exact zMin_adoptOne_of_le he hZ2
    · exact zMin_adoptZero_of_le he hle hpos
  · right
    have hgt : N - s.zCount ≤ s.zCount := by omega
    have hZ : s.zMin = N - s.zCount := by
      rw [zMin_eq_min_zCount, min_eq_right hgt]
    have hsmall1 : N - s.zCount + 1 ≤ H := by rw [← hZ]; exact hz1
    have hsmall : 2 * (N - s.zCount) + 2 ≤ N := by
      calc 2 * (N - s.zCount) + 2 = 2 * (N - s.zCount + 1) := by ring
        _ ≤ 2 * H := Nat.mul_le_mul_left 2 hsmall1
        _ ≤ N := hH
    refine ⟨?_, ?_⟩
    · exact zMin_adoptOne_of_gt he (by omega) hsmall
    · exact zMin_adoptZero_of_gt he (by omega) hsmall

end State
end OffendedVoterModel.Proof

namespace OffendedVoterModel.Proof
open OffendedVoterModel.Foundations.Probability

/-- One-step drift of `logPot(zMin)` under `stepPMF`, when a discordant edge exists. -/
theorem expect_logPot_zMin_stepPMF_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {H : ℕ} (hH : 2 ≤ H) (hH4 : 4 * H ≤ N) {s : State N}
    (hdisc : s.discordantEdges.Nonempty) (hzH : s.zMin < H) :
    expect (stepPMF q hq0 hq1 s) (fun t => logPot H t.zMin) ≤
      logPot H s.zMin - q / (6 * (s.zMin : ℝ)) := by
  classical
  have hH2 : 2 * H ≤ N := by omega
  unfold stepPMF
  rw [dite_eq_left hdisc, expect_uniformOfFinset_bind]
  have hterm : ∀ e ∈ s.discordantEdges,
      expect ((outcomePMF q hq0 hq1).bind (fun i =>
          PMF.pure (match i with
            | 0 => s.adoptOne e
            | 1 => s.adoptZero e
            | _ => s.deleteEdge e))) (fun t => logPot H t.zMin) ≤
        (1 - q) * logPot H s.zMin +
          (q / 2) * (logPot H (s.zMin + 1) + logPot H (s.zMin - 1)) := by
    intro e he
    have hd : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
    rw [expect_bind, Fin.sum_univ_three]
    simp only [outcomePMF_zero, outcomePMF_one, outcomePMF_two, expect_pure]
    have hdel : (s.deleteEdge e).zMin = s.zMin := by
      simp [State.deleteEdge, State.zMin]
    rcases State.zMin_vote_of_small hd hzH hH2 with ⟨h1, h0⟩ | ⟨h1, h0⟩
    · rw [h1, h0, hdel]
      exact le_of_eq (by ring)
    · rw [h1, h0, hdel]
      exact le_of_eq (by ring)
  have hsum : ∑ e ∈ s.discordantEdges, (s.discordantEdges.card : ℝ)⁻¹ *
      expect ((outcomePMF q hq0 hq1).bind (fun i =>
          PMF.pure (match i with
            | 0 => s.adoptOne e
            | 1 => s.adoptZero e
            | _ => s.deleteEdge e))) (fun t => logPot H t.zMin) ≤
      ∑ _e ∈ s.discordantEdges, (s.discordantEdges.card : ℝ)⁻¹ *
        ((1 - q) * logPot H s.zMin +
          (q / 2) * (logPot H (s.zMin + 1) + logPot H (s.zMin - 1))) :=
    Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hterm e he) (by positivity)
  refine hsum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < (s.discordantEdges.card : ℝ) :=
    Nat.cast_pos.mpr hdisc.card_pos
  have hz1 : 1 ≤ s.zMin := by
    rw [State.zMin_eq_min_zCount]
    obtain ⟨e, he⟩ := hdisc
    have hd : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
    have hp := State.zCount_pos_of_discordant hd
    have hl := State.zCount_lt_of_discordant hd
    omega
  have hΔ := logPot_second_diff_le hH hz1 hzH
  -- the average simplifies
  have hsimp : (s.discordantEdges.card : ℝ) * (s.discordantEdges.card : ℝ)⁻¹ *
      ((1 - q) * logPot H s.zMin +
        (q / 2) * (logPot H (s.zMin + 1) + logPot H (s.zMin - 1))) =
      logPot H s.zMin + (q / 2) * (logPot H (s.zMin + 1) - 2 * logPot H s.zMin +
        logPot H (s.zMin - 1)) := by
    field_simp
    ring
  rw [← mul_assoc, hsimp]
  have hzpos : (0 : ℝ) < (s.zMin : ℝ) := by exact_mod_cast (by omega : 0 < s.zMin)
  have hbound : (q / 2) * (logPot H (s.zMin + 1) - 2 * logPot H s.zMin +
      logPot H (s.zMin - 1)) ≤ (q / 2) * (-(1 / (3 * (s.zMin : ℝ)))) :=
    mul_le_mul_of_nonneg_left hΔ (by positivity)
  have hq6 : (q / 2) * (-(1 / (3 * (s.zMin : ℝ)))) = -(q / (6 * (s.zMin : ℝ))) := by ring
  rw [hq6] at hbound
  linarith

end OffendedVoterModel.Proof

namespace OffendedVoterModel.Proof
open OffendedVoterModel.Foundations.Probability

/-- One-step drift of `logPot(zMin)` under `delayedStep`, given a min-degree bound. -/
theorem expect_logPot_zMin_delayedStep_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {H : ℕ} (hH : 2 ≤ H) (hH4 : 4 * H ≤ N) {κ : ℝ} (_hκ : 0 ≤ κ)
    {s : State N} (hdisc : s.discordantEdges.Nonempty) (hzH : s.zMin < H)
    (hdeg : κ * N ≤ (s.minDegree : ℝ)) (hHN : 2 * H ≤ κ * N) :
    expect (delayedStep q hq0 hq1 s) (fun t => logPot H t.zMin) ≤
      logPot H s.zMin - q * κ / (6 * N) := by
  classical
  have hdel := expect_delayedStep q hq0 hq1 s (fun t => logPot H t.zMin)
  rw [dite_eq_left hdisc] at hdel
  have hcardE : ((State.completeEdges N).card : ℝ) = (Nat.choose N 2 : ℝ) := by
    rw [State.completeEdges_card]
  rw [hcardE] at hdel
  have hstep := expect_logPot_zMin_stepPMF_le q hq0 hq1 hH hH4 hdisc hzH
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hz1 : 1 ≤ s.zMin := by
    obtain ⟨e, he⟩ := hdisc
    have hd : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
    rw [State.zMin_eq_min_zCount]
    have hp := State.zCount_pos_of_discordant hd
    have hl := State.zCount_lt_of_discordant hd
    omega
  have hz : (0 : ℝ) < (s.zMin : ℝ) := by exact_mod_cast (by omega : 0 < s.zMin)
  have hzle : (s.zMin : ℝ) ≤ (s.minDegree : ℝ) := by
    have hHle : (H : ℝ) ≤ κ * (N : ℝ) / 2 := by
      have := hHN
      nlinarith
    have hzH' : (s.zMin : ℝ) < H := by exact_mod_cast hzH
    linarith
  have hDlb : (s.zMin : ℝ) * (κ * (N : ℝ) / 2) ≤ (s.discordantEdges.card : ℝ) := by
    have h1 : s.zMin * (s.minDegree - s.zMin) ≤ s.discordantEdges.card :=
      State.discordantEdges_card_ge_zMin_mul_minDegree s
    have h2 : κ * (N : ℝ) / 2 ≤ ((s.minDegree - s.zMin : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by
        have : s.zMin ≤ s.minDegree := by exact_mod_cast hzle
        exact this)]
      have hHle : (H : ℝ) ≤ κ * (N : ℝ) / 2 := by
        have := hHN
        nlinarith
      have hzH' : (s.zMin : ℝ) < H := by exact_mod_cast hzH
      linarith
    calc (s.zMin : ℝ) * (κ * (N : ℝ) / 2) ≤
        (s.zMin : ℝ) * ((s.minDegree - s.zMin : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (s.discordantEdges.card : ℝ) := by exact_mod_cast h1
  have hCpos : (0 : ℝ) < (Nat.choose N 2 : ℝ) := by
    have : 0 < Nat.choose N 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hCle : (Nat.choose N 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have h1 : Nat.choose N 2 * 2 ≤ N * N := by
      rw [Nat.choose_two_right]
      exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1))
    have h2 : (Nat.choose N 2 : ℝ) * 2 ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast h1
    linarith
  have hratio : (s.zMin : ℝ) * κ / (N : ℝ) ≤
      (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) := by
    calc (s.zMin : ℝ) * κ / (N : ℝ) =
        ((s.zMin : ℝ) * (κ * (N : ℝ) / 2)) / ((N : ℝ) ^ 2 / 2) := by
          field_simp
      _ ≤ (s.discordantEdges.card : ℝ) / ((N : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_right hDlb (by positivity)
      _ ≤ (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hCpos hCle
  rw [hdel]
  set r : ℝ := (s.discordantEdges.card : ℝ) / (Nat.choose N 2 : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hmul : r * expect (stepPMF q hq0 hq1 s) (fun t => logPot H t.zMin) ≤
      r * (logPot H s.zMin - q / (6 * (s.zMin : ℝ))) :=
    mul_le_mul_of_nonneg_left hstep hr0
  have hkey : q * κ / (6 * (N : ℝ)) ≤ r * (q / (6 * (s.zMin : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ q / (6 * (s.zMin : ℝ)))
    have heq : ((s.zMin : ℝ) * κ / (N : ℝ)) * (q / (6 * (s.zMin : ℝ))) =
        q * κ / (6 * (N : ℝ)) := by
      field_simp
    rwa [heq] at h1
  have hcalc : r * (logPot H s.zMin - q / (6 * (s.zMin : ℝ))) + (1 - r) * logPot H s.zMin =
      logPot H s.zMin - r * (q / (6 * (s.zMin : ℝ))) := by ring
  linarith [hmul, hkey, hcalc]

end OffendedVoterModel.Proof

namespace OffendedVoterModel.Proof
namespace State

/-- A vote cannot increase the expected minority count. -/
theorem zMin_adopt_add_le {N : ℕ} {s : State N} {e : Sym2 (Fin N)}
    (he : s.isDiscordant e = true) :
    (s.adoptOne e).zMin + (s.adoptZero e).zMin ≤ 2 * s.zMin := by
  have hN := zCount_le s
  have hzc1 := zCount_adoptOne s he
  have hzc0 := zCount_adoptZero s he
  have hpos : 0 < s.zCount := zCount_pos_of_discordant he
  have hlt : s.zCount < N := zCount_lt_of_discordant he
  by_cases hle : 2 * s.zCount ≤ N
  · have hz : s.zMin = s.zCount := by rw [zMin_eq_min_zCount, min_eq_left]; omega
    have h1 : (s.adoptOne e).zMin ≤ s.zCount + 1 := by
      rw [zMin_eq_min_zCount, hzc1]; exact Nat.min_le_left _ _
    have h0 : (s.adoptZero e).zMin ≤ s.zCount - 1 := by
      rw [zMin_eq_min_zCount, hzc0]; exact Nat.min_le_left _ _
    calc (s.adoptOne e).zMin + (s.adoptZero e).zMin ≤
        (s.zCount + 1) + (s.zCount - 1) := add_le_add h1 h0
      _ = 2 * s.zCount := by omega
      _ = 2 * s.zMin := by rw [hz]
  · have hgt : N - s.zCount ≤ s.zCount := by omega
    have hz : s.zMin = N - s.zCount := by rw [zMin_eq_min_zCount, min_eq_right hgt]
    have h1 : (s.adoptOne e).zMin ≤ N - s.zCount - 1 := by
      rw [zMin_eq_min_zCount, hzc1]; exact Nat.min_le_right _ _
    have h0 : (s.adoptZero e).zMin ≤ N - s.zCount + 1 := by
      rw [zMin_eq_min_zCount, hzc0]
      have : N - (s.zCount - 1) = N - s.zCount + 1 := by omega
      rw [this]; exact Nat.min_le_right _ _
    calc (s.adoptOne e).zMin + (s.adoptZero e).zMin ≤
        (N - s.zCount - 1) + (N - s.zCount + 1) := add_le_add h1 h0
      _ = 2 * (N - s.zCount) := by omega
      _ = 2 * s.zMin := by rw [hz]

end State
end OffendedVoterModel.Proof

namespace OffendedVoterModel.Proof
open OffendedVoterModel.Foundations.Probability

set_option maxHeartbeats 1000000 in
theorem expect_zMin_stepPMF_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s : State N} (hdisc : s.discordantEdges.Nonempty) :
    expect (stepPMF q hq0 hq1 s) (fun t => (t.zMin : ℝ)) ≤ (s.zMin : ℝ) := by
  classical
  unfold stepPMF
  rw [dite_eq_left hdisc, expect_uniformOfFinset_bind]
  have hterm : ∀ e ∈ s.discordantEdges,
      expect ((outcomePMF q hq0 hq1).bind (fun i =>
          PMF.pure (match i with
            | 0 => s.adoptOne e
            | 1 => s.adoptZero e
            | _ => s.deleteEdge e))) (fun t => (t.zMin : ℝ)) ≤ (s.zMin : ℝ) := by
    intro e he
    have hd : s.isDiscordant e = true := (Finset.mem_filter.mp he).2
    rw [expect_bind, Fin.sum_univ_three]
    simp only [outcomePMF_zero, outcomePMF_one, outcomePMF_two, expect_pure]
    have hdel : (s.deleteEdge e).zMin = s.zMin := by
      simp [State.deleteEdge, State.zMin]
    have hsum := State.zMin_adopt_add_le hd
    have hcast : ((s.adoptOne e).zMin : ℝ) + ((s.adoptZero e).zMin : ℝ) ≤ 2 * (s.zMin : ℝ) := by
      exact_mod_cast hsum
    have hz : (0 : ℝ) ≤ (s.zMin : ℝ) := Nat.cast_nonneg _
    rw [hdel]
    nlinarith
  have hsum := Finset.sum_le_sum fun e he =>
    mul_le_mul_of_nonneg_left (hterm e he) (by positivity : (0:ℝ) ≤ (s.discordantEdges.card : ℝ)⁻¹)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < (s.discordantEdges.card : ℝ) := Nat.cast_pos.mpr hdisc.card_pos
  have hgoal : (s.discordantEdges.card : ℝ) *
      ((s.discordantEdges.card : ℝ)⁻¹ * (s.zMin : ℝ)) = (s.zMin : ℝ) := by
    field_simp
  rw [hgoal] at hsum
  exact hsum

theorem expect_zMin_delayedStep_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State N) :
    expect (delayedStep q hq0 hq1 s) (fun t => (t.zMin : ℝ)) ≤ (s.zMin : ℝ) := by
  classical
  have h := expect_delayedStep q hq0 hq1 s (fun t => (t.zMin : ℝ))
  split_ifs at h with hdisc
  · have hstep := expect_zMin_stepPMF_le q hq0 hq1 hdisc
    set r : ℝ := (s.discordantEdges.card : ℝ) / ((State.completeEdges N).card : ℝ) with hr
    have hne : (State.completeEdges N).Nonempty := hdisc.mono (by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.loopless e (Finset.mem_filter.mp he).1⟩)
    have hcomp : (0 : ℝ) < ((State.completeEdges N).card : ℝ) := by exact_mod_cast hne.card_pos
    have hr0 : 0 ≤ r := by positivity
    have hsub : s.discordantEdges ⊆ State.completeEdges N := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.loopless e (Finset.mem_filter.mp he).1⟩
    have hr1 : r ≤ 1 := by
      rw [hr, div_le_one hcomp]
      exact_mod_cast Finset.card_le_card hsub
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left hstep hr0]
  · rw [h]

/-! ## The half-stopped coupled chain -/

/-- The exit stopping region: consensus, too many minority vertices, a failed min-degree
event, or absorption. The voter coordinate is frozen here while the deletion graph keeps
thinning. -/
@[expose] def exitStop {N : ℕ} (κ : ℝ) (H : ℕ)
    (x : State N × Finset (Sym2 (Fin N))) : Prop :=
  x.1.zMin = 0 ∨ H ≤ x.1.zMin ∨ ¬ goodEdges κ N x.2 ∨ x.1.IsAbsorbed

noncomputable instance {N : ℕ} (κ : ℝ) (H : ℕ) : DecidablePred (exitStop (N := N) κ H) :=
  fun x => by classical exact inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- One step of the half-stopped coupled chain. -/
@[expose] noncomputable def exitStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (x : State N × Finset (Sym2 (Fin N))) : PMF (State N × Finset (Sym2 (Fin N))) :=
  if h : (State.completeEdges N).Nonempty then
    (uniformOfFinset (State.completeEdges N) h).bind (fun e =>
      (outcomePMF q hq0 hq1).bind (fun i =>
        PMF.pure ((if stop x then x.1 else delayedUpdate x.1 e i),
          if i = 2 then x.2.erase e else x.2)))
  else PMF.pure x

/-- The half-stopped coupled chain. -/
@[expose] noncomputable def exitChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) :
    PMF (State N × Finset (Sym2 (Fin N))) :=
  iterateKernel (exitStep q hq0 hq1 stop) n x₀

theorem exitStep_map_snd {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (x : State N × Finset (Sym2 (Fin N))) :
    (exitStep q hq0 hq1 stop x).map Prod.snd = deletionGraphStep q hq0 hq1 x.2 := by
  unfold exitStep deletionGraphStep
  by_cases h : (State.completeEdges N).Nonempty
  · rw [dite_eq_left h, dite_eq_left h]
    simp [PMF.map_bind, PMF.pure_map]
  · rw [dite_eq_right h, dite_eq_right h]
    simp only [PMF.pure_map]

/-- The second marginal of the half-stopped chain is the deletion-graph chain. -/
theorem exitChain_map_snd {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) :
    (exitChain q hq0 hq1 stop n x₀).map Prod.snd =
      deletionGraphChain q hq0 hq1 n x₀.2 := by
  induction n with
  | zero => simp [exitChain, deletionGraphChain, iterateKernel, PMF.pure_map]
  | succ n ih =>
      have h1 : exitChain q hq0 hq1 stop (n + 1) x₀ =
          (exitChain q hq0 hq1 stop n x₀).bind (exitStep q hq0 hq1 stop) := rfl
      have h2 : deletionGraphChain q hq0 hq1 (n + 1) x₀.2 =
          (deletionGraphChain q hq0 hq1 n x₀.2).bind (deletionGraphStep q hq0 hq1) := rfl
      rw [h1, h2, ← ih, PMF.map_bind, PMF.bind_map]
      congr 1
      funext x
      exact exitStep_map_snd q hq0 hq1 stop x

/-- One-step containment: `E ⊆ edges` is preserved by the half-stopped step. -/
theorem exitStep_contain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    {x y : State N × Finset (Sym2 (Fin N))} (hE : x.2 ⊆ x.1.edges)
    (hy : y ∈ (exitStep q hq0 hq1 stop x).support) : y.2 ⊆ y.1.edges := by
  unfold exitStep at hy
  by_cases h : (State.completeEdges N).Nonempty
  · rw [dite_eq_left h] at hy
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨e, _, i, _, rfl⟩ := hy
    by_cases hs : stop x
    · rw [ite_eq_left hs]
      split_ifs
      · exact (Finset.erase_subset e x.2).trans hE
      · exact hE
    · rw [ite_eq_right hs]
      exact delayedUpdate_contains x.1 e i hE
  · rw [dite_eq_right h] at hy
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hE

/-- The exit stopping region is absorbing for the half-stopped chain. -/
theorem exitStep_exitStop {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {κ : ℝ} {H : ℕ}
    {x y : State N × Finset (Sym2 (Fin N))} (hstop : exitStop κ H x)
    (hy : y ∈ (exitStep q hq0 hq1 (exitStop κ H) x).support) : exitStop κ H y := by
  unfold exitStep at hy
  by_cases h : (State.completeEdges N).Nonempty
  · rw [dite_eq_left h] at hy
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨e, _, i, _, rfl⟩ := hy
    rw [ite_eq_left hstop]
    have hsub : (if i = 2 then x.2.erase e else x.2) ⊆ x.2 := by
      split_ifs
      · exact Finset.erase_subset _ _
      · exact le_rfl
    rcases hstop with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl fun hg => h (goodEdges_mono hsub hg)))
    · exact Or.inr (Or.inr (Or.inr h))
  · rw [dite_eq_right h] at hy
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hstop

/-- Expectation of a mapped PMF. -/
theorem expect_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    expect (p.map f) g = expect p (fun a => g (f a)) := by
  have h : p.map f = p.bind (fun a => PMF.pure (f a)) := rfl
  rw [h, expect_bind]
  simp only [expect_pure]
  rfl

/-- In the live region the first marginal of the half-stopped step is the delayed step. -/
theorem exitStep_map_fst_of_not_stop {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    {x : State N × Finset (Sym2 (Fin N))} (hs : ¬ stop x) :
    (exitStep q hq0 hq1 stop x).map Prod.fst = delayedStep q hq0 hq1 x.1 := by
  unfold exitStep delayedStep
  by_cases h : (State.completeEdges N).Nonempty
  · rw [dite_eq_left h, dite_eq_left h, PMF.map_bind]
    congr 1
    funext e
    rw [PMF.map_bind]
    congr 1
    funext i
    simp only [PMF.pure_map]
    rw [ite_eq_right hs]
  · rw [dite_eq_right h, dite_eq_right h]
    simp only [PMF.pure_map]

/-- In the stopped region the voter coordinate does not move. -/
theorem expect_exitStep_fst_of_stop {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    {x : State N × Finset (Sym2 (Fin N))} (hs : stop x) (g : State N → ℝ) :
    expect (exitStep q hq0 hq1 stop x) (fun y => g y.1) = g x.1 := by
  unfold exitStep
  by_cases h : (State.completeEdges N).Nonempty
  · rw [dite_eq_left h, expect_uniformOfFinset_bind]
    have hterm0 : ∀ e ∈ State.completeEdges N,
        expect ((outcomePMF q hq0 hq1).bind (fun i =>
            PMF.pure ((if stop x then x.1 else delayedUpdate x.1 e i),
              if i = 2 then x.2.erase e else x.2))) (fun y => g y.1) = g x.1 := by
      intro e _
      have hif : (fun i : Fin 3 => PMF.pure ((if stop x then x.1 else delayedUpdate x.1 e i),
          if i = 2 then x.2.erase e else x.2)) =
          (fun i : Fin 3 => PMF.pure (x.1, if i = 2 then x.2.erase e else x.2)) := by
        funext i
        rw [ite_eq_left hs]
      rw [hif, expect_bind, Fin.sum_univ_three]
      simp only [outcomePMF_zero, outcomePMF_one, outcomePMF_two, expect_pure]
      ring
    have hcard : (0 : ℝ) < ((State.completeEdges N).card : ℝ) := by
      exact_mod_cast h.card_pos
    calc ∑ e ∈ State.completeEdges N,
          ((State.completeEdges N).card : ℝ)⁻¹ *
            expect ((outcomePMF q hq0 hq1).bind (fun i =>
                PMF.pure ((if stop x then x.1 else delayedUpdate x.1 e i),
                  if i = 2 then x.2.erase e else x.2))) (fun y => g y.1)
        = ∑ _e ∈ State.completeEdges N,
            ((State.completeEdges N).card : ℝ)⁻¹ * g x.1 :=
          Finset.sum_congr rfl fun e he => by rw [hterm0 e he]
      _ = ((State.completeEdges N).card : ℝ) *
            (((State.completeEdges N).card : ℝ)⁻¹ * g x.1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = g x.1 := by field_simp
  · rw [dite_eq_right h, expect_pure]

/-- `terminalStatePMF` is harmonic for the half-stopped step. -/
theorem terminalStatePMF_harmonic_exitStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (x : State N × Finset (Sym2 (Fin N))) {t : State N} (ht : t.IsAbsorbed) :
    terminalStatePMF q hq0 hq1 x.1 t =
      expect (exitStep q hq0 hq1 stop x) (fun y => terminalStatePMF q hq0 hq1 y.1 t) := by
  by_cases hs : stop x
  · exact (expect_exitStep_fst_of_stop q hq0 hq1 stop hs
      (fun s => terminalStatePMF q hq0 hq1 s t)).symm
  · have hmap := exitStep_map_fst_of_not_stop q hq0 hq1 stop hs
    rw [← expect_map (p := exitStep q hq0 hq1 stop x) (f := Prod.fst)
      (g := fun s => terminalStatePMF q hq0 hq1 s t), hmap]
    exact terminalStatePMF_harmonic_delayedStep q hq0 hq1 x.1 ht

/-- For an absorbed target, `terminalStatePMF` equals its expectation under the half-stopped
chain. -/
theorem terminalStatePMF_eq_expect_exitChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (x₀ : State N × Finset (Sym2 (Fin N))) {t : State N} (ht : t.IsAbsorbed) (n : ℕ) :
    terminalStatePMF q hq0 hq1 x₀.1 t =
      expect (exitChain q hq0 hq1 stop n x₀) (fun y => terminalStatePMF q hq0 hq1 y.1 t) := by
  induction n with
  | zero => simp [exitChain, iterateKernel, expect_pure]
  | succ n ih =>
      have hnext : exitChain q hq0 hq1 stop (n + 1) x₀ =
          (exitChain q hq0 hq1 stop n x₀).bind (exitStep q hq0 hq1 stop) := rfl
      rw [hnext, expect_bind]
      have hcongr : ∑ y : State N × Finset (Sym2 (Fin N)),
            ((exitChain q hq0 hq1 stop n x₀) y).toReal *
              expect (exitStep q hq0 hq1 stop y) (fun z => terminalStatePMF q hq0 hq1 z.1 t) =
          ∑ y : State N × Finset (Sym2 (Fin N)),
            ((exitChain q hq0 hq1 stop n x₀) y).toReal * terminalStatePMF q hq0 hq1 y.1 t := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← terminalStatePMF_harmonic_exitStep q hq0 hq1 stop y ht]
      rw [hcongr]
      exact ih

/-- Expectation of a finite sum of functions. -/
theorem expect_finset_sum {α ι : Type*} [Fintype α] (p : PMF α) (s : Finset ι)
    (f : ι → α → ℝ) :
    expect p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expect p (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Harmonicity of the dense-disconnection probability. -/
theorem probDenseDisconnected_eq_expect_exitChain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε : ℝ) (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (x₀ : State N × Finset (Sym2 (Fin N))) (n : ℕ) :
    probDenseDisconnectedFrom N q hq0 hq1 ε x₀.1 =
      expect (exitChain q hq0 hq1 stop n x₀)
        (fun y => probDenseDisconnectedFrom N q hq0 hq1 ε y.1) := by
  classical
  unfold probDenseDisconnectedFrom
  rw [expect_finset_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have habs : t.IsAbsorbed := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
  exact terminalStatePMF_eq_expect_exitChain q hq0 hq1 stop x₀ habs n

/-- Containment invariant along the half-stopped chain. -/
theorem exitChain_contain {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) (h₀ : x₀.2 ⊆ x₀.1.edges)
    {y : State N × Finset (Sym2 (Fin N))} (hy : y ∈ (exitChain q hq0 hq1 stop n x₀).support) :
    y.2 ⊆ y.1.edges := by
  induction n generalizing y with
  | zero =>
      simp only [exitChain, iterateKernel, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact h₀
  | succ n ih =>
      have h1 : exitChain q hq0 hq1 stop (n + 1) x₀ =
          (exitChain q hq0 hq1 stop n x₀).bind (exitStep q hq0 hq1 stop) := rfl
      rw [h1, PMF.mem_support_bind_iff] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      exact exitStep_contain q hq0 hq1 stop (ih hx) hxy

/-- One-step supermartingale of `zMin` for the half-stopped chain. -/
theorem expect_zMin_exitStep_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (x : State N × Finset (Sym2 (Fin N))) :
    expect (exitStep q hq0 hq1 stop x) (fun y => (y.1.zMin : ℝ)) ≤ (x.1.zMin : ℝ) := by
  by_cases hs : stop x
  · exact (expect_exitStep_fst_of_stop q hq0 hq1 stop hs (fun s => (s.zMin : ℝ))).le
  · rw [← expect_map (p := exitStep q hq0 hq1 stop x) (f := Prod.fst)
      (g := fun s => (s.zMin : ℝ)), exitStep_map_fst_of_not_stop q hq0 hq1 stop hs]
    exact expect_zMin_delayedStep_le q hq0 hq1 x.1

/-- Multi-step supermartingale of `zMin`. -/
theorem expect_zMin_exitChain_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) :
    expect (exitChain q hq0 hq1 stop n x₀) (fun y => (y.1.zMin : ℝ)) ≤ (x₀.1.zMin : ℝ) := by
  induction n with
  | zero => simp [exitChain, iterateKernel, expect_pure]
  | succ n ih =>
      have h1 : exitChain q hq0 hq1 stop (n + 1) x₀ =
          (exitChain q hq0 hq1 stop n x₀).bind (exitStep q hq0 hq1 stop) := rfl
      rw [h1, expect_bind]
      refine (Finset.sum_le_sum fun x _ => ?_).trans ih
      by_cases hx : x ∈ (exitChain q hq0 hq1 stop n x₀).support
      · exact mul_le_mul_of_nonneg_left (expect_zMin_exitStep_le q hq0 hq1 stop x)
          ENNReal.toReal_nonneg
      · have hzero : exitChain q hq0 hq1 stop n x₀ x = 0 := by
          simpa [PMF.mem_support_iff] using hx
        simp [hzero]

/-- One-step drift of `logPot` for the half-stopped chain, on the live region. -/
theorem expect_logPot_exitStep_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {κ : ℝ} {H : ℕ} (hH : 2 ≤ H) (hH4 : 4 * H ≤ N) (hHN : 2 * H ≤ κ * N)
    {x : State N × Finset (Sym2 (Fin N))} (hE : x.2 ⊆ x.1.edges)
    (hstop : ¬ exitStop κ H x) :
    expect (exitStep q hq0 hq1 (exitStop κ H) x) (fun y => logPot H y.1.zMin) ≤
      logPot H x.1.zMin - q * κ / (6 * N) := by
  have hz0 : x.1.zMin ≠ 0 := fun h => hstop (Or.inl h)
  have hzHle : ¬ H ≤ x.1.zMin := fun h => hstop (Or.inr (Or.inl h))
  have hgood : goodEdges κ N x.2 := by
    by_contra h
    exact hstop (Or.inr (Or.inr (Or.inl h)))
  have habs : ¬ x.1.IsAbsorbed := fun h => hstop (Or.inr (Or.inr (Or.inr h)))
  have hzH : x.1.zMin < H := Nat.lt_of_not_le hzHle
  have hdisc : x.1.discordantEdges.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact habs h
  have hdeg : κ * (N : ℝ) ≤ (x.1.minDegree : ℝ) :=
    minDegree_ge_of_goodEdges (by omega) hE hgood
  have hκ0 : 0 ≤ κ := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    nlinarith
  rw [← expect_map (p := exitStep q hq0 hq1 (exitStop κ H) x) (f := Prod.fst)
    (g := fun s => logPot H s.zMin),
    exitStep_map_fst_of_not_stop q hq0 hq1 (exitStop κ H) hstop]
  exact expect_logPot_zMin_delayedStep_le (κ := κ) q hq0 hq1 hH hH4 hκ0 hdisc hzH hdeg hHN

/-- **Potential at a near-boundary start.** For `η ≤ e⁻²`, `1 ≤ z ≤ ηN` and
`H ≤ √η·N`, the entropy potential is at most `(1/2) η log(1/η) N`. -/
theorem logPot_le_half_mul_log {N z H : ℕ} {η : ℝ} (hη0 : 0 < η) (hηe : η ≤ Real.exp (-2))
    (hz1 : 1 ≤ z) (hzH : z < H) (hH : (H : ℝ) ≤ Real.sqrt η * (N : ℝ))
    (hzN : (z : ℝ) ≤ η * (N : ℝ)) :
    logPot H z ≤ (1 / 2) * η * Real.log (1 / η) * (N : ℝ) := by
  have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
  have hzH' : (z : ℝ) < (H : ℝ) := by exact_mod_cast hzH
  have hH0 : (0 : ℝ) < (H : ℝ) := lt_trans hz0 hzH'
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (z : ℝ) ≤ η * (N : ℝ) := hzN
    nlinarith
  have hφ : logPot H z = (z : ℝ) * Real.log ((H : ℝ) / (z : ℝ)) :=
    logPot_eq_mul_log (by omega) hzH
  rw [hφ]
  set L : ℝ := Real.log (1 / η) with hL
  have hL2 : 2 ≤ L := by
    rw [hL]
    have hlogη : Real.log η ≤ -2 := by
      have := Real.log_le_log hη0 hηe
      rwa [Real.log_exp] at this
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hη0.ne']
    simp only [Real.log_one]
    linarith
  -- bound `log(H/z)` by `log(√η N / z)`
  have hratio : (H : ℝ) / (z : ℝ) ≤ Real.sqrt η * (N : ℝ) / (z : ℝ) := by
    gcongr
  have hlog_le : Real.log ((H : ℝ) / (z : ℝ)) ≤
      Real.log (Real.sqrt η * (N : ℝ) / (z : ℝ)) :=
    Real.log_le_log (by positivity) hratio
  have hzlog : (z : ℝ) * Real.log ((H : ℝ) / (z : ℝ)) ≤
      (z : ℝ) * Real.log (Real.sqrt η * (N : ℝ) / (z : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_le (le_of_lt hz0)
  refine hzlog.trans ?_
  -- `log(√η N) = (1/2) log(1/η) + log N`
  have hsplit : Real.log (Real.sqrt η * (N : ℝ) / (z : ℝ)) =
      Real.log (η * (N : ℝ) / (z : ℝ)) + (1 / 2) * L := by
    have hsqrt : Real.log (Real.sqrt η) = (1 / 2) * Real.log η := by
      rw [Real.log_sqrt hη0.le]
      ring
    have hposη : Real.sqrt η * (N : ℝ) / (z : ℝ) =
        (η * (N : ℝ) / (z : ℝ)) * (1 / Real.sqrt η) := by
      field_simp
      rw [Real.sq_sqrt hη0.le]
    rw [hposη, Real.log_mul (by positivity) (by positivity)]
    have hlog1sqrt : Real.log (1 / Real.sqrt η) = (1 / 2) * L := by
      rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (Real.sqrt_pos.mpr hη0).ne']
      simp only [Real.log_one, zero_sub]
      rw [hsqrt]
      have hL' : L = -Real.log η := by rw [hL, one_div, Real.log_inv]
      rw [hL']
      ring
    rw [hlog1sqrt]
  rw [hsplit]
  -- `t log(1/t) ≤ 1 - t` for `t = z/(ηN)`
  have hEpos : (0 : ℝ) < η * (N : ℝ) := mul_pos hη0 hNpos
  have ht0 : (0 : ℝ) < (z : ℝ) / (η * (N : ℝ)) := by positivity
  have ht1 : (z : ℝ) / (η * (N : ℝ)) ≤ 1 := by
    rw [div_le_one hEpos]
    exact hzN
  -- rewrite `z * log(ηN/z)`
  have harg : η * (N : ℝ) / (z : ℝ) = ((z : ℝ) / (η * (N : ℝ)))⁻¹ := by
    field_simp
  have hkey : (z : ℝ) * Real.log (η * (N : ℝ) / (z : ℝ)) ≤ η * (N : ℝ) - (z : ℝ) := by
    rw [harg]
    have hineq : Real.log ((z : ℝ) / (η * (N : ℝ)))⁻¹ ≤
        ((z : ℝ) / (η * (N : ℝ)))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
    have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hz0)
    have hsimp : (z : ℝ) * (((z : ℝ) / (η * (N : ℝ)))⁻¹ - 1) =
        η * (N : ℝ) - (z : ℝ) := by
      field_simp
    linarith [hmul, hsimp]
  -- final linear bound
  have hprod : 0 ≤ (η * (N : ℝ) - (z : ℝ)) * (L - 2) :=
    mul_nonneg (sub_nonneg.mpr hzN) (sub_nonneg.mpr hL2)
  have hfinal : η * (N : ℝ) - (z : ℝ) + (1 / 2) * (z : ℝ) * L ≤
      (1 / 2) * η * (N : ℝ) * L := by nlinarith [hprod]
  calc (z : ℝ) * (Real.log (η * (N : ℝ) / (z : ℝ)) + (1 / 2) * L)
      = (z : ℝ) * Real.log (η * (N : ℝ) / (z : ℝ)) + (1 / 2) * (z : ℝ) * L := by ring
    _ ≤ η * (N : ℝ) - (z : ℝ) + (1 / 2) * (z : ℝ) * L := by linarith [hkey]
    _ ≤ (1 / 2) * η * (N : ℝ) * L := hfinal
    _ = (1 / 2) * η * Real.log (1 / η) * (N : ℝ) := by rw [hL]; ring

/-- **Telescoped drift.** The expected potential decreases by `qκ/(6N)` for every step spent
outside the stopping region. -/
theorem expect_logPot_exitChain_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {κ : ℝ} {H : ℕ} (hH : 2 ≤ H) (hH4 : 4 * H ≤ N) (hHN : 2 * H ≤ κ * N)
    (x₀ : State N × Finset (Sym2 (Fin N))) (hE : x₀.2 ⊆ x₀.1.edges) (T : ℕ) :
    expect (exitChain q hq0 hq1 (exitStop κ H) T x₀) (fun y => logPot H y.1.zMin) ≤
      logPot H x₀.1.zMin - q * κ / (6 * (N : ℝ)) *
        ∑ t ∈ Finset.range T,
          massOf (exitChain q hq0 hq1 (exitStop κ H) t x₀)
            (Finset.univ.filter (fun y => ¬ exitStop κ H y)) := by
  classical
  induction T with
  | zero => simp [exitChain, iterateKernel, expect_pure]
  | succ T ih =>
      set c : ℝ := q * κ / (6 * (N : ℝ)) with hc
      have hnext : exitChain q hq0 hq1 (exitStop κ H) (T + 1) x₀ =
          (exitChain q hq0 hq1 (exitStop κ H) T x₀).bind (exitStep q hq0 hq1 (exitStop κ H)) :=
        rfl
      rw [hnext, expect_bind]
      have hstep : ∀ x ∈ (exitChain q hq0 hq1 (exitStop κ H) T x₀).support,
          expect (exitStep q hq0 hq1 (exitStop κ H) x) (fun y => logPot H y.1.zMin) ≤
            logPot H x.1.zMin - c * (if ¬ exitStop κ H x then 1 else 0) := by
        intro x hx
        by_cases hs : ¬ exitStop κ H x
        · rw [ite_eq_left hs]
          have hcont := exitChain_contain q hq0 hq1 (exitStop κ H) T x₀ hE hx
          have hd := expect_logPot_exitStep_le q hq0 hq1 hH hH4 hHN hcont hs
          linarith
        · rw [ite_eq_right hs]
          have hstop : exitStop κ H x := not_not.mp hs
          have heq := expect_exitStep_fst_of_stop q hq0 hq1 (exitStop κ H) hstop
            (fun s => logPot H s.zMin)
          rw [heq]
          simp
      have hsum : ∑ x, ((exitChain q hq0 hq1 (exitStop κ H) T x₀) x).toReal *
            expect (exitStep q hq0 hq1 (exitStop κ H) x) (fun y => logPot H y.1.zMin) ≤
          ∑ x, ((exitChain q hq0 hq1 (exitStop κ H) T x₀) x).toReal *
            (logPot H x.1.zMin - c * (if ¬ exitStop κ H x then 1 else 0)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ (exitChain q hq0 hq1 (exitStop κ H) T x₀).support
        · exact mul_le_mul_of_nonneg_left (hstep x hx) ENNReal.toReal_nonneg
        · have hzero : exitChain q hq0 hq1 (exitStop κ H) T x₀ x = 0 := by
            simpa [PMF.mem_support_iff] using hx
          simp [hzero]
      refine hsum.trans ?_
      have hsplit : ∑ x, ((exitChain q hq0 hq1 (exitStop κ H) T x₀) x).toReal *
            (logPot H x.1.zMin - c * (if ¬ exitStop κ H x then 1 else 0)) =
          expect (exitChain q hq0 hq1 (exitStop κ H) T x₀) (fun y => logPot H y.1.zMin) -
            c * massOf (exitChain q hq0 hq1 (exitStop κ H) T x₀)
              (Finset.univ.filter (fun y => ¬ exitStop κ H y)) := by
        rw [massOf_filter_eq_expect]
        unfold expect
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hsplit]
      have hih := ih
      have hmono : massOf (exitChain q hq0 hq1 (exitStop κ H) T x₀)
          (Finset.univ.filter (fun y => ¬ exitStop κ H y)) ≥ 0 := by
        unfold massOf
        exact Finset.sum_nonneg fun y _ => ENNReal.toReal_nonneg
      rw [Finset.sum_range_succ]
      have hκ0 : 0 ≤ κ := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
        nlinarith
      have hc0 : 0 ≤ c := by rw [hc]; positivity
      nlinarith [hih, hmono, hc0]

/-- The mass of the live region is antitone along the half-stopped chain. -/
theorem massOf_notStop_exitChain_antitone {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {κ : ℝ} {H : ℕ} (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) :
    massOf (exitChain q hq0 hq1 (exitStop κ H) (n + 1) x₀)
        (Finset.univ.filter (fun y => ¬ exitStop κ H y)) ≤
      massOf (exitChain q hq0 hq1 (exitStop κ H) n x₀)
        (Finset.univ.filter (fun y => ¬ exitStop κ H y)) := by
  classical
  set A : Finset (State N × Finset (Sym2 (Fin N))) :=
    Finset.univ.filter (fun y => ¬ exitStop κ H y) with hA
  have h1 : exitChain q hq0 hq1 (exitStop κ H) (n + 1) x₀ =
      (exitChain q hq0 hq1 (exitStop κ H) n x₀).bind (exitStep q hq0 hq1 (exitStop κ H)) := rfl
  rw [h1, massOf_bind]
  have hpoint : ∀ x : State N × Finset (Sym2 (Fin N)),
      ((exitChain q hq0 hq1 (exitStop κ H) n x₀) x).toReal *
          massOf (exitStep q hq0 hq1 (exitStop κ H) x) A ≤
        ((exitChain q hq0 hq1 (exitStop κ H) n x₀) x).toReal *
          (if ¬ exitStop κ H x then 1 else 0) := by
    intro x
    by_cases hx : ¬ exitStop κ H x
    · rw [ite_eq_left hx]
      have hle : massOf (exitStep q hq0 hq1 (exitStop κ H) x) A ≤ 1 := by
        have h := massOf_le_massOf (exitStep q hq0 hq1 (exitStop κ H) x)
          (Finset.subset_univ A)
        rwa [massOf_univ] at h
      have hx0 : (0 : ℝ) ≤ ((exitChain q hq0 hq1 (exitStop κ H) n x₀) x).toReal :=
        ENNReal.toReal_nonneg
      nlinarith
    · rw [ite_eq_right hx]
      have hstop : exitStop κ H x := not_not.mp hx
      have hzero : massOf (exitStep q hq0 hq1 (exitStop κ H) x) A = 0 := by
        unfold massOf
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyA : ¬ exitStop κ H y := (Finset.mem_filter.mp hy).2
        by_cases hys : y ∈ (exitStep q hq0 hq1 (exitStop κ H) x).support
        · exact absurd (exitStep_exitStop q hq0 hq1 hstop hys) hyA
        · have : (exitStep q hq0 hq1 (exitStop κ H) x) y = 0 := by
            simpa [PMF.mem_support_iff] using hys
          simp [this]
      simp [hzero]
  refine (Finset.sum_le_sum fun x _ => hpoint x).trans ?_
  have hR : ∑ x, ((exitChain q hq0 hq1 (exitStop κ H) n x₀) x).toReal *
        (if ¬ exitStop κ H x then 1 else 0) =
      massOf (exitChain q hq0 hq1 (exitStop κ H) n x₀) A := by
    rw [massOf_filter_eq_expect]
    rfl
  rw [hR]

/-- The second marginal of the half-stopped chain gives the deletion-graph mass. -/
theorem massOf_exitChain_snd {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N))) (A : Finset (Finset (Sym2 (Fin N)))) :
    massOf (exitChain q hq0 hq1 stop n x₀)
        (Finset.univ.filter (fun y => y.2 ∈ A)) =
      massOf (deletionGraphChain q hq0 hq1 n x₀.2) A := by
  rw [← massOf_map_eq (exitChain q hq0 hq1 stop n x₀) Prod.snd A, exitChain_map_snd]

/-- An absorbed, connected state has all opinions equal. -/
theorem zMin_eq_zero_of_absorbed_of_connected {N : ℕ} {s : State N}
    (habs : s.IsAbsorbed) (hconn : s.toSimpleGraph.Connected) : s.zMin = 0 := by
  by_contra h
  have hpos : 0 < s.zMin := Nat.pos_of_ne_zero h
  exact not_connected_of_absorbed_of_zMin_pos habs hpos hconn

/-- Terminal mass of a non-terminal state from an absorbed start. -/
theorem terminalStatePMF_eq_zero_of_absorbed_of_ne {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {s₀ t : State N} (hs : s₀.IsAbsorbed) (hne : t ≠ s₀) :
    terminalStatePMF q hq0 hq1 s₀ t = 0 := by
  unfold terminalStatePMF
  apply le_antisymm ?_ (Real.sSup_nonneg (by rintro _ ⟨n, -, rfl⟩; exact ENNReal.toReal_nonneg))
  apply Real.sSup_le _ (by norm_num)
  rintro _ ⟨n, -, rfl⟩
  change ((chainPMF q hq0 hq1 s₀ n) t).toReal ≤ 0
  rw [chainPMF_of_absorbed q hq0 hq1 hs n]
  simp [PMF.pure_apply, hne]

/-- The graph built from a subset of the present edges is a subgraph. -/
theorem fromEdgeSet_le_toSimpleGraph {N : ℕ} {s : State N} {E : Finset (Sym2 (Fin N))}
    (hE : E ⊆ s.edges) :
    SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))) ≤ s.toSimpleGraph := by
  rw [SimpleGraph.fromEdgeSet_le]
  intro e he
  have heE : e ∈ E := he.1
  rw [← SimpleGraph.mem_edgeFinset, State.toSimpleGraph_edgeFinset]
  exact hE heE

/-- The dense-disconnection probability is at most one. -/
theorem probDenseDisconnectedFrom_le_one {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε : ℝ) (s : State N) :
    probDenseDisconnectedFrom N q hq0 hq1 ε s ≤ 1 := by
  classical
  have hss : ∀ a ∈ absDenseDisconnected N ε, a.IsAbsorbed := by
    intro a ha
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
  have htend := tendsto_massOf_chain_absorbed q hq0 hq1 s (absDenseDisconnected N ε) hss
  unfold probDenseDisconnectedFrom
  refine le_of_tendsto htend ?_
  exact Filter.Eventually.of_forall fun n => by
    calc massOf (chainPMF q hq0 hq1 s n) (absDenseDisconnected N ε)
        ≤ massOf (chainPMF q hq0 hq1 s n) Finset.univ :=
          massOf_le_massOf _ (Finset.subset_univ _)
      _ = 1 := massOf_univ _

/-- Expectation monotonicity on the support. -/
theorem expect_le_of_support {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) : expect p f ≤ expect p g := by
  unfold expect
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · have hzero : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hzero]

/-- A `0/1` indicator is nonnegative. -/
theorem indicator_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ (if P then 1 else 0) := by
  split_ifs <;> norm_num

/-- Pointwise four-indicator bound for the dense-disconnection probability. -/
theorem probDenseDisconnected_indicator_le {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε : ℝ) {κ : ℝ} {H : ℕ} {y : State N × Finset (Sym2 (Fin N))}
    (hsub : y.2 ⊆ y.1.edges) :
    probDenseDisconnectedFrom N q hq0 hq1 ε y.1 ≤
      (if H ≤ y.1.zMin then 1 else 0) +
      (if ¬ exitStop κ H y then 1 else 0) +
      (if ¬ goodEdges κ N y.2 then 1 else 0) +
      (if ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected then 1 else 0) := by
  classical
  have hle1 := probDenseDisconnectedFrom_le_one q hq0 hq1 ε y.1
  by_cases h1 : H ≤ y.1.zMin
  · rw [ite_eq_left h1]
    have hx : (0:ℝ) ≤ (if ¬ exitStop κ H y then 1 else 0) := indicator_nonneg _
    have hy : (0:ℝ) ≤ (if ¬ goodEdges κ N y.2 then 1 else 0) := indicator_nonneg _
    have hz : (0:ℝ) ≤ (if ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected then 1 else 0) :=
      indicator_nonneg _
    linarith
  · rw [ite_eq_right h1]
    by_cases h2 : ¬ exitStop κ H y
    · rw [ite_eq_left h2]
      have hy : (0:ℝ) ≤ (if ¬ goodEdges κ N y.2 then 1 else 0) := indicator_nonneg _
      have hz : (0:ℝ) ≤ (if ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected then 1 else 0) :=
        indicator_nonneg _
      linarith
    · rw [ite_eq_right h2]
      by_cases h3 : ¬ goodEdges κ N y.2
      · rw [ite_eq_left h3]
        have hz : (0:ℝ) ≤ (if ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected then 1 else 0) :=
          indicator_nonneg _
        linarith
      · rw [ite_eq_right h3]
        by_cases h4 : ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected
        · rw [ite_eq_left h4]
          linarith
        · rw [ite_eq_right h4]
          -- all four indicators vanish
          have hstop : exitStop κ H y := not_not.mp h2
          have hgood : goodEdges κ N y.2 := not_not.mp h3
          have hconn : (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected :=
            not_not.mp h4
          have hyconn : y.1.toSimpleGraph.Connected :=
            hconn.mono (fromEdgeSet_le_toSimpleGraph hsub)
          have hz0 : y.1.zMin = 0 := by
            rcases hstop with h | h | h | h
            · exact h
            · exact absurd h h1
            · exact absurd hgood h
            · exact zMin_eq_zero_of_absorbed_of_connected h hyconn
          have hyabs : y.1.IsAbsorbed := isAbsorbed_of_zMin_eq_zero hz0
          have hF0 : probDenseDisconnectedFrom N q hq0 hq1 ε y.1 = 0 := by
            unfold probDenseDisconnectedFrom
            refine Finset.sum_eq_zero fun t ht => ?_
            have htdis : ¬ t.toSimpleGraph.Connected :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2
            have htne : t ≠ y.1 := fun h => htdis (h ▸ hyconn)
            exact terminalStatePMF_eq_zero_of_absorbed_of_ne q hq0 hq1 hyabs htne
          rw [hF0]
          norm_num

/-- `η log(1/η) ≤ 2√η` for `η ∈ (0,1]`. -/
theorem eta_mul_log_le_sqrt {η : ℝ} (hη0 : 0 < η) (_hη1 : η ≤ 1) :
    η * Real.log (1 / η) ≤ 2 * Real.sqrt η := by
  have hsq : (1 / η : ℝ) = (1 / Real.sqrt η) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hη0.le]
  have hlog : Real.log (1 / η) = 2 * Real.log (1 / Real.sqrt η) := by
    rw [hsq, Real.log_pow]; norm_num
  rw [hlog]
  have hsqrtpos : (0:ℝ) < Real.sqrt η := Real.sqrt_pos.mpr hη0
  have h1 : Real.log (1 / Real.sqrt η) ≤ 1 / Real.sqrt η - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : (1:ℝ) / Real.sqrt η - 1 ≤ 1 / Real.sqrt η := by linarith
  have h3 : (1:ℝ) / Real.sqrt η = Real.sqrt η / η := by
    field_simp
    exact (Real.sq_sqrt hη0.le).symm
  have h4 : Real.log (1 / Real.sqrt η) ≤ Real.sqrt η / η := by linarith [h1, h3]
  have h5 : η * (2 * Real.log (1 / Real.sqrt η)) ≤ η * (2 * (Real.sqrt η / η)) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h4 (by norm_num)) hη0.le
  have hsimp : η * (2 * (Real.sqrt η / η)) = 2 * Real.sqrt η := by
    field_simp
  rw [hsimp] at h5
  exact h5

/-- The live mass is monotone in time (antitone in the index). -/
theorem massOf_notStop_exitChain_mono {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {κ : ℝ} {H : ℕ} {t T : ℕ} (ht : t ≤ T) (x₀ : State N × Finset (Sym2 (Fin N))) :
    massOf (exitChain q hq0 hq1 (exitStop κ H) T x₀)
        (Finset.univ.filter (fun y => ¬ exitStop κ H y)) ≤
      massOf (exitChain q hq0 hq1 (exitStop κ H) t x₀)
        (Finset.univ.filter (fun y => ¬ exitStop κ H y)) := by
  induction T with
  | zero =>
      have : t = 0 := by omega
      subst this
      rfl
  | succ T ih =>
      rcases Nat.eq_or_lt_of_le ht with hEq | hLt
      · subst hEq; rfl
      · exact (massOf_notStop_exitChain_antitone q hq0 hq1 T x₀).trans (ih (by omega))

/-- The entropy potential is nonnegative. -/
theorem logPot_nonneg_all (H z : ℕ) : 0 ≤ logPot H z := by
  by_cases h : z ≤ H
  · exact logPot_nonneg h
  · rw [logPot, ite_eq_right (by omega : z ≠ 0), ite_eq_left (by omega : H ≤ z)]

/-- Mass transfer for a predicate on the edge set. -/
theorem massOf_exitChain_snd_pred {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N × Finset (Sym2 (Fin N)) → Prop) [DecidablePred stop]
    (n : ℕ) (x₀ : State N × Finset (Sym2 (Fin N)))
    (P : Finset (Sym2 (Fin N)) → Prop) [DecidablePred P] :
    massOf (exitChain q hq0 hq1 stop n x₀) (Finset.univ.filter (fun y => P y.2)) =
      massOf (deletionGraphChain q hq0 hq1 n x₀.2) (Finset.univ.filter P) := by
  have hset : (Finset.univ : Finset (State N × Finset (Sym2 (Fin N)))).filter
        (fun y => P y.2) =
      (Finset.univ : Finset (State N × Finset (Sym2 (Fin N)))).filter
        (fun y => y.2 ∈ Finset.univ.filter P) := by
    apply Finset.filter_congr
    intro y _
    simp
  rw [hset, ← massOf_map_eq (exitChain q hq0 hq1 stop n x₀) Prod.snd
    (Finset.univ.filter P), exitChain_map_snd]

/-- **Near-boundary exit.** With `κ = ε/32`, `H` a barrier satisfying
`√ηN/2 ≤ H ≤ √ηN` and `2H ≤ κN`, the dense-disconnection probability is at most
`(2 + 1536/(qε))√η + 3N e^{−εN/32}`. -/
theorem nearBoundaryExit_aux {N : ℕ} {q ε η γ γt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η) (hηe : η ≤ Real.exp (-2))
    (hγ : γ + γt ≤ 1 / 4) (hN : 8 ≤ N)
    {s : State N} (hgood : GoodGraph N γ γt s) (hεp : ε ≤ edgeDensity N s)
    (hnear : NearBoundary N η s)
    {H : ℕ} (hH2 : 2 ≤ H) (hH4 : 4 * H ≤ N)
    (hHle : (H : ℝ) ≤ Real.sqrt η * (N : ℝ))
    (hHge : Real.sqrt η * (N : ℝ) / 2 ≤ (H : ℝ))
    (hHκ : 2 * (H : ℝ) ≤ (ε / 32) * (N : ℝ)) :
    probDenseDisconnectedFrom N q hq0.le hq1.le ε s ≤
      (2 + 1536 / (q * ε)) * Real.sqrt η + 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
  classical
  set κ : ℝ := ε / 32 with hκ
  set T : ℕ := exitHorizon N with hT
  set x₀ : State N × Finset (Sym2 (Fin N)) := (s, s.edges) with hx
  have hE : x₀.2 ⊆ x₀.1.edges := by simp [hx]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTge : (N : ℝ) ^ 2 / 8 ≤ (T : ℝ) := by
    rw [hT, exitHorizon]
    exact Nat.le_ceil _
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) ^ 2 / 8 := by positivity
    linarith
  have hqe : 0 < q * ε := mul_pos hq0 hε0
  have hη1 : η ≤ 1 := hηe.trans (Real.exp_le_one_iff.mpr (by norm_num))
  -- the start potential
  have hφ0 : logPot H s.zMin ≤ (1 / 2) * η * Real.log (1 / η) * (N : ℝ) := by
    by_cases hz0 : s.zMin = 0
    · rw [hz0, logPot_zero]
      have hlog : 0 ≤ Real.log (1 / η) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hη0]
        simpa using hη1
      positivity
    · by_cases hzH : s.zMin < H
      · have hz1 : 1 ≤ s.zMin := Nat.one_le_iff_ne_zero.mpr hz0
        exact logPot_le_half_mul_log hη0 hηe hz1 hzH hHle hnear
      · have hzHle : H ≤ s.zMin := Nat.le_of_not_lt hzH
        rw [logPot, ite_eq_right hz0, ite_eq_left hzHle]
        have hlog : 0 ≤ Real.log (1 / η) := by
          apply Real.log_nonneg
          rw [le_div_iff₀ hη0]
          simpa using hη1
        positivity
  -- harmonicity
  have hharm := probDenseDisconnected_eq_expect_exitChain q hq0.le hq1.le ε (exitStop κ H) x₀ T
  have hstep1 :
      expect (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
          (fun y => probDenseDisconnectedFrom N q hq0.le hq1.le ε y.1) ≤
        expect (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
          (fun y => (if H ≤ y.1.zMin then 1 else 0) +
            (if ¬ exitStop κ H y then 1 else 0) +
            (if ¬ goodEdges κ N y.2 then 1 else 0) +
            (if ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected then 1 else 0)) :=
    expect_le_of_support _ fun y hy =>
      probDenseDisconnected_indicator_le q hq0.le hq1.le ε
        (exitChain_contain q hq0.le hq1.le (exitStop κ H) T x₀ hE hy)
  rw [hharm]
  refine hstep1.trans ?_
  · rw [expect_add, expect_add, expect_add]
    rw [← massOf_filter_eq_expect (p := exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
          (fun y => H ≤ y.1.zMin),
        ← massOf_filter_eq_expect (p := exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
          (fun y => ¬ exitStop κ H y),
        ← massOf_filter_eq_expect (p := exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
          (fun y => ¬ goodEdges κ N y.2),
        ← massOf_filter_eq_expect (p := exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
          (fun y => ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected)]
    -- term (I)
    have hI : massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
        (Finset.univ.filter (fun y => H ≤ y.1.zMin)) ≤ 2 * Real.sqrt η := by
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
      have hmarkov := massOf_ge_le_expect_div
        (exitChain q hq0.le hq1.le (exitStop κ H) T x₀) (fun y => (y.1.zMin : ℝ))
        (H : ℝ) (fun y => Nat.cast_nonneg _) hHpos
      have hsup := expect_zMin_exitChain_le q hq0.le hq1.le (exitStop κ H) T x₀
      have hnear' : (s.zMin : ℝ) ≤ η * (N : ℝ) := hnear
      have hHN : η * (N : ℝ) ≤ 2 * Real.sqrt η * (H : ℝ) := by
        have h1 : 2 * Real.sqrt η * (Real.sqrt η * (N : ℝ) / 2) ≤
            2 * Real.sqrt η * (H : ℝ) := by gcongr
        have h2 : 2 * Real.sqrt η * (Real.sqrt η * (N : ℝ) / 2) = η * (N : ℝ) := by
          field_simp
          rw [Real.sq_sqrt hη0.le]
        linarith [h1, h2]
      have hmarkov' : massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
            (Finset.univ.filter (fun y => H ≤ y.1.zMin)) ≤
          expect (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
            (fun y => (y.1.zMin : ℝ)) / (H : ℝ) := by
        simpa [Nat.cast_le] using hmarkov
      calc massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
            (Finset.univ.filter (fun y => H ≤ y.1.zMin))
          ≤ expect (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
              (fun y => (y.1.zMin : ℝ)) / (H : ℝ) := hmarkov'
        _ ≤ (η * (N : ℝ)) / (H : ℝ) :=
            div_le_div_of_nonneg_right (hsup.trans hnear') hHpos.le
        _ ≤ 2 * Real.sqrt η := by
            rw [div_le_iff₀ hHpos]
            linarith [hHN]
    -- term (II)
    have hII : massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
        (Finset.univ.filter (fun y => ¬ exitStop κ H y)) ≤ 1536 / (q * ε) * Real.sqrt η := by
      have hHκ' : 2 * (H : ℝ) ≤ κ * (N : ℝ) := by rw [hκ]; exact hHκ
      have htel := expect_logPot_exitChain_le q hq0.le hq1.le hH2 hH4 hHκ' x₀ hE T
      have hκpos : 0 < κ := by rw [hκ]; positivity
      have hcpos : (0 : ℝ) < q * κ / (6 * (N : ℝ)) := by positivity
      have hφT : 0 ≤ expect (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
          (fun y => logPot H y.1.zMin) := by
        unfold expect
        exact Finset.sum_nonneg fun y _ =>
          mul_nonneg ENNReal.toReal_nonneg (logPot_nonneg_all H y.1.zMin)
      have hSigma : (q * κ / (6 * (N : ℝ))) *
            (∑ t ∈ Finset.range T,
              massOf (exitChain q hq0.le hq1.le (exitStop κ H) t x₀)
                (Finset.univ.filter (fun y => ¬ exitStop κ H y))) ≤
          logPot H s.zMin := by linarith [htel, hφT]
      have hTsum : (T : ℝ) * massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
            (Finset.univ.filter (fun y => ¬ exitStop κ H y)) ≤
          ∑ t ∈ Finset.range T,
            massOf (exitChain q hq0.le hq1.le (exitStop κ H) t x₀)
              (Finset.univ.filter (fun y => ¬ exitStop κ H y)) := by
        have hconst : ∑ _t ∈ Finset.range T,
              massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
                (Finset.univ.filter (fun y => ¬ exitStop κ H y)) =
            (T : ℝ) * massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
              (Finset.univ.filter (fun y => ¬ exitStop κ H y)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        rw [← hconst]
        refine Finset.sum_le_sum fun t ht => ?_
        exact massOf_notStop_exitChain_mono q hq0.le hq1.le
          (by simpa using (Finset.mem_range.mp ht).le) x₀
      have hkey : (q * κ / (6 * (N : ℝ))) * ((T : ℝ) *
            massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
              (Finset.univ.filter (fun y => ¬ exitStop κ H y))) ≤ logPot H s.zMin := by
        have h1 := mul_le_mul_of_nonneg_left hTsum hcpos.le
        linarith [h1, hSigma]
      have hct : q * ε * (N : ℝ) / 1536 ≤ (q * κ / (6 * (N : ℝ))) * (T : ℝ) := by
        rw [hκ]
        have hcoef : (0 : ℝ) ≤ q * ε / (192 * (N : ℝ)) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hTge hcoef
        have h2 : (q * ε / (192 * (N : ℝ))) * ((N : ℝ) ^ 2 / 8) =
            q * ε * (N : ℝ) / 1536 := by
          field_simp
          ring
        calc q * ε * (N : ℝ) / 1536
            = (q * ε / (192 * (N : ℝ))) * ((N : ℝ) ^ 2 / 8) := h2.symm
          _ ≤ (q * ε / (192 * (N : ℝ))) * (T : ℝ) := h1
          _ = (q * (ε / 32) / (6 * (N : ℝ))) * (T : ℝ) := by field_simp; ring
      have hmu2 : (q * ε * (N : ℝ) / 1536) *
            massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
              (Finset.univ.filter (fun y => ¬ exitStop κ H y)) ≤
          (1 / 2) * η * Real.log (1 / η) * (N : ℝ) := by
        have hmass0 : (0 : ℝ) ≤ massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
            (Finset.univ.filter (fun y => ¬ exitStop κ H y)) := by
          unfold massOf
          exact Finset.sum_nonneg fun y _ => ENNReal.toReal_nonneg
        have hm := mul_le_mul_of_nonneg_right hct hmass0
        calc (q * ε * (N : ℝ) / 1536) *
              massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
                (Finset.univ.filter (fun y => ¬ exitStop κ H y))
            ≤ ((q * κ / (6 * (N : ℝ))) * (T : ℝ)) *
                massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
                  (Finset.univ.filter (fun y => ¬ exitStop κ H y)) := hm
          _ = (q * κ / (6 * (N : ℝ))) * ((T : ℝ) *
                massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
                  (Finset.univ.filter (fun y => ¬ exitStop κ H y))) := by ring
          _ ≤ logPot H s.zMin := hkey
          _ ≤ (1 / 2) * η * Real.log (1 / η) * (N : ℝ) := hφ0
      have hle1 : massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
            (Finset.univ.filter (fun y => ¬ exitStop κ H y)) ≤
          ((1 / 2) * η * Real.log (1 / η) * (N : ℝ)) / (q * ε * (N : ℝ) / 1536) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < q * ε * (N : ℝ) / 1536)]
        linarith [hmu2]
      have hlog2 := eta_mul_log_le_sqrt hη0 hη1
      have harith : ((1 / 2) * η * Real.log (1 / η) * (N : ℝ)) /
            (q * ε * (N : ℝ) / 1536) ≤ 1536 / (q * ε) * Real.sqrt η := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < q * ε * (N : ℝ) / 1536)]
        have h1 : η * Real.log (1 / η) ≤ 2 * Real.sqrt η := hlog2
        have hR : (1536 / (q * ε) * Real.sqrt η) * (q * ε * (N : ℝ) / 1536) =
            (N : ℝ) * Real.sqrt η := by
          field_simp
        rw [hR]
        nlinarith [h1, hNpos, Real.sqrt_nonneg η]
      exact hle1.trans harith
    -- terms (III) and (IV)
    have hIII : massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
        (Finset.univ.filter (fun y => ¬ goodEdges κ N y.2)) ≤
        (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
      set A : Finset (Finset (Sym2 (Fin N))) :=
        Finset.univ.filter (fun E => ¬ goodEdges κ N E) with hA
      calc massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
            (Finset.univ.filter (fun y => ¬ goodEdges κ N y.2))
          = massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
              (Finset.univ.filter (fun y => y.2 ∈ A)) := by
            apply congrArg
            apply Finset.filter_congr
            intro y _
            simp [hA]
        _ = massOf (deletionGraphChain q hq0.le hq1.le T s.edges) A :=
            massOf_exitChain_snd q hq0.le hq1.le (exitStop κ H) T x₀ A
        _ ≤ (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
            rw [hA, hκ]
            exact deletionGraph_minDegree_tail_of_goodGraph hq0.le hq1.le hN hε0 hγ hgood hεp
    have hIV : massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
        (Finset.univ.filter (fun y =>
          ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected)) ≤
        (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) +
          (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
      set A : Finset (Finset (Sym2 (Fin N))) :=
        Finset.univ.filter (fun E =>
          ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Connected) with hA
      calc massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
            (Finset.univ.filter (fun y =>
              ¬ (SimpleGraph.fromEdgeSet (y.2 : Set (Sym2 (Fin N)))).Connected))
          = massOf (exitChain q hq0.le hq1.le (exitStop κ H) T x₀)
              (Finset.univ.filter (fun y => y.2 ∈ A)) := by
            apply congrArg
            apply Finset.filter_congr
            intro y _
            simp [hA]
        _ = massOf (deletionGraphChain q hq0.le hq1.le T s.edges) A :=
            massOf_exitChain_snd q hq0.le hq1.le (exitStop κ H) T x₀ A
        _ ≤ (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) +
              (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
            rw [hA]
            exact deletionGraph_disconnected_tail_of_goodGraph hq0.le hq1.le hN hε0 hγ hgood hεp
    linarith [hI, hII, hIII, hIV]

/-- **Eventual near-boundary exit.** For fixed `q, ε, η, γ, γt` with `η ≤ e⁻²`,
`η ≤ 1/16` and `2√η ≤ ε/32`, the bound holds for all sufficiently large `N` with the
explicit constant `C = 2 + 1536/(qε)` and error `3N e^{−εN/32}`. -/
theorem nearBoundaryExitProp_eventually {q ε η γ γt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η)
    (hηe : η ≤ Real.exp (-2)) (hη16 : η ≤ 1 / 16) (hηε : 2 * Real.sqrt η ≤ ε / 32)
    (hγ : γ + γt ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : State N, GoodGraph N γ γt s → ε ≤ edgeDensity N s →
      NearBoundary N η s →
      probDenseDisconnectedFrom N q hq0.le hq1.le ε s ≤
        (2 + 1536 / (q * ε)) * Real.sqrt η + 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by
  have hη1 : η ≤ 1 := hηe.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hηpos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  refine ⟨⌈8 / Real.sqrt η⌉₊ + 1, fun N hN s hgood hεp hnear => ?_⟩
  have hx8 : 8 ≤ Real.sqrt η * (N : ℝ) := by
    have h1 : (8 : ℝ) / Real.sqrt η ≤ (⌈8 / Real.sqrt η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈8 / Real.sqrt η⌉₊ : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hηpos] at h1
    nlinarith
  have hN8 : 8 ≤ N := by
    have hle1 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hη1
    have hN4 : (8 : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast hN4
  have hsqrt4 : Real.sqrt η ≤ 1 / 4 := by
    nlinarith [Real.sqrt_nonneg η, Real.sq_sqrt hη0.le]
  have hH2 : 2 ≤ ⌊Real.sqrt η * (N : ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hH4 : 4 * ⌊Real.sqrt η * (N : ℝ)⌋₊ ≤ N := by
    have hle : (⌊Real.sqrt η * (N : ℝ)⌋₊ : ℝ) ≤ Real.sqrt η * (N : ℝ) :=
      Nat.floor_le (by positivity)
    have : 4 * (⌊Real.sqrt η * (N : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  have hHle : (⌊Real.sqrt η * (N : ℝ)⌋₊ : ℝ) ≤ Real.sqrt η * (N : ℝ) :=
    Nat.floor_le (by positivity)
  have hHge : Real.sqrt η * (N : ℝ) / 2 ≤ (⌊Real.sqrt η * (N : ℝ)⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.sqrt η * (N : ℝ))
    have h' : Real.sqrt η * (N : ℝ) - 1 < (⌊Real.sqrt η * (N : ℝ)⌋₊ : ℝ) := by linarith
    nlinarith
  have hHκ : 2 * (⌊Real.sqrt η * (N : ℝ)⌋₊ : ℝ) ≤ (ε / 32) * (N : ℝ) := by
    nlinarith [hHle, hηε]
  exact nearBoundaryExit_aux hq0 hq1 hε0 hη0 hηe hγ hN8 hgood hεp hnear
    hH2 hH4 hHle hHge hHκ

/-- **Part C interface.** The eventual near-boundary bound yields `NearBoundaryExitProp`,
with the small-`N` values absorbed into the error. -/
theorem nearBoundaryExitProp_of_eventually {q ε η γ γt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε0 : 0 < ε) (hη0 : 0 < η)
    (hηe : η ≤ Real.exp (-2)) (hη16 : η ≤ 1 / 16) (hηε : 2 * Real.sqrt η ≤ ε / 32)
    (hγ : γ + γt ≤ 1 / 4) :
    ∃ N₀ : ℕ, NearBoundaryExitProp q hq0.le hq1.le ε η γ γt
      (2 + 1536 / (q * ε))
      (fun N => 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) +
        if N < N₀ then 1 else 0) := by
  classical
  obtain ⟨N₀, hN₀⟩ := nearBoundaryExitProp_eventually hq0 hq1 hε0 hη0 hηe hη16 hηε hγ
  refine ⟨N₀, fun N s hgood hεp hnear => ?_⟩
  by_cases hN : N < N₀
  · have hle1 := probDenseDisconnectedFrom_le_one q hq0.le hq1.le ε s
    have hif : (if N < N₀ then (1 : ℝ) else 0) = 1 := ite_eq_left hN
    dsimp only
    rw [hif]
    have hC : 0 ≤ (2 + 1536 / (q * ε)) * Real.sqrt η := by positivity
    have hexp : 0 ≤ 3 * (N : ℝ) * Real.exp (-(ε * (N : ℝ) / 32)) := by positivity
    linarith
  · have hbig := hN₀ N (by omega) s hgood hεp hnear
    have hif : (if N < N₀ then (1 : ℝ) else 0) = 0 := ite_eq_right hN
    dsimp only
    rw [hif, add_zero]
    linarith

end OffendedVoterModel.Proof
