module

public import OffendedVoterModel.Foundations.Probability.PMF
public import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators

public section

namespace OffendedVoterModel.Foundations.Probability

/-!
# Finite path distributions

The `L`-step path distribution of a kernel `K` on a finite type, as a `PMF` on
`Fin (L+1) → α`. This is the path-space adapter used by the discrete matrix Freedman
interface; it avoids measure-theoretic filtrations downstream.
-/

/-- The path distribution of `L` steps of `K` from `s0`. -/
@[expose] noncomputable def pathPMF {α : Type*} (K : α → PMF α) : (L : ℕ) → α → PMF (Fin (L + 1) → α)
  | 0, s0 => PMF.pure (fun _ => s0)
  | L + 1, s0 =>
      (K s0).bind (fun s1 => (pathPMF K L s1).map (fun ω => Fin.cons s0 ω))

@[simp]
theorem pathPMF_zero {α : Type*} (K : α → PMF α) (s0 : α) :
    pathPMF K 0 s0 = PMF.pure (fun _ => s0) := rfl

theorem pathPMF_succ {α : Type*} (K : α → PMF α) (L : ℕ) (s0 : α) :
    pathPMF K (L + 1) s0 =
      (K s0).bind (fun s1 => (pathPMF K L s1).map (fun ω => Fin.cons s0 ω)) := rfl

/-- Every path in the support of `pathPMF K L s0` starts at `s0`. -/
theorem pathPMF_support_zero {α : Type*} (K : α → PMF α) (L : ℕ) (s0 : α)
    {ω : Fin (L + 1) → α} (hω : ω ∈ (pathPMF K L s0).support) : ω 0 = s0 := by
  induction L generalizing s0 with
  | zero =>
      rw [pathPMF_zero] at hω
      have h : ω = fun _ => s0 := by simpa using hω
      rw [h]
  | succ L ih =>
      rw [pathPMF_succ] at hω
      obtain ⟨s1, -, hω⟩ :=
        (PMF.mem_support_bind_iff (p := K s0)
          (f := fun s1 => (pathPMF K L s1).map (fun ω => Fin.cons s0 ω))
          (b := ω)).mp hω
      obtain ⟨ω', -, hcons⟩ :=
        (PMF.mem_support_map_iff (f := fun ω => Fin.cons s0 ω)
          (p := pathPMF K L s1) (b := ω)).mp hω
      rw [← hcons, Fin.cons_zero]

/-- Paths whose head is not `s0` have zero mass under `pathPMF K L s0`. -/
theorem massOf_pathPMF_head_ne {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → PMF α) (L : ℕ) (s0 : α) :
    massOf (pathPMF K L s0)
      (Finset.univ.filter (fun ω : Fin (L + 1) → α => ω 0 ≠ s0)) = 0 := by
  unfold massOf
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have hp : pathPMF K L s0 ω = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hsupp
    exact hω.2 (pathPMF_support_zero K L s0 hsupp)
  rw [hp]
  simp

/-- The endpoint marginal of the path distribution is the iterated kernel. -/
theorem pathPMF_map_last {α : Type*} (K : α → PMF α) (L : ℕ) (s0 : α) :
    (pathPMF K L s0).map (fun ω => ω (Fin.last L)) = iterateKernel K L s0 := by
  induction L generalizing s0 with
  | zero => simp [pathPMF, iterateKernel, PMF.pure_map]
  | succ L ih =>
      rw [pathPMF_succ, PMF.map_bind]
      have hiter : iterateKernel K (L + 1) s0 = (K s0).bind (iterateKernel K L) := by
        rw [show L + 1 = 1 + L by omega, ← iterateKernel_bind_iterateKernel]
        simp [iterateKernel]
      rw [hiter]
      apply congrArg (fun f => (K s0).bind f)
      funext s1
      rw [PMF.map_comp]
      have hfun : ((fun ω => ω (Fin.last (L + 1))) ∘
          (fun ω => Fin.cons (α := fun _ => α) s0 ω)) =
          (fun ω => ω (Fin.last L)) := by
        funext ω
        exact Fin.cons_last (α := fun _ => α) s0 ω
      rw [hfun]
      exact ih s1

end OffendedVoterModel.Foundations.Probability
