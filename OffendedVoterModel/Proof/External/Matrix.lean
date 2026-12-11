module

public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Order
public import OffendedVoterModel.Proof.MatrixL2
public import OffendedVoterModel.Foundations.Probability.PathPMF
public import OffendedVoterModel.Foundations.Probability.Expect

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator BigOperators

public section

namespace OffendedVoterModel.Proof.External

/-!
# The external input: a kernel-level matrix Freedman inequality

This file records the **single** external hypothesis of the development, as an explicit
`Prop`-valued structure rather than an axiom. Nothing here asserts it; downstream theorems
take it as a hypothesis.

It is the finite-path-space (kernel-level) form of Tropp's matrix Freedman inequality. The
passage from the published measure-theoretic statement

  J. A. Tropp, *Freedman's inequality for matrix martingales*,
  Electron. Commun. Probab. **16** (2011), 262--270,

to this finite-kernel form is the standard path-space construction: put the natural
filtration on the finite path space, apply the matrix inequality to the terminal partial
sum, and use the on-support bound on the cumulative conditional-square expectation. That
passage is explained in the accompanying note; it is **not** formalized here, and no formal
development of Tropp's theorem is imported. The Lean proof below is therefore conditional
on this structure.

Concretely, and matching Tropp's one-sided form: on this finite path space the increment at
step `n+1` has conditional-square expectation equal to the kernel expectation in `apply`, so
the hypothesis is the predictable quadratic variation `W_L` with no shift. Tropp's Theorem
1.2 bounds the one-sided event `{exists k, lambda_max M_k >= t, |W_k| <= V}` by
`d * exp(-(t^2)/(2 (V + R t / 3)))`; applying it to the martingale and to its negative and
taking a union bound gives the `2d` norm form below, and the case `V = 0` follows by a
limit.

Source for a formal statement of the measure-theoretic inequality (not imported: it depends
on the TauCeti library):
<https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Probability/Martingale/MatrixFreedman.lean>
-/

/-- **Discrete matrix Freedman (kernel-level interface).** A path-space form of the
Matrix Freedman inequality for a finite Markov kernel `K`, with Markov-step increments
`Y n s t'`. This is the interface consumed by `EpochMartingales.lean`; it avoids
measure-theoretic filtrations downstream.

It is stated directly because the passage from Tropp's published theorem to this form is
not formalized (see the module docstring). Every theorem downstream is conditional on this
structure; it is the only external hypothesis of the development. -/
structure DiscreteMatrixFreedmanStatement : Prop where
  /-- Apply the interface to a concrete increment family. -/
  apply : ∀ {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (K : α → PMF α) (L : ℕ) (s0 : α)
    (Y : Fin L → α → α → Matrix (Fin d) (Fin d) ℝ)
    (R V t : ℝ),
    0 ≤ R → 0 ≤ V → 0 < t →
    (∀ n s t', (Y n s t').IsSymm) →
    (∀ n s, OffendedVoterModel.Foundations.Probability.expectMatrix (K s) (Y n s) = 0) →
    (∀ n s t', t' ∈ (K s).support → ‖Y n s t'‖ ≤ R) →
    (∀ ω ∈ (OffendedVoterModel.Foundations.Probability.pathPMF K L s0).support,
      ‖∑ n : Fin L, OffendedVoterModel.Foundations.Probability.expectMatrix (K (ω (Fin.castSucc n)))
        (fun t' => Y n (ω (Fin.castSucc n)) t' * Y n (ω (Fin.castSucc n)) t')‖ ≤ V) →
    OffendedVoterModel.Foundations.Probability.massOf (OffendedVoterModel.Foundations.Probability.pathPMF K L s0)
      {ω | t ≤ ‖∑ n : Fin L, Y n (ω (Fin.castSucc n)) (ω n.succ)‖}
      ≤ 2 * (d : ℝ) * Real.exp (-(t ^ 2) / (2 * (V + R * t / 3)))

end OffendedVoterModel.Proof.External
