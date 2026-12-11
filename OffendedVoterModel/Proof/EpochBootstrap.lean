module

public import OffendedVoterModel.Proof.Conjectures
public import OffendedVoterModel.Proof.NearBoundary
public import OffendedVoterModel.Proof.MatrixL2
public import OffendedVoterModel.Foundations.Probability.Expect

open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

public section

namespace OffendedVoterModel.Proof

/-!
# Epoch bootstrap interfaces (Part B, top-down)

This file starts the top-down Lean formalization recommended by the Gemini/Neon review:
the good-graph invariant, the sparse/near-boundary stopping predicates, and the stopped
kernel used by the multi-epoch bootstrap. It intentionally stops short of the
multi-epoch induction; the next step is to prove the epoch transition from the audited
Part B estimates.

The operator norm is mathlib's scoped `Matrix.Norms.L2Operator` norm (see
`OffendedVoterModel/Proof/MatrixL2.lean`), not the default `linftyOpNorm`.
-/

/-- Edge density `p = |E| / C(N,2)`. -/
@[expose] noncomputable def edgeDensity (N : ℕ) (s : State N) : ℝ :=
  (s.edges.card : ℝ) / (Nat.choose N 2 : ℝ)

/-- The `0/1` adjacency matrix of the surviving graph. -/
@[expose] noncomputable def adjMatrix {N : ℕ} (s : State N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if s(i, j) ∈ s.edges then 1 else 0

/-- The good-graph invariant: degree regularity plus a spectral operator-norm bound. -/
@[expose] def GoodGraph (N : ℕ) (γ γt : ℝ) (s : State N) : Prop :=
  let p := edgeDensity N s
  (∀ v : Fin N,
      |(s.toSimpleGraph.degree v : ℝ) - p * ((N : ℝ) - 1)| ≤ γt * p * N) ∧
    ‖adjMatrix s - p • (Matrix.of fun _ _ => (1 : ℝ))‖ ≤ γ * p * N

/-- The sparse stopping region: fewer than `ε C(N,2)` surviving edges. -/
@[expose] def Sparse (N : ℕ) (ε : ℝ) (s : State N) : Prop :=
  (s.edges.card : ℝ) < ε * (Nat.choose N 2 : ℝ)

/-- The near-boundary stopping region: `Z^min ≤ η N`. -/
@[expose] def NearBoundary (N : ℕ) (η : ℝ) (s : State N) : Prop :=
  (s.zMin : ℝ) ≤ η * N

/-- The full stopping region of the bootstrap: absorption, sparsity, near-boundary, or
failure of the good-graph invariant. -/
@[expose] def bootstrapStop (_q : ℝ) (ε η γ γt : ℝ) (N : ℕ) (s : State N) : Prop :=
  s.IsAbsorbed ∨ Sparse N ε s ∨ NearBoundary N η s ∨ ¬ GoodGraph N γ γt s

noncomputable instance (q ε η γ γt : ℝ) (N : ℕ) :
    DecidablePred (bootstrapStop q ε η γ γt N) :=
  fun s => by
    classical
    exact inferInstanceAs (Decidable (s.IsAbsorbed ∨ Sparse N ε s ∨
      NearBoundary N η s ∨ ¬ GoodGraph N γ γt s))

/-- The stopped one-step kernel: freeze on the bootstrap stopping region, otherwise
take the voter-model step. -/
@[expose] noncomputable def stoppedStep {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (stop : State N → Prop) [DecidablePred stop] (s : State N) : PMF (State N) :=
  if stop s then PMF.pure s else stepPMF q hq0 hq1 s

@[simp]
theorem stoppedStep_of_stop {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] {s : State N} (h : stop s) :
    stoppedStep q hq0 hq1 stop s = PMF.pure s := by
  simp [stoppedStep, h]

@[simp]
theorem stoppedStep_of_not_stop {N : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] {s : State N} (h : ¬ stop s) :
    stoppedStep q hq0 hq1 stop s = stepPMF q hq0 hq1 s := by
  simp [stoppedStep, h]

theorem GoodGraph.degree_bound {N : ℕ} {γ γt : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) (v : Fin N) :
    |(s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)| ≤
      γt * edgeDensity N s * N :=
  h.1 v

theorem GoodGraph.opNorm_bound {N : ℕ} {γ γt : ℝ} {s : State N}
    (h : GoodGraph N γ γt s) :
    ‖adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))‖ ≤
      γ * edgeDensity N s * N :=
  h.2

/-- Reachability of an endpoint from a start in `L` steps, expressed as an edge-drop
budget: at most one edge disappears per step. -/
@[expose] def EpochReachable {N : ℕ} (L : ℕ) (s s' : State N) : Prop :=
  s'.edges.card + L ≥ s.edges.card

/-- The stopped increment: set to zero on the stopping region, otherwise the given
state-dependent matrix increment. -/
@[expose] noncomputable def stoppedIncrement {N d : ℕ} (stop : State N → Prop) [DecidablePred stop]
    (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ) (s t : State N) :
    Matrix (Fin d) (Fin d) ℝ :=
  if stop s then 0 else Y s t

/-- On the stopping region the stopped increment is zero. -/
@[simp]
theorem stoppedIncrement_of_stop {N d : ℕ} {stop : State N → Prop} [DecidablePred stop]
    {s : State N} (hs : stop s) (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ)
    (t : State N) : stoppedIncrement stop Y s t = 0 := by
  simp [stoppedIncrement, hs]

/-- Off the stopping region the stopped increment is the original increment. -/
@[simp]
theorem stoppedIncrement_of_not_stop {N d : ℕ} {stop : State N → Prop} [DecidablePred stop]
    {s : State N} (hs : ¬ stop s) (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ)
    (t : State N) : stoppedIncrement stop Y s t = Y s t := by
  simp [stoppedIncrement, hs]

/-- On the stopping region the stopped increment has zero expectation. -/
theorem expectMatrix_stoppedIncrement_of_stop {N d : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] {s : State N} (hs : stop s)
    (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stoppedStep q hq0 hq1 stop s)
      (stoppedIncrement stop Y s) = 0 := by
  rw [stoppedStep_of_stop q hq0 hq1 hs]
  unfold stoppedIncrement
  simp only [ite_eq_left hs]
  rw [OffendedVoterModel.Foundations.Probability.expectMatrix_eq_sum]
  simp

/-- Off the stopping region the stopped increment agrees with the original increment. -/
theorem expectMatrix_stoppedIncrement_of_not_stop {N d : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {stop : State N → Prop} [DecidablePred stop] {s : State N} (hs : ¬ stop s)
    (Y : State N → State N → Matrix (Fin d) (Fin d) ℝ) :
    OffendedVoterModel.Foundations.Probability.expectMatrix (stoppedStep q hq0 hq1 stop s)
      (stoppedIncrement stop Y s) =
      OffendedVoterModel.Foundations.Probability.expectMatrix (stepPMF q hq0 hq1 s) (Y s) := by
  rw [stoppedStep_of_not_stop q hq0 hq1 hs]
  unfold stoppedIncrement
  simp only [ite_eq_right hs]

/-- Monotonicity of the good-graph invariant in the two error parameters. -/
theorem GoodGraph.mono {N : ℕ} {γ γ' γt γt' : ℝ} {s : State N}
    (hγ : γ ≤ γ') (hγt : γt ≤ γt') (h : GoodGraph N γ γt s) :
    GoodGraph N γ' γt' s := by
  have h' : (∀ v : Fin N,
      |(s.toSimpleGraph.degree v : ℝ) - edgeDensity N s * ((N : ℝ) - 1)| ≤
        γt * edgeDensity N s * N) ∧
      ‖adjMatrix s - edgeDensity N s • (Matrix.of fun _ _ => (1 : ℝ))‖ ≤
        γ * edgeDensity N s * N := h
  have hp : 0 ≤ edgeDensity N s := by
    unfold edgeDensity
    positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  constructor
  · intro v
    have h1 := h'.1 v
    have h2 : γt * edgeDensity N s * N ≤ γt' * edgeDensity N s * N := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγt hp) hN0
    linarith
  · have h1 := h'.2
    have h2 : γ * edgeDensity N s * N ≤ γ' * edgeDensity N s * N := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hp) hN0
    linarith

theorem bootstrapStop_of_absorbed {N : ℕ} {q ε η γ γt : ℝ} {s : State N}
    (h : s.IsAbsorbed) : bootstrapStop q ε η γ γt N s :=
  Or.inl h

theorem bootstrapStop_of_sparse {N : ℕ} {q ε η γ γt : ℝ} {s : State N}
    (h : Sparse N ε s) : bootstrapStop q ε η γ γt N s :=
  Or.inr (Or.inl h)

theorem bootstrapStop_of_nearBoundary {N : ℕ} {q ε η γ γt : ℝ} {s : State N}
    (h : NearBoundary N η s) : bootstrapStop q ε η γ γt N s :=
  Or.inr (Or.inr (Or.inl h))

theorem bootstrapStop_of_not_good {N : ℕ} {q ε η γ γt : ℝ} {s : State N}
    (h : ¬ GoodGraph N γ γt s) : bootstrapStop q ε η γ γt N s :=
  Or.inr (Or.inr (Or.inr h))

/-- Terminal mass of dense disconnected states, starting from an arbitrary state. -/
@[expose] noncomputable def probDenseDisconnectedFrom (N : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (ε : ℝ) (s : State N) : ℝ :=
  ∑ t ∈ absDenseDisconnected N ε, terminalStatePMF q hq0 hq1 s t

/-- The good-graph schedule is nondecreasing. -/
@[expose] def GoodGraphSchedule (γs γts : ℕ → ℕ → ℝ) : Prop :=
  ∀ N k, γs N k ≤ γs N (k + 1) ∧ γts N k ≤ γts N (k + 1)

/-- The schedule stays below the outer envelope up to time `K`. -/
@[expose] def GoodGraphEnvelope (γmax γtmax : ℝ) (γs γts : ℕ → ℕ → ℝ) (N K : ℕ) : Prop :=
  (∀ k ≤ K, γs N k ≤ γmax) ∧ (∀ k ≤ K, γts N k ≤ γtmax)

/-- **One-epoch bootstrap input, nested schedule.** The outer envelope `γmax, γtmax`
defines the time-homogeneous stopped kernel. The inner schedule `γs k, γts k` is
nondecreasing: from a state in `G_k` and outside the stopping region, one epoch lands
outside `G_{k+1}` with mass at most `err N`. -/
@[expose] noncomputable def OneEpochBootstrapProp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε η γmax γtmax : ℝ) (γs γts : ℕ → ℕ → ℝ) (L : ℕ → ℕ) (err : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (N : ℕ) (s : State N),
    GoodGraph N (γs N k) (γts N k) s →
    ¬ bootstrapStop q ε η γmax γtmax N s →
    OffendedVoterModel.Foundations.Probability.massOf
      (OffendedVoterModel.Foundations.Probability.iterateKernel
        (stoppedStep q hq0 hq1 (bootstrapStop q ε η γmax γtmax N)) (L N) s)
      (Finset.univ.filter (fun t : State N =>
        ¬ GoodGraph N (γs N (k + 1)) (γts N (k + 1)) t)) ≤ err N

/-- The "bad" region of the bootstrap: the good-graph invariant has failed. It is
contained in the stopping region, so the stopped kernel freezes on it. -/
@[expose] def BadGraph (N : ℕ) (γ γt : ℝ) (s : State N) : Prop :=
  ¬ GoodGraph N γ γt s

/-- The near-boundary good region: near the boundary, still good and dense. This is
where the Part C exit estimate applies. -/
@[expose] def NearBoundaryGood (N : ℕ) (ε η γ γt : ℝ) (s : State N) : Prop :=
  NearBoundary N η s ∧ GoodGraph N γ γt s ∧ ε ≤ edgeDensity N s

/-- **Near-boundary exit input.** From a good, dense, near-boundary state, the terminal
mass of dense disconnected states is at most `C sqrt(eta) + err N`. This is the
probabilistic Part C input; the deterministic bridge is in `NearBoundary.lean`. -/
@[expose] def NearBoundaryExitProp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ε η γ γt C : ℝ) (err : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (s : State N), GoodGraph N γ γt s → ε ≤ edgeDensity N s →
    NearBoundary N η s →
    probDenseDisconnectedFrom N q hq0 hq1 ε s ≤ C * Real.sqrt η + err N

end OffendedVoterModel.Proof
