module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import OffendedVoterModel.Foundations.RandomWalk.SpectralLimit
public import OffendedVoterModel.Proof.Series

public section

namespace OffendedVoterModel.Proof

/-!
# Paper-layer spectral limit (EHS26)

The library scaling limit uses laziness $\alpha=1-q$, where $q$ is the paper's
voting probability. Substituting $\alpha=1-q$ makes each limit term exactly the
$j$-th term of the corrected survival series $S(qx)$, so the midpoint survival
probability of the killed lazy walk converges to $S(qx)$, and after rescaling
time by $q$ to $S(x)$.

The printed series $b$ (with exponent $(j+1)^2$) is deliberately not used here.
Conjectures 4.1 and 4.2 remain open; no conjecture is stated or proved in this
module.
-/

/-- Substituting the paper laziness $\alpha=1-q$ turns a library limit term
into the corresponding term of the corrected series at $qx$. -/
theorem limitTerm_one_sub_eq (q x : ℝ) (j : ℕ) :
    OffendedVoterModel.Foundations.RandomWalk.limitTerm (1 - q) x j = (4 / Real.pi) * sTerm (q * x) j := by
  unfold OffendedVoterModel.Foundations.RandomWalk.limitTerm sTerm
  have hexp : Real.exp (-(((1 - (1 - q)) * Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * x)) =
      Real.exp (-(Real.pi ^ 2 / 2) * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * (q * x)) := by
    congr 1
    ring
  rw [hexp]
  ring

/-- The library limit series is exactly the corrected survival series at $qx$. -/
theorem tsum_limitTerm_eq_S (q x : ℝ) :
    (∑' j : ℕ, OffendedVoterModel.Foundations.RandomWalk.limitTerm (1 - q) x j) = S (q * x) := by
  rw [show (∑' j : ℕ, OffendedVoterModel.Foundations.RandomWalk.limitTerm (1 - q) x j) =
      ∑' j : ℕ, (4 / Real.pi) * sTerm (q * x) j by
    apply tsum_congr
    intro j
    exact limitTerm_one_sub_eq q x j]
  rw [tsum_mul_left]
  rfl

/-- The midpoint survival probability with laziness $1-q$ converges to $S(qx)$. -/
theorem tendsto_survProb_midpoint_S (q x : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Filter.Tendsto
      (fun M : ℕ => OffendedVoterModel.Foundations.RandomWalk.survProb (2 * M) (1 - q)
        (⌊((2 * M : ℕ) : ℝ) ^ 2 * x⌋₊) M)
      Filter.atTop (nhds (S (q * x))) := by
  have h := OffendedVoterModel.Foundations.RandomWalk.tendsto_survProb_midpoint_even (1 - q) x (by linarith) (by linarith) hx
  simpa [tsum_limitTerm_eq_S q x] using h

/-- The all-`N` midpoint survival probability with laziness `1-q` converges to `S(qx)`. -/
theorem tendsto_survProb_midpoint_S_all_N (q x : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Filter.Tendsto
      (fun N : ℕ => OffendedVoterModel.Foundations.RandomWalk.survProb N (1 - q) ⌊(N : ℝ) ^ 2 * x⌋₊ (N / 2))
      Filter.atTop (nhds (S (q * x))) := by
  have h := OffendedVoterModel.Foundations.RandomWalk.tendsto_survProb_midpoint (1 - q) x (by linarith) (by linarith) hx
  simpa [tsum_limitTerm_eq_S q x] using h

/-- All-`N` rescaled form: $S(x)$ is the limit of the all-`N` midpoint survival
probability at time $\lfloor N^2 (x/q) \rfloor$. -/
theorem tendsto_survProb_midpoint_S_all_N_rescaled (q x : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) :
    Filter.Tendsto
      (fun N : ℕ => OffendedVoterModel.Foundations.RandomWalk.survProb N (1 - q) ⌊(N : ℝ) ^ 2 * (x / q)⌋₊ (N / 2))
      Filter.atTop (nhds (S x)) := by
  have h := tendsto_survProb_midpoint_S_all_N q (x / q) hq0 hq1 (div_pos hx hq0)
  have hqx : q * (x / q) = x := by field_simp [ne_of_gt hq0]
  simpa [hqx] using h

/-- Rescaling time by $q$ gives convergence to $S(x)$ directly. -/
theorem tendsto_survProb_midpoint_S_rescaled (q x : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Filter.Tendsto
      (fun M : ℕ => OffendedVoterModel.Foundations.RandomWalk.survProb (2 * M) (1 - q)
        (⌊((2 * M : ℕ) : ℝ) ^ 2 * (x / q)⌋₊) M)
      Filter.atTop (nhds (S x)) := by
  have h := tendsto_survProb_midpoint_S q (x / q) hq0 hq1 (div_pos hx hq0)
  have hqx : q * (x / q) = x := by
    field_simp [ne_of_gt hq0]
  simpa [hqx] using h

end OffendedVoterModel.Proof
