module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Binomial

open scoped BigOperators

public section

namespace OffendedVoterModel.Foundations.Probability

/-!
# Finite binomial tails (generic library layer)

Elementary facts about the binomial distribution on $\{0,\dots,n\}$, proved
with the binomial theorem and finite sums only. The lower-tail bound is a
finite Chebyshev inequality used to control deletion counts in the voter model.
-/

/-- The binomial mass at $k$. -/
@[expose] noncomputable def binomProb (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Pascal recursion for binomial masses. -/
theorem binomProb_succ_succ (n : ℕ) (p : ℝ) (k : ℕ) :
    binomProb (n + 1) p (k + 1) =
      p * binomProb n p k + (1 - p) * binomProb n p (k + 1) := by
  unfold binomProb
  rw [Nat.choose_succ_succ, Nat.cast_add]
  rcases lt_trichotomy k n with h | h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e1 : k + m + 1 + 1 - (k + 1) = m + 1 := by omega
    have e2 : k + m + 1 - k = m + 1 := by omega
    have e3 : k + m + 1 - (k + 1) = m := by omega
    rw [e1, e2, e3]
    ring
  · subst h
    simp
    ring
  · have h1 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt h
    have h2 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

/-- Binomial masses vanish above `n`. -/
theorem binomProb_eq_zero_of_lt {n k : ℕ} (p : ℝ) (h : n < k) : binomProb n p k = 0 := by
  unfold binomProb
  rw [Nat.choose_eq_zero_of_lt h]
  simp

/-- Pascal recurrence for the binomial upper tail: increasing `n` by one adds
`p` times the mass at `j-1` to the tail starting at `j`. -/
theorem sum_Ico_binomProb_succ (n j : ℕ) (p : ℝ) (hj : 1 ≤ j) :
    (∑ k ∈ Finset.Ico j (n + 2), binomProb (n + 1) p k) =
      (∑ k ∈ Finset.Ico j (n + 1), binomProb n p k) + p * binomProb n p (j - 1) := by
  by_cases hbig : n + 2 ≤ j
  · have h1 : Finset.Ico j (n + 2) = ∅ := by
      ext k
      simp [Finset.mem_Ico]
      omega
    have h2 : Finset.Ico j (n + 1) = ∅ := by
      ext k
      simp [Finset.mem_Ico]
      omega
    rw [h1, h2, Finset.sum_empty, Finset.sum_empty, zero_add]
    rw [binomProb_eq_zero_of_lt p (by omega : n < j - 1), mul_zero]
  · have hjle : j ≤ n + 1 := by omega
    by_cases htop : j = n + 1
    · subst htop
      rw [Finset.Ico_self, Finset.sum_empty, zero_add]
      have hsingle : Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} := by
        ext k
        simp
      rw [hsingle, Finset.sum_singleton]
      have h := binomProb_succ_succ n p n
      rwa [binomProb_eq_zero_of_lt p (by omega : n < n + 1), mul_zero, add_zero] at h
    · have hjle' : j ≤ n := by omega
      rw [Finset.sum_Ico_eq_sum_range (fun k => binomProb (n + 1) p k) j (n + 2)]
      rw [Finset.sum_Ico_eq_sum_range (fun k => binomProb n p k) j (n + 1)]
      have hN : n + 2 - j = (n + 1 - j) + 1 := by omega
      rw [hN, Finset.sum_range_succ]
      have hlast : j + (n + 1 - j) = n + 1 := by omega
      rw [hlast]
      have hterm : ∀ k ∈ Finset.range (n + 1 - j),
          binomProb (n + 1) p (j + k) =
            p * binomProb n p (j + k - 1) + (1 - p) * binomProb n p (j + k) := by
        intro k _
        obtain ⟨m, hm⟩ : ∃ m, j + k = m + 1 := ⟨j + k - 1, by omega⟩
        rw [hm, binomProb_succ_succ]
        congr 2
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hlastterm : binomProb (n + 1) p (n + 1) = p * binomProb n p n := by
        have h := binomProb_succ_succ n p n
        rwa [binomProb_eq_zero_of_lt p (by omega : n < n + 1), mul_zero, add_zero] at h
      rw [hlastterm]
      have hshift :
          (∑ k ∈ Finset.range (n + 1 - j), binomProb n p (j + k - 1)) =
            binomProb n p (j - 1) +
              ((∑ k ∈ Finset.range (n + 1 - j), binomProb n p (j + k)) - binomProb n p n) := by
        have e : n + 1 - j = (n - j) + 1 := by omega
        rw [e, Finset.sum_range_succ']
        have hfirst : (∑ k ∈ Finset.range (n - j), binomProb n p (j + (k + 1) - 1)) =
            ∑ k ∈ Finset.range (n - j), binomProb n p (j + k) := by
          apply Finset.sum_congr rfl
          intro k _
          congr 2
        rw [hfirst]
        have hzero : j + 0 - 1 = j - 1 := by omega
        rw [hzero]
        rw [Finset.sum_range_succ]
        have hjn : j + (n - j) = n := by omega
        rw [hjn]
        ring
      rw [hshift]
      ring

/-- The negative-binomial identity: the `j`-th success occurs by time `n` exactly when
the binomial count is at least `j`. -/
theorem sum_Ico_binomProb_eq_mul_sum (n j : ℕ) (p : ℝ) (hj : 1 ≤ j) :
    (∑ k ∈ Finset.Ico j (n + 1), binomProb n p k) =
      p * (∑ t ∈ Finset.range n, binomProb t p (j - 1)) := by
  induction n with
  | zero =>
      have hempty : Finset.Ico j 1 = ∅ := by
        ext k
        simp [Finset.mem_Ico]
        omega
      rw [hempty, Finset.sum_empty, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ n ih =>
      rw [sum_Ico_binomProb_succ n j p hj, ih, Finset.sum_range_succ]
      ring

/-- The binomial masses sum to one. -/
theorem sum_binomProb (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), binomProb n p k) = 1 := by
  unfold binomProb
  calc
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by ring

/-- $\sum k\,\mathbb P(k)=np$. -/
theorem binom_mean (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * binomProb n p k) = (n : ℝ) * p := by
  unfold binomProb
  cases n with
  | zero => simp
  | succ n =>
      have hchoose : ∀ x : ℕ, (x + 1) * Nat.choose (n + 1) (x + 1) =
          (n + 1) * Nat.choose n x := by
        intro x
        simpa [Nat.mul_comm, Nat.add_comm, Nat.add_assoc] using (Nat.add_one_mul_choose_eq n x).symm
      have hsum : (∑ x ∈ Finset.range (n + 1),
          ((x + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (x + 1) : ℝ) *
            p ^ (x + 1) * (1 - p) ^ (n - x)) =
          (n + 1 : ℝ) * p := by
        calc
          (∑ x ∈ Finset.range (n + 1),
              ((x + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (x + 1) : ℝ) *
                p ^ (x + 1) * (1 - p) ^ (n - x))
              = ∑ x ∈ Finset.range (n + 1), p *
                  (((x + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (x + 1) : ℝ) *
                    p ^ x * (1 - p) ^ (n - x)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    rw [pow_succ']
                    ring
          _ = ∑ x ∈ Finset.range (n + 1), p *
                  (((n + 1 : ℕ) : ℝ) * (Nat.choose n x : ℝ) *
                    p ^ x * (1 - p) ^ (n - x)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    have hc : (((x + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (x + 1) : ℝ)) =
                        (((n + 1 : ℕ) : ℝ) * (Nat.choose n x : ℝ)) := by
                      exact_mod_cast hchoose x
                    rw [hc]
          _ = ∑ x ∈ Finset.range (n + 1), ((n + 1 : ℝ) * p) *
                  ((Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    norm_num
                    ring_nf
          _ = ((n + 1 : ℝ) * p) * (∑ x ∈ Finset.range (n + 1),
                  (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
                    rw [Finset.mul_sum]
          _ = (n + 1 : ℝ) * p := by
                    have hone : (∑ x ∈ Finset.range (n + 1),
                        (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) = 1 := by
                      calc
                        (∑ x ∈ Finset.range (n + 1),
                            (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x))
                            = ∑ x ∈ Finset.range (n + 1), p ^ x * (1 - p) ^ (n - x) *
                                (Nat.choose n x : ℝ) := by
                                apply Finset.sum_congr rfl
                                intro x hx
                                ring
                        _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
                        _ = 1 := by ring
                    rw [hone]
                    ring
      have hreindex : (∑ k ∈ Finset.range (n + 1 + 1), (k : ℝ) *
          ((Nat.choose (n + 1) k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k))) =
          ∑ x ∈ Finset.range (n + 1), ((x + 1 : ℕ) : ℝ) *
            (Nat.choose (n + 1) (x + 1) : ℝ) * p ^ (x + 1) * (1 - p) ^ (n - x) := by
        rw [Finset.sum_range_succ']
        simp
        apply Finset.sum_congr rfl
        intro x hx
        ring
      rw [hreindex]
      norm_num at hsum ⊢
      exact hsum

/-- The factorial second moment: $\sum k(k-1)\mathbb P(k)=n(n-1)p^2$. -/
theorem binom_factorial_second_moment (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), ((k : ℝ) * ((k : ℝ) - 1)) * binomProb n p k) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  unfold binomProb
  rcases n with _ | _ | n
  · simp
  · norm_num [Finset.sum_range_succ]
  · -- n = n+2
    have hchoose : ∀ x : ℕ,
        ((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1) * (Nat.choose (n + 2) (x + 2) : ℝ) =
          (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * (Nat.choose n x : ℝ) := by
      intro x
      have h1 : (x + 2) * (x + 1) * Nat.choose (n + 2) (x + 2) =
          (n + 2) * (n + 1) * Nat.choose n x := by
        calc
          (x + 2) * (x + 1) * Nat.choose (n + 2) (x + 2)
              = (x + 1) * ((x + 2) * Nat.choose (n + 2) (x + 2)) := by ring
          _ = (x + 1) * ((n + 2) * Nat.choose (n + 1) (x + 1)) := by
                  congr 1
                  rw [Nat.mul_comm (x + 2)]
                  rw [← Nat.add_one_mul_choose_eq (n + 1) (x + 1)]
          _ = (n + 2) * ((x + 1) * Nat.choose (n + 1) (x + 1)) := by ring
          _ = (n + 2) * ((n + 1) * Nat.choose n x) := by
                  congr 1
                  rw [Nat.mul_comm (x + 1)]
                  rw [← Nat.add_one_mul_choose_eq n x]
          _ = (n + 2) * (n + 1) * Nat.choose n x := by ring
      have h1' : (↑x + 2) * (↑x + 1) * ↑((n + 2).choose (x + 2)) =
          (↑n + 2) * (↑n + 1) * ↑(n.choose x) := by exact_mod_cast h1
      norm_num
      rw [show (↑x : ℝ) + 2 - 1 = ↑x + 1 by ring]
      rw [show (↑n : ℝ) + 2 - 1 = ↑n + 1 by ring]
      exact_mod_cast h1
    have hsum : (∑ x ∈ Finset.range (n + 1),
        (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) *
          (Nat.choose (n + 2) (x + 2) : ℝ) * p ^ (x + 2) * (1 - p) ^ (n - x)) =
        ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 := by
      calc
        (∑ x ∈ Finset.range (n + 1),
            (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) *
              (Nat.choose (n + 2) (x + 2) : ℝ) * p ^ (x + 2) * (1 - p) ^ (n - x))
            = ∑ x ∈ Finset.range (n + 1), p ^ 2 *
                ((((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) *
                  (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [hchoose x]
                rw [pow_add]
                ring
        _ = p ^ 2 * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) *
              (∑ x ∈ Finset.range (n + 1), (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro x hx
                ring
        _ = p ^ 2 * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) := by
                have hone : (∑ x ∈ Finset.range (n + 1), (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x)) = 1 := by
                  calc
                    (∑ x ∈ Finset.range (n + 1), (Nat.choose n x : ℝ) * p ^ x * (1 - p) ^ (n - x))
                        = ∑ x ∈ Finset.range (n + 1), p ^ x * (1 - p) ^ (n - x) * (Nat.choose n x : ℝ) := by
                            apply Finset.sum_congr rfl
                            intro x hx
                            ring
                    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
                    _ = 1 := by ring
                rw [hone]
                ring
        _ = ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 := by ring
    have hreindex : (∑ k ∈ Finset.range (n + 2 + 1), ((k : ℝ) * ((k : ℝ) - 1)) *
        ((Nat.choose (n + 2) k : ℝ) * p ^ k * (1 - p) ^ (n + 2 - k))) =
        ∑ x ∈ Finset.range (n + 1), (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) *
          (Nat.choose (n + 2) (x + 2) : ℝ) * p ^ (x + 2) * (1 - p) ^ (n - x) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [hreindex]
    exact hsum



/-- The variance: $\sum (k-np)^2\mathbb P(k)=np(1-p)$. -/
theorem binom_variance (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (((k : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k) =
      (n : ℝ) * p * (1 - p) := by
  calc
    (∑ k ∈ Finset.range (n + 1), (((k : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k)
        = ∑ k ∈ Finset.range (n + 1),
            (((k : ℝ) * ((k : ℝ) - 1) + (1 - 2 * (n : ℝ) * p) * (k : ℝ) +
              ((n : ℝ) * p) ^ 2) * binomProb n p k) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
    _ = (∑ k ∈ Finset.range (n + 1), ((k : ℝ) * ((k : ℝ) - 1)) * binomProb n p k) +
          (1 - 2 * (n : ℝ) * p) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * binomProb n p k) +
          (((n : ℝ) * p) ^ 2) * (∑ k ∈ Finset.range (n + 1), binomProb n p k) := by
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hrew : ∀ k : ℕ, (1 - 2 * (n : ℝ) * p) * (k : ℝ) * binomProb n p k =
                (1 - 2 * (n : ℝ) * p) * ((k : ℝ) * binomProb n p k) := by
              intro k
              ring
            simp_rw [hrew]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (1 - 2 * (n : ℝ) * p) * ((n : ℝ) * p) +
          (((n : ℝ) * p) ^ 2) := by
            rw [binom_factorial_second_moment, binom_mean, sum_binomProb]
            ring
    _ = (n : ℝ) * p * (1 - p) := by ring

/-- Finite Chebyshev bound on the lower tail of the binomial distribution. -/
theorem binom_lower_tail_le (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (hm : (m : ℝ) < (n : ℝ) * p) :
    (∑ k ∈ Finset.range m, binomProb n p k) ≤
      ((n : ℝ) * p * (1 - p)) / (((n : ℝ) * p - (m : ℝ)) ^ 2) := by
  have hpos : 0 < ((n : ℝ) * p - (m : ℝ)) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hpoint : ∀ k ∈ Finset.range m,
      (((n : ℝ) * p - (m : ℝ)) ^ 2) * binomProb n p k ≤
        (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k := by
    intro k hk
    have hklt : (k : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
    have hnonneg : 0 ≤ binomProb n p k := by
      unfold binomProb
      positivity
    have habs : ((n : ℝ) * p - (m : ℝ)) ^ 2 ≤ ((n : ℝ) * p - (k : ℝ)) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right habs hnonneg
  have hmn : m ≤ n := by
    have hle : (n : ℝ) * p ≤ (n : ℝ) := mul_le_of_le_one_right (by positivity) hp1
    have hmle : (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hmle
  have hsum_le : (∑ k ∈ Finset.range m,
      (((n : ℝ) * p - (m : ℝ)) ^ 2) * binomProb n p k) ≤
      ∑ k ∈ Finset.range (n + 1), (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k := by
    calc
      (∑ k ∈ Finset.range m, (((n : ℝ) * p - (m : ℝ)) ^ 2) * binomProb n p k)
          ≤ ∑ k ∈ Finset.range m, (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k :=
            Finset.sum_le_sum hpoint
      _ ≤ ∑ k ∈ Finset.range (n + 1), (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              have hklt := Finset.mem_range.mp hk
              exact Finset.mem_range.mpr (by omega)
            · intro k hk hknot
              have hkge : m ≤ k := by
                by_contra hlt
                have hklt : k < m := by omega
                exact hknot (Finset.mem_range.mpr hklt)
              have hkle : k ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
              have hnonneg : 0 ≤ binomProb n p k := by
                unfold binomProb
                positivity
              exact mul_nonneg (sq_nonneg _) hnonneg
  have hvar := binom_variance n p
  have hvar' : (∑ k ∈ Finset.range (n + 1), (((n : ℝ) * p - (k : ℝ)) ^ 2) * binomProb n p k) =
      (n : ℝ) * p * (1 - p) := by
    convert hvar using 1 ; apply Finset.sum_congr rfl ; intro k hk ; ring
  rw [hvar'] at hsum_le
  rw [← Finset.mul_sum] at hsum_le
  exact (le_div_iff₀ hpos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_le)

/-- Finite Chebyshev bound on the upper tail of the binomial distribution. -/
theorem binom_upper_tail_le (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (hm : (n : ℝ) * p < (m : ℝ)) :
    (∑ k ∈ Finset.Ico m (n + 1), binomProb n p k) ≤
      ((n : ℝ) * p * (1 - p)) / (((m : ℝ) - (n : ℝ) * p) ^ 2) := by
  have hpos : 0 < ((m : ℝ) - (n : ℝ) * p) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hpoint : ∀ k ∈ Finset.Ico m (n + 1),
      (((m : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k ≤
        (((k : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k := by
    intro k hk
    have hkge : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hnonneg : 0 ≤ binomProb n p k := by
      unfold binomProb
      positivity
    have habs : ((m : ℝ) - (n : ℝ) * p) ^ 2 ≤ ((k : ℝ) - (n : ℝ) * p) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right habs hnonneg
  have hsum_le : (∑ k ∈ Finset.Ico m (n + 1),
      (((m : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k) ≤
      ∑ k ∈ Finset.range (n + 1), (((k : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k := by
    calc
      (∑ k ∈ Finset.Ico m (n + 1), (((m : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k)
          ≤ ∑ k ∈ Finset.Ico m (n + 1), (((k : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k :=
            Finset.sum_le_sum hpoint
      _ ≤ ∑ k ∈ Finset.range (n + 1), (((k : ℝ) - (n : ℝ) * p) ^ 2) * binomProb n p k := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
            · intro k hk _
              have hnonneg : 0 ≤ binomProb n p k := by
                unfold binomProb
                positivity
              exact mul_nonneg (sq_nonneg _) hnonneg
  rw [binom_variance n p] at hsum_le
  rw [← Finset.mul_sum] at hsum_le
  exact (le_div_iff₀ hpos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_le)

/-- The binomial probability generating function: $\sum_k \mathbb P(k)x^k=(1-p+px)^n$. -/
theorem sum_binomProb_mul_pow (n : ℕ) (p x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), binomProb n p k * x ^ k) = (1 - p + p * x) ^ n := by
  unfold binomProb
  rw [show 1 - p + p * x = p * x + (1 - p) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_pow]
  ring

/-- A quadratic upper bound for the decaying exponential: $e^{-\lambda}\le 1-\lambda+\lambda^2/2$ for
$\lambda\ge 0$. -/
theorem exp_neg_le_one_sub_add_sq_div_two {l : ℝ} (hl : 0 ≤ l) :
    Real.exp (-l) ≤ 1 - l + l ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hl
  have hpos : 0 < 1 + l + l ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  have hexp : 0 < Real.exp l := Real.exp_pos l
  rw [inv_le_comm₀ hexp (by nlinarith [sq_nonneg l, sq_nonneg (l ^ 2)])]
  have : 1 ≤ (1 - l + l ^ 2 / 2) * (1 + l + l ^ 2 / 2) := by
    nlinarith [sq_nonneg (l ^ 2)]
  have hq : 0 < 1 - l + l ^ 2 / 2 := by nlinarith [sq_nonneg (l - 1)]
  calc (1 - l + l ^ 2 / 2)⁻¹ ≤ 1 + l + l ^ 2 / 2 := by
        rw [inv_le_iff_one_le_mul₀ hq]; linarith
    _ ≤ Real.exp l := h1

/-- Chernoff lower-tail bound: for every $\lambda\ge0$ and real threshold `m`,
$\mathbb P(X\le m)\le\exp(\lambda m-np(\lambda-\lambda^2/2))$. -/
theorem binom_lower_tail_chernoff (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m l : ℝ) (hl : 0 ≤ l) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ m), binomProb n p k) ≤
      Real.exp (l * m - (n : ℝ) * p * (l - l ^ 2 / 2)) := by
  have hnn : ∀ k, 0 ≤ binomProb n p k := fun k => by
    unfold binomProb
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hstep : (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ m), binomProb n p k) ≤
      Real.exp (l * m) * ∑ k ∈ Finset.range (n + 1), binomProb n p k * Real.exp (-l) ^ k := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ m),
            Real.exp (l * m) * (binomProb n p k * Real.exp (-l) ^ k) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkm : (k : ℝ) ≤ m := (Finset.mem_filter.mp hk).2
          have hexp : 1 ≤ Real.exp (l * m) * Real.exp (-l) ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
            apply Real.exp_le_exp.2
            nlinarith
          nlinarith [hnn k]
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro k _ _
          have := hnn k
          positivity
  rw [sum_binomProb_mul_pow] at hstep
  have hq : 0 ≤ 1 - p + p * Real.exp (-l) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hb : 1 - p + p * Real.exp (-l) ≤ Real.exp (-(p * (l - l ^ 2 / 2))) := by
    have h2 := exp_neg_le_one_sub_add_sq_div_two hl
    have h3 := Real.add_one_le_exp (-(p * (l - l ^ 2 / 2)))
    nlinarith
  calc _ ≤ _ := hstep
    _ ≤ Real.exp (l * m) * (Real.exp (-(p * (l - l ^ 2 / 2)))) ^ n := by
        gcongr
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

/-- The real mass of mathlib's binomial distribution agrees with `binomProb`. -/
theorem binomProb_eq_binomial_real (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomProb n p k = (ProbabilityTheory.binomial n ⟨p, hp0, hp1⟩).real {k} := by
  rw [ProbabilityTheory.binomial_real_singleton]
  simp [binomProb]

end OffendedVoterModel.Foundations.Probability
