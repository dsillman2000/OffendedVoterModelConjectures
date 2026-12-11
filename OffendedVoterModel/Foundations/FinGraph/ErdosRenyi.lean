module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import OffendedVoterModel.Foundations.Probability.PMF
public import OffendedVoterModel.Foundations.Probability.Binomial

open scoped BigOperators ENNReal

public section

namespace OffendedVoterModel.Foundations.FinGraph

/-!
# Erdős–Rényi edge subsets (reusable library layer)

The product measure on subsets of a finite set of possible edges: each element is present independently with probability $p$. The construction is recursive on a list enumerating the elements, so independence lemmas are proved by induction without any measure theory.
-/

/-- The Bernoulli PMF on `Bool`, with mass $p$ at `true`. -/
@[expose] noncomputable def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hp0 (by linarith : 0 ≤ 1 - p)]
    simp)

theorem bernPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernPMF p hp0 hp1 true).toReal = p := by
  simp [bernPMF, ENNReal.toReal_ofReal hp0]

theorem bernPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernPMF, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

/-- The product measure on subsets of the elements of a list. -/
@[expose] noncomputable def erPMFList {α : Type*} [DecidableEq α] (l : List α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Finset α) :=
  match l with
  | [] => PMF.pure ∅
  | a :: t => (bernPMF p hp0 hp1).bind (fun b =>
      if b then (erPMFList t p hp0 hp1).map (insert a) else erPMFList t p hp0 hp1)

/-- The product measure on subsets of a finite set: each element is present independently with probability $p$. -/
@[expose] noncomputable def erPMF {α : Type*} [DecidableEq α] (s : Finset α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Finset α) :=
  erPMFList s.toList p hp0 hp1

/-- Mass of a preimage event under a mapped PMF. -/
theorem massOf_map_filter {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (q : PMF α) (f : α → β) (P : β → Prop) [DecidablePred P] :
    OffendedVoterModel.Foundations.Probability.massOf (q.map f) (Finset.univ.filter P) =
      OffendedVoterModel.Foundations.Probability.massOf q (Finset.univ.filter (fun a => P (f a))) := by
  classical
  rw [← PMF.bind_pure_comp, OffendedVoterModel.Foundations.Probability.massOf_bind]
  unfold OffendedVoterModel.Foundations.Probability.massOf
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P (f a)
  · rw [Finset.sum_eq_single_of_mem (f a) (by simp [h])]
    · simp [h]
    · intro b hb hba
      simp [PMF.pure_apply, hba]
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x hx
      have : x ≠ f a := by
        rintro rfl
        simp at hx
        exact h hx
      simp [PMF.pure_apply, this]

/-- One-step decomposition of event probabilities under the product measure. -/
theorem massOf_erPMFList_cons {α : Type*} [Fintype α] [DecidableEq α] (a : α) (t : List α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset α → Prop) [DecidablePred P] :
    OffendedVoterModel.Foundations.Probability.massOf (erPMFList (a :: t) p hp0 hp1) (Finset.univ.filter P) =
      p * OffendedVoterModel.Foundations.Probability.massOf (erPMFList t p hp0 hp1)
          (Finset.univ.filter (fun E => P (insert a E))) +
        (1 - p) * OffendedVoterModel.Foundations.Probability.massOf (erPMFList t p hp0 hp1)
          (Finset.univ.filter P) := by
  rw [erPMFList, OffendedVoterModel.Foundations.Probability.massOf_bind, Fintype.sum_bool, bernPMF_true,
    bernPMF_false]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [massOf_map_filter]

/-- Every set in the support of the product measure is a subset of the list. -/
theorem subset_of_mem_support_erPMFList {α : Type*} [DecidableEq α] (l : List α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {E : Finset α}
    (hE : E ∈ (erPMFList l p hp0 hp1).support) : E ⊆ l.toFinset := by
  induction l generalizing E with
  | nil =>
      simp only [erPMFList, PMF.support_pure, Set.mem_singleton_iff] at hE
      subst hE
      simp
  | cons a t ih =>
      simp only [erPMFList, PMF.mem_support_bind_iff] at hE
      obtain ⟨b, _, hE⟩ := hE
      cases b
      · simp only [Bool.false_eq_true, ite_false] at hE
        intro x hx
        simp only [List.toFinset_cons, Finset.mem_insert]
        exact Or.inr (ih hE hx)
      · simp only [ite_true, PMF.mem_support_map_iff] at hE
        obtain ⟨T, hT, rfl⟩ := hE
        intro x hx
        simp only [List.toFinset_cons, Finset.mem_insert]
        rcases Finset.mem_insert.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (ih hT h)

/-- Every set in the support of `erPMF s` is a subset of `s`. -/
theorem erPMF_subset_support {α : Type*} [DecidableEq α] (s : Finset α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {E : Finset α}
    (hE : E ∈ (erPMF s p hp0 hp1).support) : E ⊆ s := by
  have := subset_of_mem_support_erPMFList s.toList p hp0 hp1 hE
  simpa using this

/-- Masses of two events agreeing on the support agree. -/
theorem massOf_filter_congr {α : Type*} [Fintype α] (q : PMF α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x ∈ q.support, P x ↔ Q x) :
    OffendedVoterModel.Foundations.Probability.massOf q (Finset.univ.filter P) =
      OffendedVoterModel.Foundations.Probability.massOf q (Finset.univ.filter Q) := by
  unfold OffendedVoterModel.Foundations.Probability.massOf
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ q.support
  · simp only [h x hx]
  · have : q x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [this]

/-- A fixed set of list elements is entirely present with probability $p^{|u|}$. -/
theorem massOf_erPMFList_subset {α : Type*} [Fintype α] [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Finset α)
    (hu : u ⊆ l.toFinset) :
    OffendedVoterModel.Foundations.Probability.massOf (erPMFList l p hp0 hp1)
      (Finset.univ.filter (fun E : Finset α => u ⊆ E)) = p ^ u.card := by
  induction l generalizing u with
  | nil =>
      have : u = ∅ := by simpa using hu
      subst this
      simpa using OffendedVoterModel.Foundations.Probability.massOf_univ (erPMFList [] p hp0 hp1)
  | cons b t ih =>
      have hbt : b ∉ t := (List.nodup_cons.mp hnd).1
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      rw [massOf_erPMFList_cons]
      by_cases hb : b ∈ u
      · have hu' : u.erase b ⊆ t.toFinset := by
          intro x hx
          have hxb := Finset.ne_of_mem_erase hx
          have := hu (Finset.mem_of_mem_erase hx)
          simpa [hxb] using this
        have h1 : OffendedVoterModel.Foundations.Probability.massOf (erPMFList t p hp0 hp1)
            (Finset.univ.filter (fun E : Finset α => u ⊆ insert b E)) = p ^ (u.erase b).card := by
          rw [← ih hnd_t _ hu']
          congr 1
          ext E
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h x hx
            have := h (Finset.mem_of_mem_erase hx)
            simpa [Finset.ne_of_mem_erase hx] using this
          · intro h x hx
            by_cases hxb : x = b
            · simp [hxb]
            · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hxb, hx⟩))
        have h2 : OffendedVoterModel.Foundations.Probability.massOf (erPMFList t p hp0 hp1)
            (Finset.univ.filter (fun E : Finset α => u ⊆ E)) = 0 := by
          unfold OffendedVoterModel.Foundations.Probability.massOf
          apply Finset.sum_eq_zero
          intro E hE
          have hEu : u ⊆ E := by simpa using hE
          by_cases hs : E ∈ (erPMFList t p hp0 hp1).support
          · exfalso
            have := subset_of_mem_support_erPMFList t p hp0 hp1 hs (hEu hb)
            exact hbt (by simpa using this)
          · have h0 : (erPMFList t p hp0 hp1) E = 0 := by simpa [PMF.mem_support_iff] using hs
            simp [h0]
        rw [h1, h2, ← Finset.card_erase_add_one hb, pow_succ]
        ring
      · have hu' : u ⊆ t.toFinset := by
          intro x hx
          have := hu hx
          have hxb : x ≠ b := fun h => hb (h ▸ hx)
          simpa [hxb] using this
        have h1 : Finset.univ.filter (fun E : Finset α => u ⊆ insert b E) =
            Finset.univ.filter (fun E : Finset α => u ⊆ E) := by
          ext E
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h x hx
            have hxb : x ≠ b := fun h => hb (h ▸ hx)
            simpa [hxb] using h hx
          · intro h x hx
            exact Finset.mem_insert_of_mem (h hx)
        rw [h1, ih hnd_t _ hu']
        ring

/-- A fixed element is present with probability $p$. -/
theorem erPMF_mem_mass {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a : α} (ha : a ∈ s) :
    OffendedVoterModel.Foundations.Probability.massOf (erPMF s p hp0 hp1)
      (Finset.univ.filter (fun E : Finset α => a ∈ E)) = p := by
  have := massOf_erPMFList_subset s.toList (Finset.nodup_toList s) p hp0 hp1 {a}
    (by simpa using ha)
  rw [Finset.card_singleton, pow_one] at this
  have e : Finset.univ.filter (fun E : Finset α => a ∈ E) =
      Finset.univ.filter (fun E : Finset α => {a} ⊆ E) := by
    ext E
    simp
  rw [e]
  exact this

/-- Two distinct fixed elements are both present with probability $p^2$. -/
theorem erPMF_two_mem_mass {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) :
    OffendedVoterModel.Foundations.Probability.massOf (erPMF s p hp0 hp1)
      (Finset.univ.filter (fun E : Finset α => a ∈ E ∧ b ∈ E)) = p ^ 2 := by
  have := massOf_erPMFList_subset s.toList (Finset.nodup_toList s) p hp0 hp1 {a, b}
    (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa using ha
        · simpa [Finset.mem_singleton.mp hx] using hb)
  rw [Finset.card_pair hab] at this
  have e : Finset.univ.filter (fun E : Finset α => a ∈ E ∧ b ∈ E) =
      Finset.univ.filter (fun E : Finset α => {a, b} ⊆ E) := by
    ext E
    simp [Finset.insert_subset_iff]
  rw [e]
  exact this

/-- The number of present elements of `t ⊆ l` has the binomial distribution. -/
theorem massOf_erPMFList_card_filter {α : Type*} [Fintype α] [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : Finset α)
    (ht : t ⊆ l.toFinset) (k : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (erPMFList l p hp0 hp1)
      (Finset.univ.filter (fun E : Finset α => (E.filter (· ∈ t)).card = k)) =
        OffendedVoterModel.Foundations.Probability.binomProb t.card p k := by
  induction l generalizing t k with
  | nil =>
      have : t = ∅ := by simpa using ht
      subst this
      rw [massOf_filter_congr _ _ (fun E : Finset α => 0 = k) (by
        intro E _
        simp)]
      by_cases hk : k = 0
      · subst hk
        simpa [OffendedVoterModel.Foundations.Probability.binomProb] using
          OffendedVoterModel.Foundations.Probability.massOf_univ (erPMFList ([] : List α) p hp0 hp1)
      · have : (Finset.univ.filter (fun _ : Finset α => 0 = k)) = ∅ := by
          ext E
          simp [Ne.symm hk]
        rw [this]
        simp [OffendedVoterModel.Foundations.Probability.massOf, OffendedVoterModel.Foundations.Probability.binomProb, 
          Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  | cons b r ih =>
      have hbr : b ∉ r := (List.nodup_cons.mp hnd).1
      have hnd_r : r.Nodup := (List.nodup_cons.mp hnd).2
      rw [massOf_erPMFList_cons]
      by_cases hb : b ∈ t
      · have ht' : t.erase b ⊆ r.toFinset := by
          intro x hx
          have hxb := Finset.ne_of_mem_erase hx
          have := ht (Finset.mem_of_mem_erase hx)
          simpa [hxb] using this
        have hcard : t.card = (t.erase b).card + 1 := (Finset.card_erase_add_one hb).symm
        have hsupp : ∀ E ∈ (erPMFList r p hp0 hp1).support, b ∉ E := by
          intro E hE hbE
          exact hbr (by simpa using subset_of_mem_support_erPMFList r p hp0 hp1 hE hbE)
        have hfilt : ∀ E ∈ (erPMFList r p hp0 hp1).support,
            E.filter (· ∈ t) = E.filter (· ∈ t.erase b) := by
          intro E hE
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hx, hxt⟩
            exact ⟨hx, fun h => hsupp E hE (h ▸ hx), hxt⟩
          · rintro ⟨hx, _, hxt⟩
            exact ⟨hx, hxt⟩
        have h2 : OffendedVoterModel.Foundations.Probability.massOf (erPMFList r p hp0 hp1)
            (Finset.univ.filter (fun E : Finset α => (E.filter (· ∈ t)).card = k)) =
            OffendedVoterModel.Foundations.Probability.binomProb (t.erase b).card p k := by
          rw [← ih hnd_r (t.erase b) ht' k]
          apply massOf_filter_congr
          intro E hE
          rw [hfilt E hE]
        cases k with
        | zero =>
            have h1 : OffendedVoterModel.Foundations.Probability.massOf (erPMFList r p hp0 hp1)
                (Finset.univ.filter (fun E : Finset α =>
                  ((insert b E).filter (· ∈ t)).card = 0)) = 0 := by
              unfold OffendedVoterModel.Foundations.Probability.massOf
              apply Finset.sum_eq_zero
              intro E hE
              have : ((insert b E).filter (· ∈ t)).card = 0 := by simpa using hE
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
              exact absurd hb (this (Finset.mem_insert_self b E))
            rw [h1, h2, hcard]
            simp [OffendedVoterModel.Foundations.Probability.binomProb]
            ring
        | succ k =>
            have h1 : OffendedVoterModel.Foundations.Probability.massOf (erPMFList r p hp0 hp1)
                (Finset.univ.filter (fun E : Finset α =>
                  ((insert b E).filter (· ∈ t)).card = k + 1)) =
                OffendedVoterModel.Foundations.Probability.binomProb (t.erase b).card p k := by
              rw [← ih hnd_r (t.erase b) ht' k]
              apply massOf_filter_congr
              intro E hE
              rw [Finset.filter_insert]
              simp only [hb, ite_true]
              rw [Finset.card_insert_of_notMem
                (fun h => hsupp E hE (Finset.mem_filter.mp h).1), hfilt E hE]
              omega
            have h2' : OffendedVoterModel.Foundations.Probability.massOf (erPMFList r p hp0 hp1)
                (Finset.univ.filter (fun E : Finset α => (E.filter (· ∈ t)).card = k + 1)) =
                OffendedVoterModel.Foundations.Probability.binomProb (t.erase b).card p (k + 1) := h2
            rw [h1, h2', hcard, OffendedVoterModel.Foundations.Probability.binomProb_succ_succ]
      · have ht' : t ⊆ r.toFinset := by
          intro x hx
          have hxb : x ≠ b := fun h => hb (h ▸ hx)
          simpa [hxb] using ht hx
        have h1 : Finset.univ.filter
            (fun E : Finset α => ((insert b E).filter (· ∈ t)).card = k) =
            Finset.univ.filter (fun E : Finset α => (E.filter (· ∈ t)).card = k) := by
          ext E
          simp [Finset.filter_insert, hb]
        rw [h1, ih hnd_r t ht' k]
        ring

/-- The number of present elements of `t ⊆ s` has the binomial distribution. -/
theorem erPMF_card_filter_mass {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : Finset α} (ht : t ⊆ s) (k : ℕ) :
    OffendedVoterModel.Foundations.Probability.massOf (erPMF s p hp0 hp1)
      (Finset.univ.filter (fun E : Finset α => (E.filter (· ∈ t)).card = k)) =
        OffendedVoterModel.Foundations.Probability.binomProb t.card p k :=
  massOf_erPMFList_card_filter s.toList (Finset.nodup_toList s) p hp0 hp1 t (by simpa using ht) k

/-- Union bound for finite masses. -/
theorem massOf_exists_le {α β : Type*} [Fintype α] (q : PMF α) (I : Finset β)
    (P : β → α → Prop) [∀ i a, Decidable (P i a)] [DecidablePred fun a => ∃ i ∈ I, P i a] :
    OffendedVoterModel.Foundations.Probability.massOf q (Finset.univ.filter (fun a => ∃ i ∈ I, P i a)) ≤
      ∑ i ∈ I, OffendedVoterModel.Foundations.Probability.massOf q (Finset.univ.filter (P i)) := by
  unfold OffendedVoterModel.Foundations.Probability.massOf
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  split_ifs with h
  · obtain ⟨i, hi, hP⟩ := h
    have := Finset.single_le_sum (f := fun j => if P j a then (q a).toReal else 0)
      (fun j _ => by split_ifs <;> simp) hi
    simpa [hP] using this
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp)

/-- Every incidence count `|E ∩ inc v|` is at least `m` simultaneously with probability at least
`1 - |ι| exp(λ m - n p (λ - λ²/2))`, when each `inc v ⊆ s` has `n` elements. -/
theorem erPMF_min_incidence_ge {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (s : Finset α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (inc : ι → Finset α)
    (hinc : ∀ v, inc v ⊆ s) (n : ℕ) (hn : ∀ v, (inc v).card = n) (m l : ℝ) (hl : 0 ≤ l) :
    1 - (Fintype.card ι : ℝ) * Real.exp (l * m - (n : ℝ) * p * (l - l ^ 2 / 2)) ≤
      OffendedVoterModel.Foundations.Probability.massOf (erPMF s p hp0 hp1)
        (Finset.univ.filter (fun E : Finset α => ∀ v : ι, m ≤ ((E.filter (· ∈ inc v)).card : ℝ))) := by
  classical
  set q := erPMF s p hp0 hp1
  have hcompl := OffendedVoterModel.Foundations.Probability.massOf_add_compl q
    (fun E : Finset α => ∀ v : ι, m ≤ ((E.filter (· ∈ inc v)).card : ℝ))
  have hbadv : ∀ v : ι, OffendedVoterModel.Foundations.Probability.massOf q
      (Finset.univ.filter (fun E : Finset α => ((E.filter (· ∈ inc v)).card : ℝ) < m)) ≤
        Real.exp (l * m - (n : ℝ) * p * (l - l ^ 2 / 2)) := by
    intro v
    set K := (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ m)
    have h1 : OffendedVoterModel.Foundations.Probability.massOf q
        (Finset.univ.filter (fun E : Finset α => ((E.filter (· ∈ inc v)).card : ℝ) < m)) ≤
        OffendedVoterModel.Foundations.Probability.massOf q
          (Finset.univ.filter (fun E : Finset α => ∃ k ∈ K, (E.filter (· ∈ inc v)).card = k)) := by
      apply OffendedVoterModel.Foundations.Probability.massOf_le_massOf
      intro E hE
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
      refine ⟨_, ?_, rfl⟩
      simp only [K, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hE.le⟩
      have : (E.filter (· ∈ inc v)).card ≤ (inc v).card :=
        Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
      have := hn v
      omega
    refine h1.trans ((massOf_exists_le q K _).trans ?_)
    have : ∀ k ∈ K, OffendedVoterModel.Foundations.Probability.massOf q
        (Finset.univ.filter (fun E : Finset α => (E.filter (· ∈ inc v)).card = k)) =
          OffendedVoterModel.Foundations.Probability.binomProb n p k := by
      intro k _
      rw [erPMF_card_filter_mass s p hp0 hp1 (hinc v) k, hn v]
    rw [Finset.sum_congr rfl this]
    exact OffendedVoterModel.Foundations.Probability.binom_lower_tail_chernoff n p hp0 hp1 m l hl
  have hunion := massOf_exists_le q (Finset.univ : Finset ι)
    (fun v (E : Finset α) => ((E.filter (· ∈ inc v)).card : ℝ) < m)
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset ι)) => hbadv v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hnot : (Finset.univ.filter (fun E : Finset α =>
      ¬ ∀ v : ι, m ≤ ((E.filter (· ∈ inc v)).card : ℝ))) =
      Finset.univ.filter (fun E : Finset α => ∃ v ∈ (Finset.univ : Finset ι),
        ((E.filter (· ∈ inc v)).card : ℝ) < m) := by
    ext E
    simp
  rw [hnot] at hcompl
  linarith

end OffendedVoterModel.Foundations.FinGraph
