import Mathlib

/-! Prefix occurrences generated from unordered field-length demands.
A simultaneous occurrence on the same letter image has exact path
compatibility in the prefix-count lattice. -/

namespace PisotSpec.BlindPrefixDemands

open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A]

def counts (w : List A) : A → ℕ := fun a => w.count a

structure Occurrence (A : Type*) where
  before : A → ℕ
  letter : A

def Occurrence.after (e : Occurrence A) : A → ℕ :=
  e.before + Pi.single e.letter 1

omit [Fintype A] in
theorem counts_append (u v : List A) : counts (u ++ v) = counts u + counts v := by
  ext a
  simp [counts]

omit [Fintype A] in
theorem counts_single (a : A) : counts [a] = Pi.single a 1 := by
  ext b
  by_cases h : a = b
  · subst b
    simp [counts]
  · simp [counts, h, Ne.symm h]

private theorem counts_surjective : Function.Surjective (counts (A := A)) := by
  intro c
  let ms : Multiset A := ∑ a : A, Multiset.replicate (c a) a
  refine ⟨ms.toList, ?_⟩
  ext a
  rw [counts, ← Multiset.coe_count, Multiset.coe_toList]
  simp [ms, Multiset.count_sum', Multiset.count_replicate]

/-- One occurrence is feasible exactly when its ending prefix fits the
total demand. The decomposition constructs an actual realization. -/
theorem occurrence_iff {m : A → ℕ} (e : Occurrence A) :
    (∃ p q : List A, counts p = e.before ∧ counts (p ++ [e.letter] ++ q) = m) ↔
      e.after ≤ m := by
  constructor
  · rintro ⟨p,q,hp,hm⟩
    rw [counts_append,counts_append,counts_single,hp,← Occurrence.after] at hm
    rw [← hm]
    exact fun a => Nat.le_add_right _ _
  · intro h
    obtain ⟨p,hp⟩ := counts_surjective e.before
    obtain ⟨q,hq⟩ := counts_surjective (m - e.after)
    refine ⟨p,q,hp,?_⟩
    rw [counts_append,counts_append,hp,counts_single,← Occurrence.after,hq]
    ext a
    exact Nat.add_sub_of_le (h a)

/-- Two prescribed occurrences in the same as-yet unordered image can
appear in the indicated strict order exactly when their prefix counts
form a chain of disjoint edges inside the demand box. -/
theorem ordered_occurrences_iff {m : A → ℕ} (e f : Occurrence A) :
    (∃ p r q : List A, counts p = e.before ∧
      counts (p ++ [e.letter] ++ r) = f.before ∧
      counts (p ++ [e.letter] ++ r ++ [f.letter] ++ q) = m) ↔
      e.after ≤ f.before ∧ f.after ≤ m := by
  constructor
  · rintro ⟨p,r,q,hp,hr,hq⟩
    rw [counts_append,counts_append,counts_single,hp,← Occurrence.after] at hr
    rw [counts_append,counts_append,counts_single,
      show counts (p ++ [e.letter] ++ r) = f.before from by
        rw [counts_append,counts_append,counts_single,hp,← Occurrence.after,hr],
      ← Occurrence.after] at hq
    constructor
    · rw [← hr]
      exact fun a => Nat.le_add_right _ _
    · rw [← hq]
      exact fun a => Nat.le_add_right _ _
  · rintro ⟨between, last⟩
    obtain ⟨p,hp⟩ := counts_surjective e.before
    obtain ⟨r,hr⟩ := counts_surjective (f.before - e.after)
    obtain ⟨q,hq⟩ := counts_surjective (m - f.after)
    have split : counts (p ++ [e.letter] ++ r) = f.before := by
      rw [counts_append,counts_append,hp,counts_single,← Occurrence.after,hr]
      ext a
      exact Nat.add_sub_of_le (between a)
    refine ⟨p,r,q,hp,split,?_⟩
    rw [counts_append,counts_append,split,counts_single,← Occurrence.after,hq]
    ext a
    exact Nat.add_sub_of_le (last a)

/-- Ordered selection of required occurrence edges on one shared image path. -/
inductive Marks : (A → ℕ) → List A → List (Occurrence A) → Prop where
  | nil (c : A → ℕ) : Marks c [] []
  | skip {c w es} (a : A) : Marks (c + Pi.single a 1) w es → Marks c (a :: w) es
  | take {c w es} (a : A) : Marks (c + Pi.single a 1) w es →
      Marks c (a :: w) (⟨c,a⟩ :: es)

def chainFits (m : A → ℕ) (c : A → ℕ) : List (Occurrence A) → Prop
  | [] => c ≤ m
  | e :: es => c ≤ e.before ∧ chainFits m e.after es

omit [Fintype A] in
private theorem counts_cons (a : A) (w : List A) :
    counts (a :: w) = Pi.single a 1 + counts w := by
  rw [show a :: w = [a] ++ w from rfl, counts_append, counts_single]

omit [Fintype A] in
private theorem chainFits_mono {m c d : A → ℕ} (h : c ≤ d) {es : List (Occurrence A)}
    (fit : chainFits m d es) : chainFits m c es := by
  cases es with
  | nil => exact h.trans fit
  | cons e es => exact ⟨h.trans fit.1,fit.2⟩

omit [Fintype A] in
private theorem marks_fit {c : A → ℕ} {w : List A} {es : List (Occurrence A)}
    (marked : Marks c w es) : chainFits (c + counts w) c es := by
  induction marked with
  | nil c => simp [chainFits]
  | @skip c w es a _ ih =>
    rw [counts_cons, ← add_assoc]
    exact chainFits_mono (fun b => Nat.le_add_right _ _) ih
  | @take c w es a _ ih =>
    rw [counts_cons, ← add_assoc]
    exact ⟨le_rfl, ih⟩

omit [Fintype A] in
private theorem marks_skip_prefix {c : A → ℕ} (u : List A) {w : List A}
    {es : List (Occurrence A)} (marked : Marks (c + counts u) w es) :
    Marks c (u ++ w) es := by
  induction u generalizing c with
  | nil =>
    have empty : counts ([] : List A) = 0 := rfl
    rw [empty, add_zero] at marked
    exact marked
  | cons a u ih =>
    rw [counts_cons, ← add_assoc] at marked
    exact .skip a (ih marked)

/-- All prescribed indexed edges of a single parent are jointly
realizable iff the resulting prefix chain fits the unordered demand.
This gives an exact simultaneous test for any finite collection of
constraints on one image without enumerating that parent's words. -/
theorem simultaneous_occurrences_iff (m c : A → ℕ) (es : List (Occurrence A)) :
    (∃ w : List A, c + counts w = m ∧ Marks c w es) ↔ chainFits m c es := by
  refine ⟨?_,?_⟩
  · rintro ⟨w,rfl,marked⟩
    exact marks_fit marked
  · induction es generalizing c with
    | nil =>
      intro h
      obtain ⟨u,hu⟩ := counts_surjective (m-c)
      have sum : c + counts u = m := by
        rw [hu]
        ext a
        exact Nat.add_sub_of_le (h a)
      refine ⟨u,sum,?_⟩
      simpa using marks_skip_prefix (c := c) (w := []) u (.nil _)
    | cons e es ih =>
      rintro ⟨pre,rest⟩
      obtain ⟨u,hu⟩ := counts_surjective (e.before-c)
      have sum : c + counts u = e.before := by
        rw [hu]
        ext a
        exact Nat.add_sub_of_le (pre a)
      obtain ⟨w,hw,marked⟩ := ih e.after rest
      refine ⟨u ++ e.letter :: w, ?_, ?_⟩
      · rw [counts_append,counts_cons,← add_assoc,sum,← add_assoc,← Occurrence.after,hw]
      · apply marks_skip_prefix
        rw [sum]
        cases e
        exact .take _ marked

/-- The possible common cuts for two translated copies of one unordered
parent demand. The alternatives are a shared occurrence, a minus
occurrence earlier on the path, and a plus occurrence earlier on it. -/
def SharedCut (m : A → ℕ) (d : A → ℤ) (a b : A) : Prop :=
  ∃ e f : Occurrence A, e.letter = a ∧ f.letter = b ∧
    (fun i => (e.before i : ℤ)) = d + (fun i => (f.before i : ℤ)) ∧
    ((e = f ∧ e.after ≤ m) ∨ (e.after ≤ f.before ∧ f.after ≤ m) ∨
      (f.after ≤ e.before ∧ e.after ≤ m))

omit [Fintype A] in
/-- For two copies of the same parent, an aligned pair of indexed
occurrences exists in some common ordering exactly under one of
these coordinatewise tests on the unordered demand. -/
theorem sharedCut_iff (m : A → ℕ) (d : A → ℤ) (a b : A) :
    SharedCut m d a b ↔
      (d = 0 ∧ a = b ∧ Pi.single a 1 ≤ m) ∨
      (∃ v : A → ℕ, d = (fun i => (v i : ℤ)) ∧
        Pi.single b 1 ≤ v ∧ v + Pi.single a 1 ≤ m) ∨
      (∃ v : A → ℕ, d = (fun i => -(v i : ℤ)) ∧
        Pi.single a 1 ≤ v ∧ v + Pi.single b 1 ≤ m) := by
  have earlier (c e : Occurrence A) (fits : c.after ≤ e.before ∧ e.after ≤ m) :
      ∃ v : A → ℕ, Pi.single c.letter 1 ≤ v ∧ v + Pi.single e.letter 1 ≤ m ∧
        ∀ i, (e.before i : ℤ) = (c.before i : ℤ) + (v i : ℤ) := by
    let v := e.before - c.before
    refine ⟨v, ?_, ?_, ?_⟩
    · intro i
      have h := fits.1 i
      change c.before i + (Pi.single c.letter 1 : A → ℕ) i ≤ e.before i at h
      change (Pi.single c.letter 1 : A → ℕ) i ≤ e.before i - c.before i
      omega
    · intro i
      have h := fits.2 i
      change e.before i + (Pi.single e.letter 1 : A → ℕ) i ≤ m i at h
      change e.before i - c.before i + (Pi.single e.letter 1 : A → ℕ) i ≤ m i
      omega
    · intro i
      have h := fits.1 i
      change c.before i + (Pi.single c.letter 1 : A → ℕ) i ≤ e.before i at h
      change (e.before i : ℤ) = (c.before i : ℤ) + ((e.before i - c.before i : ℕ) : ℤ)
      omega
  constructor
  · rintro ⟨e,f,he,hf,position,same | plusFirst | minusFirst⟩
    · obtain ⟨rfl,fit⟩ := same
      left
      refine ⟨?_,he.symm.trans hf,?_⟩
      · funext i
        have eq := congrFun position i
        change (e.before i : ℤ) = d i + (e.before i : ℤ) at eq
        change d i = 0
        omega
      · rw [← he]
        exact fun i => le_trans (Nat.le_add_left _ _) (fit i)
    · obtain ⟨v,hv,full,rel⟩ := earlier e f plusFirst
      right; right
      refine ⟨v,?_,he ▸ hv,hf ▸ full⟩
      funext i
      have eq := congrFun position i
      change (e.before i : ℤ) = d i + (f.before i : ℤ) at eq
      linarith [rel i]
    · obtain ⟨v,hv,full,rel⟩ := earlier f e minusFirst
      right; left
      refine ⟨v,?_,hf ▸ hv,he ▸ full⟩
      funext i
      have eq := congrFun position i
      change (e.before i : ℤ) = d i + (f.before i : ℤ) at eq
      linarith [rel i]
  · rintro (⟨rfl,rfl,hm⟩ | ⟨v,rfl,hv,hm⟩ | ⟨v,rfl,hv,hm⟩)
    · refine ⟨⟨0,a⟩,⟨0,a⟩,rfl,rfl,by simp,Or.inl ⟨rfl,?_⟩⟩
      simpa [Occurrence.after] using hm
    · refine ⟨⟨v,a⟩,⟨0,b⟩,rfl,rfl,by funext i; simp,Or.inr (Or.inr ⟨?_,hm⟩)⟩
      simpa [Occurrence.after] using hv
    · refine ⟨⟨0,a⟩,⟨v,b⟩,rfl,rfl,?_,Or.inr (Or.inl ⟨?_,hm⟩)⟩
      · funext i
        simp
      · simpa [Occurrence.after] using hv

omit [Fintype A] in
/-- Mixed-sign offsets exclude every aligned same-parent child,
independently of the ordering. -/
theorem not_sharedCut_of_mixed_sign (m : A → ℕ) (d : A → ℤ) (a b : A)
    (positive : ∃ i, 0 < d i) (negative : ∃ i, d i < 0) : ¬ SharedCut m d a b := by
  obtain ⟨i,hi⟩ := positive
  obtain ⟨j,hj⟩ := negative
  rw [sharedCut_iff]
  rintro (⟨rfl,_,_⟩ | ⟨v,rfl,_,_⟩ | ⟨v,rfl,_,_⟩)
  · simp at hi
  · change (v j : ℤ) < 0 at hj
    omega
  · change 0 < -(v i : ℤ) at hi
    omega

omit [Fintype A] in
/-- Nonzero same-parent cut entrants are controlled exactly by proper
positive subvectors in the post-inflation lattice. This test takes the
demand vector and lattice as input, with all image orders free. -/
theorem sharedCut_lattice_iff (m : A → ℕ) (L : AddSubgroup (A → ℤ)) :
    (∃ d ∈ L, d ≠ 0 ∧ ∃ a b, SharedCut m d a b) ↔
    ∃ v : A → ℕ, (fun i => (v i : ℤ)) ∈ L ∧ v ≠ 0 ∧ v ≤ m ∧ v ≠ m := by
  have nonzero_of_step (v : A → ℕ) (i : A) (h : Pi.single i 1 ≤ v) : v ≠ 0 := by
    intro eq
    have x := h i
    simp [eq] at x
  have proper_of_step (v : A → ℕ) (i : A) (h : v + Pi.single i 1 ≤ m) :
      v ≤ m ∧ v ≠ m := by
    refine ⟨fun j => le_trans (Nat.le_add_right _ _) (h j), ?_⟩
    intro eq
    have x := h i
    simp [eq] at x
  constructor
  · rintro ⟨d,hd,nonzero,a,b,cut⟩
    rcases (sharedCut_iff m d a b).mp cut with h | ⟨v,rfl,first,last⟩ | ⟨v,rfl,first,last⟩
    · exact (nonzero h.1).elim
    · exact ⟨v,hd,nonzero_of_step v b first,proper_of_step v a last⟩
    · have member : -(fun i => -(v i : ℤ)) ∈ L := L.neg_mem hd
      refine ⟨v, ?_,nonzero_of_step v a first,proper_of_step v b last⟩
      convert member using 1
      funext i
      exact (neg_neg _).symm
  · rintro ⟨v,hv,nonzero,leq,proper⟩
    classical
    have exFirst : ∃ b, 0 < v b := by
      by_contra! h
      exact nonzero (funext fun i => Nat.eq_zero_of_le_zero (h i))
    have exLast : ∃ a, v a < m a := by
      by_contra! h
      exact proper (funext fun i => (leq i).antisymm (h i))
    obtain ⟨b,hb⟩ := exFirst
    obtain ⟨a,ha⟩ := exLast
    let d : A → ℤ := fun i => v i
    have hd : d ≠ 0 := by
      intro eq
      have atB := congrFun eq b
      change (v b : ℤ) = 0 at atB
      omega
    refine ⟨d,hv,hd,a,b,(sharedCut_iff m d a b).2 (Or.inr (Or.inl ⟨v,rfl,?_,?_⟩))⟩
    · intro i
      by_cases h : i = b
      · subst i
        simpa using (Nat.succ_le_of_lt hb)
      · simp [Pi.single_eq_of_ne h]
    · intro i
      by_cases h : i = a
      · subst i
        simpa using ha
      · simpa [Pi.single_eq_of_ne h] using leq i

variable {K : Type*} [Field K]

def length (ell : A → K) (c : A → ℤ) : K :=
  ∑ a, ell a * (c a : K)

omit [DecidableEq A] in
/-- For a faithful field-length ray, each parent has at most one
unordered inflation demand. This requires no division by the expansion
in the length lattice, so applies to nonunit inflation. -/
theorem demand_unique (ell : A → K) (faithful : Function.Injective (length ell))
    (beta : K) (a : A) (m n : A → ℕ)
    (hm : length ell (fun b => (m b : ℤ)) = beta * ell a)
    (hn : length ell (fun b => (n b : ℤ)) = beta * ell a) : m = n := by
  have same := faithful (hm.trans hn.symm)
  funext b
  exact_mod_cast congrFun same b

omit [DecidableEq A] in
/-- If the inflated parent displacement is represented by the integral
vector d, alignment of the two prefix cuts is a coordinatewise difference
condition. The two occurrence choices can be constrained afterwards by
the shared prefix path. -/
theorem cuts_align_iff (ell : A → K) (faithful : Function.Injective (length ell))
    (d : A → ℤ) (e f : Occurrence A) :
    length ell (fun a => (e.before a : ℤ)) =
      length ell d + length ell (fun a => (f.before a : ℤ)) ↔
      (fun a => (e.before a : ℤ)) = d + fun a => (f.before a : ℤ) := by
  have additive : ∀ u v : A → ℤ, length ell (u + v) = length ell u + length ell v := by
    intro u v
    simp [length, mul_add, Finset.sum_add_distrib]
  rw [← additive, faithful.eq_iff]

end PisotSpec.BlindPrefixDemands
