import Mathlib
import Foundations.Dynamics.FirstEntry

/-!
# Generic recurrence and word arithmetic

Generic recurrence, finite-word Parikh arithmetic, and rational-weight
identities.  This layer is independent of any particular paper or
substitution.
-/

namespace Foundations

open MeasureTheory



/-! ## Measure-preserving recurrence -/

section RecurrenceFirstEntry

variable {Ω : Type*} [MeasurableSpace Ω]

/-- In a finite measure-preserving system, almost every point of a null-measurable
set has a strictly positive return time to that set.  This is a direct kernel
bridge from Mathlib's Poincaré recurrence theorem to the source argument's return-time
language. -/
theorem measurePreserving_ae_exists_positive_return
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Ω} {s : Set Ω}
    (hf : MeasurePreserving f μ μ) (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ n : ℕ, 0 < n ∧ f^[n] x ∈ s := by
  have hrec := hf.conservative.ae_mem_imp_frequently_image_mem hs
  filter_upwards [hrec] with x hx
  intro hxs
  have hfreq := hx hxs
  have hboth := hfreq.and_eventually Nat.eventually_pos
  rcases hboth.exists with ⟨n, hnmem, hnpos⟩
  exact ⟨n, hnpos, hnmem⟩

/-- Reindex positive return times by `k ↦ k+1`. -/
def PositiveReturnSet (f : Ω → Ω) (s : Set Ω) (k : ℕ) : Set Ω :=
  {x | f^[k + 1] x ∈ s}

/-- Poincaré recurrence therefore gives a unique first *positive* return index for
almost every point initially in the return set.  No renewal asymptotics are used. -/
theorem measurePreserving_ae_exists_unique_firstPositiveReturn
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Ω} {s : Set Ω}
    [DecidablePred (fun z : Ω => z ∈ s)]
    (hf : MeasurePreserving f μ μ) (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s → ∃! k, x ∈ FirstEntry (PositiveReturnSet f s) k := by
  filter_upwards [measurePreserving_ae_exists_positive_return hf hs] with x hx
  intro hxs
  rcases hx hxs with ⟨n, hnpos, hnmem⟩
  cases n with
  | zero => omega
  | succ k =>
      have hhit : ∃ j, x ∈ PositiveReturnSet f s j := by
        refine ⟨k, ?_⟩
        simpa [PositiveReturnSet, Nat.succ_eq_add_one] using hnmem
      letI : DecidablePred (fun j => x ∈ PositiveReturnSet f s j) := fun j => by
        change Decidable (f^[j + 1] x ∈ s)
        exact inferInstance
      rcases exists_firstEntry hhit with ⟨j, hj⟩
      refine ⟨j, hj, ?_⟩
      intro i hi
      exact firstEntry_unique hi hj

end RecurrenceFirstEntry

/-! ## 4. Closed elementary prefix-comparison lemmas -/

section PrefixArithmetic

variable {d : Type*}

/-- Coordinatewise nonnegative integer differences cannot have a positive
weighted sum equal to zero when at least one coordinate is positive and every
weight is positive.  This is the elementary sign step used after comparable
prefixes have been obtained. -/
theorem positive_weighted_sum_of_nonzero
    [Fintype d] [DecidableEq d]
    (w : d → ℝ) (z : d → ℕ)
    (hw : ∀ i, 0 < w i)
    (hz : ∃ i, 0 < z i) :
    0 < ∑ i, (z i : ℝ) * w i := by
  rcases hz with ⟨i, hi⟩
  have hterm : 0 < (z i : ℝ) * w i :=
    mul_pos (by exact_mod_cast hi) (hw i)
  have hle : (z i : ℝ) * w i ≤ ∑ j, (z j : ℝ) * w j := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun j => (z j : ℝ) * w j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg (z j)) (le_of_lt (hw j)))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le hterm hle

/-- Hence such a weighted Parikh difference cannot vanish. -/
theorem positive_weighted_sum_ne_zero
    [Fintype d] [DecidableEq d]
    (w : d → ℝ) (z : d → ℕ)
    (hw : ∀ i, 0 < w i)
    (hz : ∃ i, 0 < z i) :
    (∑ i, (z i : ℝ) * w i) ≠ 0 := by
  exact ne_of_gt (positive_weighted_sum_of_nonzero w z hw hz)

/-- With strictly positive weights, a nonnegative integer vector has weighted
sum zero exactly when every coordinate is zero. -/
theorem positive_weighted_sum_eq_zero_iff
    [Fintype d] [DecidableEq d]
    (w : d → ℝ) (z : d → ℕ)
    (hw : ∀ i, 0 < w i) :
    (∑ i, (z i : ℝ) * w i) = 0 ↔ ∀ i, z i = 0 := by
  constructor
  · intro hsum i
    by_contra hzi
    have hpos : 0 < z i := Nat.pos_of_ne_zero hzi
    have htotal : 0 < ∑ j, (z j : ℝ) * w j :=
      positive_weighted_sum_of_nonzero w z hw ⟨i, hpos⟩
    linarith
  · intro hz
    simp [hz]

end PrefixArithmetic

/-! ## 5. Concrete finite-word / Parikh layer -/

section FiniteWords

variable {α : Type*} [DecidableEq α]

/-- Parikh vector of a finite word. -/
def parikh (w : List α) : α → ℕ := fun a => w.count a

@[simp] theorem parikh_nil (a : α) : parikh ([] : List α) a = 0 := by
  simp [parikh]

@[simp] theorem parikh_append (u v : List α) (a : α) :
    parikh (u ++ v) a = parikh u a + parikh v a := by
  simp [parikh]

theorem sum_parikh_eq_length [Fintype α] (w : List α) :
    ∑ a, parikh w a = w.length := by
  induction w with
  | nil => simp [parikh]
  | cons x xs ih =>
      simpa [parikh, List.count_cons, Finset.sum_add_distrib] using
        congrArg Nat.succ ih

/-- A positive letter weight induces the Perron-style scalar functional on words. -/
def weightedParikh [Fintype α] (weight : α → ℝ) (w : List α) : ℝ :=
  ∑ a, (parikh w a : ℝ) * weight a

@[simp] theorem weightedParikh_nil [Fintype α] (weight : α → ℝ) :
    weightedParikh weight ([] : List α) = 0 := by
  simp [weightedParikh]

/-- Weighted Parikh evaluation is additive under concatenation. -/
theorem weightedParikh_append [Fintype α] (weight : α → ℝ) (u v : List α) :
    weightedParikh weight (u ++ v) = weightedParikh weight u + weightedParikh weight v := by
  simp [weightedParikh, parikh, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem weightedParikh_pos_of_nonempty [Fintype α]
    (weight : α → ℝ) (w : List α)
    (hweight : ∀ a, 0 < weight a) (hw : w ≠ []) :
    0 < weightedParikh weight w := by
  cases w with
  | nil => contradiction
  | cons a w =>
      unfold weightedParikh
      have hterm : 0 < (parikh (a :: w) a : ℝ) * weight a := by
        rw [show parikh (a :: w) a = parikh w a + 1 by
          simp [parikh, List.count_cons, beq_iff_eq]]
        have hc : (0 : ℝ) < ((parikh w a + 1 : ℕ) : ℝ) := by positivity
        exact mul_pos hc (hweight a)
      have hle : (parikh (a :: w) a : ℝ) * weight a ≤
          ∑ b, (parikh (a :: w) b : ℝ) * weight b := by
        exact Finset.single_le_sum (s := Finset.univ)
          (f := fun b => (parikh (a :: w) b : ℝ) * weight b)
          (fun b _ => mul_nonneg (Nat.cast_nonneg _) (hweight b).le)
          (Finset.mem_univ a)
      exact lt_of_lt_of_le hterm hle

theorem weightedParikh_lt_of_prefix [Fintype α]
    (weight : α → ℝ) (u v : List α)
    (hweight : ∀ a, 0 < weight a) (huv : u <+: v) (hne : u ≠ v) :
    weightedParikh weight u < weightedParikh weight v := by
  have ht := List.prefix_append_drop huv
  let t := List.drop u.length v
  have ht' : v = u ++ t := by simpa [t] using ht
  have htne : t ≠ [] := by
    intro hnil
    apply hne
    simpa [ht', hnil]
  rw [ht', weightedParikh_append]
  have hpos := weightedParikh_pos_of_nonempty weight t hweight htne
  linarith

/-! The same Parikh functional before applying a real embedding.  This is
the algebraic-integer carrier used by the product-formula route. -/

def weightedParikhRing {R : Type*} [Semiring R] [Fintype α]
    (weight : α → R) (w : List α) : R :=
  ∑ a, (parikh w a : R) * weight a

theorem weightedParikhRing_append {R : Type*} [Semiring R] [Fintype α]
    (weight : α → R) (u v : List α) :
    weightedParikhRing weight (u ++ v) =
      weightedParikhRing weight u + weightedParikhRing weight v := by
  simp [weightedParikhRing, parikh, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]

theorem weightedParikhRing_sub {R : Type*} [Ring R] [Fintype α]
    (weight : α → R) (u v : List α) :
    weightedParikhRing weight u - weightedParikhRing weight v =
      ∑ a, ((parikh u a : R) - (parikh v a : R)) * weight a := by
  unfold weightedParikhRing
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  exact (sub_mul (parikh u a : R) (parikh v a : R) (weight a)).symm

theorem map_weightedParikhRing
    {R S : Type*} [Semiring R] [Semiring S] [Fintype α]
    (φ : R →+* S) (weight : α → R) (w : List α) :
    φ (weightedParikhRing weight w) =
      weightedParikhRing (fun a => φ (weight a)) w := by
  unfold weightedParikhRing
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_mul, map_natCast]

end FiniteWords
end Foundations
