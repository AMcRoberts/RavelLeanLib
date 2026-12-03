import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.Stirling
import Foundations.Substitutions.Dynamics.TrapCharge

/-!
# Blind local overlap descriptions

The input is the cut order of two subdivided intervals, before selecting a
source matrix or its characteristic polynomial. Indices are occurrence indices;
different occurrences are retained even when their labels will be identified.

For two binary images the complete positive-overlap list has exactly nine
possible index masks. This is a local description theorem, NOT a count of NC
substitutions. Global source consistency, recurrence and actual return witnesses
are additional constraints on assemblies of these descriptions.
-/

namespace PisotSpec.BlindOverlapGrammar

/-- Bits 0,1,2,3 record (0,0),(0,1),(1,0),(1,1), respectively. -/
noncomputable def binaryMask (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) : ℕ :=
  (if x₀ < y₁ ∧ y₀ < x₁ then 1 else 0) +
  (if x₀ < y₂ ∧ y₁ < x₁ then 2 else 0) +
  (if x₁ < y₁ ∧ y₀ < x₂ then 4 else 0) +
  (if x₁ < y₂ ∧ y₁ < x₂ then 8 else 0)

def binaryMasks : List ℕ := [2,4,3,5,10,12,9,11,13]

/-- Exhaustiveness for actual intervals: neither a missing child nor an extra
child can be hidden in the description. No algebraic hypothesis is used. -/
theorem binaryMask_mem (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ)
    (hx₀ : x₀ < x₁) (hx₁ : x₁ < x₂)
    (hy₀ : y₀ < y₁) (hy₁ : y₁ < y₂)
    (hover₀ : x₀ < y₂) (hover₁ : y₀ < x₂) :
    binaryMask x₀ x₁ x₂ y₀ y₁ y₂ ∈ binaryMasks := by
  classical
  unfold binaryMask
  split_ifs <;> norm_num [binaryMasks]
  all_goals try simp only [not_and_or, not_lt] at *
  all_goals aesop (add unsafe tactic (by linarith))

theorem binaryMasks_nodup : binaryMasks.Nodup := by decide

theorem binaryMasks_length : binaryMasks.length = 9 := by decide

/-- Apply the blind grammar to actual substitution-word prefix positions.
The displacement remains a separate parameter; it is not a global return. -/
theorem binary_words_mem {n : ℕ} (ℓ : Fin n → ℝ)
    (positive : ∀ a, 0 < ℓ a) (u v : List (Fin n))
    (hu : u.length = 2) (hv : v.length = 2) (d : ℝ)
    (leftOverlap : 0 < d + Subst.len ℓ v)
    (rightOverlap : d < Subst.len ℓ u) :
    binaryMask 0 (Subst.pos ℓ u 1) (Subst.len ℓ u)
      d (d + Subst.pos ℓ v 1) (d + Subst.len ℓ v) ∈ binaryMasks := by
  have u₀ := Subst.pos_strictMono ℓ positive u (i := 0) (j := 1)
    (by omega) (by omega)
  have u₁ := Subst.pos_strictMono ℓ positive u (i := 1) (j := u.length)
    (by omega) (by omega)
  have v₀ := Subst.pos_strictMono ℓ positive v (i := 0) (j := 1)
    (by omega) (by omega)
  have v₁ := Subst.pos_strictMono ℓ positive v (i := 1) (j := v.length)
    (by omega) (by omega)
  simp only [Subst.pos_zero, Subst.pos_length] at u₀ u₁ v₀ v₁
  exact binaryMask_mem _ _ _ _ _ _ u₀ u₁ (by linarith) (by linarith)
    leftOverlap rightOverlap

/-- A sweep crosses a plus cut, a minus cut, or a common cut. -/
inductive CutMove where
  | plus | minus | both
  deriving DecidableEq, Repr

/-- Number of cut-order words consuming exactly `a` plus and `b` minus cuts.
The three last-move cases are disjoint and exhaustive. -/
def cutWords : ℕ → ℕ → List (List CutMove)
  | 0, 0 => [[]]
  | a+1, 0 => (cutWords a 0).map (CutMove.plus :: ·)
  | 0, b+1 => (cutWords 0 b).map (CutMove.minus :: ·)
  | a+1, b+1 =>
      (cutWords a (b+1)).map (CutMove.plus :: ·) ++
      (cutWords (a+1) b).map (CutMove.minus :: ·) ++
      (cutWords a b).map (CutMove.both :: ·)

def cutCount (a b : ℕ) : ℕ := (cutWords a b).length

theorem cutCount_succ (a b : ℕ) :
    cutCount (a+1) (b+1) =
      cutCount a (b+1) + cutCount (a+1) b + cutCount a b := by
  simp [cutCount, cutWords, Nat.add_assoc]

/-- Complete overlap traces must begin on one parent's initial tile and end on
one parent's final tile. Arbitrary subpaths would overcount the local grammar. -/
def completeTraceCount (r s : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, ∑ k ∈ Finset.range s,
    if j = 0 ∨ k = 0 then
      ∑ a ∈ Finset.range (r-j), ∑ b ∈ Finset.range (s-k),
        if j+a+1 = r ∨ k+b+1 = s then cutCount a b else 0
    else 0

theorem completeTraceCount_binary : completeTraceCount 2 2 = 9 := by
  norm_num [completeTraceCount, Finset.sum_range_succ, cutCount, cutWords]

/-- The exact support-growth rule for adjoining a role before any new equality
constraints are imposed. `a` is a signed equality-component signature. -/
theorem free_role_growth (r n : ℕ) (a : ℕ → ℤ) :
    (∑ c ∈ Finset.range (r+1), a c * (Nat.stirlingSecond (c+1) (n+1) : ℤ)) =
      (n+1 : ℤ) * (∑ c ∈ Finset.range (r+1),
        a c * (Nat.stirlingSecond c (n+1) : ℤ)) +
      ∑ c ∈ Finset.range (r+1), a c * (Nat.stirlingSecond c n : ℤ) := by
  simp only [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  ring

/-- Grouping discoveries by any canonical key preserves their exact total
multiplicity. Events have distinct IDs; the weight may aggregate several
discoveries with the same recorded origin. -/
theorem discovery_multiplicity_conserved {Event Key : Type*}
    [DecidableEq Key] (events : Finset Event) (key : Event → Key) (weight : Event → ℕ) :
    (∑ k ∈ events.image key, ∑ e ∈ events.filter (fun e => key e = k), weight e) =
      ∑ e ∈ events, weight e := by
  exact Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem key he) weight

end PisotSpec.BlindOverlapGrammar
