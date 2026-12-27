import Foundations.Substitutions.Dynamics.OrderedResidueSupport
import Foundations.Substitutions.Dynamics.PisotPrimitive

/-! Contracted coordinates of prefix counts.

`H` is a contracted coordinate of original prefix counts: `H (M D) = lam * H D`.
Its directional height is additive, inflation multiplies it by `lam^k`, and a long
window of a concatenation contains a whole block. -/

namespace PisotSpec.OrderedShiftTurns

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport

variable {n : ℕ}

theorem take_flatMap_split {A C : Type*} (f : A → List C) (w : List A) (i : ℕ) :
    ∃ q : ℕ, ∃ t : List C, (w.flatMap f).take i = (w.take q).flatMap f ++ t ∧
      (t = [] ∨ ∃ a j, j ≤ (f a).length ∧ t = (f a).take j) := by
  induction w generalizing i with
  | nil => exact ⟨0,[],by simp,Or.inl rfl⟩
  | cons x w ih =>
    by_cases h : i ≤ (f x).length
    · refine ⟨0,(f x).take i,?_,Or.inr ⟨x,i,h,rfl⟩⟩
      simp [List.take_append_of_le_length h]
    · obtain ⟨q,t,eq,ht⟩ := ih (i-(f x).length)
      refine ⟨q+1,t,?_,ht⟩
      rw [List.flatMap_cons, List.take_append, List.take_of_length_le (by omega), eq]
      simp

section Source

variable (sigma : Subst n) (H : (Fin n → ℤ) →+ ℂ) (lam : ℂ)

theorem inflate_pow (eig : ∀ D, H (sigma.mat *ᵥ D) = lam * H D) (k : ℕ) (D : Fin n → ℤ) :
    H ((sigma.mat ^ k) *ᵥ D) = lam^k * H D := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, eig, ih, pow_succ']; ring

/-- Reading of a cut in direction `w`. -/
def height (w : ℂ) (D : Fin n → ℤ) : ℝ := (w * H D).re

theorem height_le (w : ℂ) (D : Fin n → ℤ) : |height H w D| ≤ ‖w‖*‖H D‖ := by
  rw [← norm_mul]; exact Complex.abs_re_le_norm _

theorem height_add (w : ℂ) (D E : Fin n → ℤ) :
    height H w (D+E) = height H w D + height H w E := by
  simp [height, mul_add]

end Source

/-- A long enough window of a concatenation contains a whole block. -/
theorem window_contains_block {A C : Type*} (g : A → List C) (V : List A) (c i : ℕ)
    (pos : 0 < c) (cap : ∀ a, (g a).length ≤ c) (fits : i+2*c ≤ (V.flatMap g).length) :
    ∃ q, ∃ hq : q < V.length, i ≤ ((V.take q).flatMap g).length ∧
      ((V.take q).flatMap g).length + (g V[q]).length ≤ i+2*c := by
  classical
  have ex : ∃ q, i ≤ ((V.take q).flatMap g).length :=
    ⟨V.length, by rw [List.take_length]; omega⟩
  let q := Nat.find ex
  have hi : i ≤ ((V.take q).flatMap g).length := Nat.find_spec ex
  have short : ((V.take q).flatMap g).length ≤ i+c := by
    rcases Nat.eq_zero_or_pos q with z | z
    · rw [z]; simp
    · have before := Nat.find_min ex (Nat.sub_lt z Nat.one_pos)
      rw [not_le] at before
      by_cases hl : q-1 < V.length
      · have e : V.take q = V.take (q-1) ++ [V[q-1]] := by
          conv_lhs => rw [show q = q-1+1 by omega]
          rw [List.take_succ_eq_append_getElem hl]
        rw [e, List.flatMap_append, List.length_append, List.flatMap_singleton]
        have := cap V[q-1]
        change ((V.take (q-1)).flatMap g).length < i at before
        omega
      · have e : V.take q = V.take (q-1) := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [e]
        change ((V.take (q-1)).flatMap g).length < i at before
        omega
  have hq : q < V.length := by
    by_contra h
    rw [List.take_of_length_le (by omega)] at short
    omega
  exact ⟨q,hq,hi,by have := cap V[q]; omega⟩

end PisotSpec.OrderedShiftTurns
