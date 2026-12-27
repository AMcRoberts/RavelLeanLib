import Foundations.Substitutions.Dynamics.NormGapPacking

/-! Pairing two return-placed sheets by tile count.

Each sheet has exactly one cut at each level. The paired difference has total
zero and changes by `e_b - e_a` at each level. Any integer letter count of it
moves by at most one and turns in every long window, so it vanishes. Two
letters then force a seam, for units and nonunits. -/

namespace PisotSpec.LevelBalance

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking

variable {n : ℕ}

/-- A path of steps at most one that is nonpositive somewhere and nonnegative
somewhere passes through zero. -/
theorem passes_zero (g : ℕ → ℤ) (L : ℕ) (step : ∀ s, s < L → |g (s+1) - g s| ≤ 1)
    (x y : ℕ) (hx : x ≤ L) (hy : y ≤ L) (low : g x ≤ 0) (high : 0 ≤ g y) :
    ∃ s, s ≤ L ∧ g s = 0 := by
  have up (g : ℕ → ℤ) (step : ∀ s, s < L → |g (s+1) - g s| ≤ 1) (x : ℕ) (low : g x ≤ 0) :
      ∀ d, x+d ≤ L → 0 ≤ g (x+d) → ∃ s, s ≤ L ∧ g s = 0 := by
    intro d
    induction d with
    | zero => intro h p; exact ⟨x,h,le_antisymm low p⟩
    | succ d ih =>
      intro h p
      by_cases c : 0 ≤ g (x+d)
      · exact ih (by omega) c
      · have := abs_le.mp (step (x+d) (by omega))
        exact ⟨x+d+1,h,by have : 0 ≤ g (x+d+1) := p; omega⟩
  rcases le_total x y with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact up g step x low d hy high
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨s,hs,e⟩ := up (fun s => -g s) (fun s hs => by
      have := step s hs; rw [abs_le] at this ⊢; constructor <;> omega) y
      (by simpa using high) d hx (by simpa using low)
    exact ⟨s,hs,by simpa using e⟩

theorem cut_succ (W : List (Fin n)) (i : ℕ) (h : i < W.length) :
    cut W (i+1) = cut W i + Pi.single W[i] 1 := by
  unfold cut
  rw [List.take_succ_eq_append_getElem h, ab_append, ab_cons, ab_nil, add_zero]

theorem row_single (q : Fin n → ℤ) (x : Fin n) : ∑ a, q a * (Pi.single x (1:ℤ) : Fin n → ℤ) a = q x := by
  classical
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ h; simp [h]
  · simp

theorem row_add (q D E : Fin n → ℤ) : ∑ a, q a * (D+E) a = ∑ a, q a * D a + ∑ a, q a * E a := by
  simp [mul_add, Finset.sum_add_distrib]

theorem row_sub (q D E : Fin n → ℤ) : ∑ a, q a * (D-E) a = ∑ a, q a * D a - ∑ a, q a * E a := by
  simp [mul_sub, Finset.sum_sub_distrib]

theorem total_cut (W : List (Fin n)) (i : ℕ) (h : i ≤ W.length) :
    ∑ a, (1 : Fin n → ℤ) a * cut W i a = i := by
  induction i with
  | zero => simp [cut, ab_nil]
  | succ i ih =>
    rw [cut_succ W i h, row_add, ih (by omega), row_single]
    simp

set_option maxHeartbeats 2000000 in
/-- Exact evolution between two levels of the same path: the change is the
difference of two literal words of equal length read from the same source. -/
theorem block_evolution (W : List (Fin n)) (A : Fin n → ℤ) (i j d : ℕ) :
    (cut W (j+d) + A - cut W (i+d)) =
      (cut W j + A - cut W i) + (ab ((W.drop j).take d) - ab ((W.drop i).take d)) := by
  have e (i : ℕ) : cut W (i+d) = cut W i + ab ((W.drop i).take d) := by
    unfold cut
    rw [List.take_add, ab_append]
  rw [e, e]
  abel

/-- Between two zeros of a subset count, the two return blocks have the same
length and the same subset count, so the slice path keeps rank `n-2`. -/
theorem slice_block (W : List (Fin n)) (A q : Fin n → ℤ) (i j d : ℕ)
    (zero : ∑ x, q x * (cut W j + A - cut W i) x = 0)
    (zero' : ∑ x, q x * (cut W (j+d) + A - cut W (i+d)) x = 0) :
    ∑ x, q x * ab ((W.drop j).take d) x = ∑ x, q x * ab ((W.drop i).take d) x := by
  rw [block_evolution, row_add, zero, row_sub] at zero'
  omega

end PisotSpec.LevelBalance
