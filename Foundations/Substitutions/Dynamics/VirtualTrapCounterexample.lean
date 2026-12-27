import Foundations.Substitutions.Dynamics.AlignedExclusion
import Foundations.Substitutions.Dynamics.SeamReduction

/-!
# Virtual traps: the unrestricted targets are false

`TrapRelation` (`AlignedExclusion.lean`) and `SeamHolding` (`SeamReduction.lean`) quantify over every finite
child-closed non-coincident overlap set, with arbitrary real offsets. For an invertible Pisot substitution
an offset outside the lattice of lengths can never reach a coincidence (its class modulo the lattice is
multiplied by the unit-like factor `β`), so such *virtual traps* exist and carry no length relation and no seam.

Smallest instance: `σ = a ↦ aa` (one letter, `β = 2`, `ℓ = 1`), which is `InvertiblePisot`; the four overlaps
`(a, a, ±1/3)`, `(a, a, ±2/3)` form a closed, non-coincident, seamless set. Hence

* `not_trapRelation_doubling`, `not_seamHolding_doubling`;
* `trapRelation_for_all_invertiblePisot_false`: the hypothesis of `pisotConjectureTrap_of_trapRelation` is false.

The owned forms (`TrapRelationOwned`, traps descending from a real overlap, whose offsets are lattice lengths)
are unaffected: they are the correct targets. (Fibonacci, computed exactly: the descendants of `(0, 0, 1/2)`
form a 22-state seamless virtual trap with every jump functional eventually periodic and nonzero.)
-/

namespace PisotSpec

open Subst Polynomial

/-- The doubling substitution `a ↦ aa`. -/
def doubling : Subst 1 := ⟨fun _ => [0, 0]⟩

/-- Four overlaps with offsets `±1/3`, `±2/3`. -/
noncomputable def virt : Finset (Overlap 1) := {(0, 0, 1/3), (0, 0, 2/3), (0, 0, -1/3), (0, 0, -2/3)}

theorem doubling_mat : doubling.mat = fun _ _ => 2 := by
  funext a b; fin_cases a; fin_cases b; simp [mat, doubling]

theorem doubling_lengthVec : doubling.LengthVec 2 (fun _ => 1) := by
  refine ⟨fun _ => one_pos, fun b => ?_⟩
  rw [doubling_mat]; simp

theorem doubling_invertiblePisot : doubling.InvertiblePisot := by
  have hM : doubling.mat = Matrix.of (fun _ _ => (2 : ℤ)) := by rw [doubling_mat]; rfl
  have hcp : doubling.mat.charpoly = X - C 2 := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, hM]; simp
  refine ⟨?_, 2, ?_⟩
  · rw [Matrix.det_unique, hM]; simp
  · rw [hcp]
    refine ⟨monic_X_sub_C 2, by norm_num, ?_, ?_⟩
    · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have e1 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      have e2 : (Int.castRingHom ℂ) 2 = (2 : ℂ) := by simp
      rw [e1, e2]
      exact rootMultiplicity_X_sub_C_self
    · intro z hz hne
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, roots_X_sub_C, Multiset.mem_singleton] at hz
      exact absurd (by rw [hz]; simp) hne

theorem pos_doubling (k : ℕ) (hk : k < 2) :
    pos (fun _ : Fin 1 => (1 : ℝ)) (doubling.img 0) k = k := by
  interval_cases k <;> simp [pos, doubling]

theorem virt_mem (u : ℝ) : ((0 : Fin 1), (0 : Fin 1), u) ∈ virt ↔ u = 1/3 ∨ u = 2/3 ∨ u = -1/3 ∨ u = -2/3 := by
  simp [virt]

theorem virt_closed : ∀ o ∈ virt, ∀ c, doubling.IsChild 2 (fun _ => 1) o c → c ∈ virt := by
  intro o ho c ⟨j, k, hj, hk, hc, hov⟩
  have hj2 : j < 2 := by simpa [doubling] using hj
  have hk2 : k < 2 := by simpa [doubling] using hk
  obtain ⟨x, y, u⟩ := o
  have hx : x = 0 := Subsingleton.elim _ _
  have hy : y = 0 := Subsingleton.elim _ _
  subst hx hy
  obtain ⟨cx, cy, cu⟩ := c
  have hcx : cx = 0 := Subsingleton.elim _ _
  have hcy : cy = 0 := Subsingleton.elim _ _
  subst hcx hcy
  simp only [Prod.mk.injEq] at hc
  obtain ⟨-, -, hcu⟩ := hc
  rw [pos_doubling k hk2, pos_doubling j hj2] at hcu
  obtain ⟨h1, h2⟩ := hov
  simp only at h1 h2
  rw [virt_mem] at ho ⊢
  interval_cases j <;> interval_cases k <;> rcases ho with h | h | h | h <;> subst h <;>
    (simp only [Nat.cast_zero, Nat.cast_one] at hcu; subst hcu
     first | (norm_num at h1; done) | (norm_num at h2; done) | norm_num)

theorem virt_nc : ∀ o ∈ virt, IsOverlap (fun _ : Fin 1 => (1 : ℝ)) o ∧ ¬ coincident o := by
  intro o ho
  simp only [virt, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with h | h | h | h <;> subst h <;>
    exact ⟨⟨by norm_num, by norm_num⟩, fun ⟨_, h0⟩ => by norm_num at h0⟩

theorem virt_nonempty : virt.Nonempty := ⟨((0 : Fin 1), (0 : Fin 1), (1/3 : ℝ)), by simp [virt]⟩

/-- **The unrestricted trap relation fails** for the irreducible Pisot substitution `a ↦ aa`. -/
theorem not_trapRelation_doubling : ¬ doubling.TrapRelation := by
  intro h
  obtain ⟨c, hc0, -, hsum⟩ := h (by norm_num) doubling_lengthVec virt virt_nc virt_closed virt_nonempty
  apply hc0
  funext a
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  simpa using hsum

/-- **The unrestricted seam statement fails** for `a ↦ aa`. -/
theorem not_seamHolding_doubling : ¬ doubling.SeamHolding 2 (fun _ => 1) := by
  intro h
  obtain ⟨x, y, hxy⟩ := h virt virt_nonempty virt_nc virt_closed
  have hx : x = 0 := Subsingleton.elim _ _
  have hy : y = 0 := Subsingleton.elim _ _
  subst hx hy
  simp only [sub_self] at hxy
  rcases hxy with h0 | h0 <;> simp [virt] at h0 <;> norm_num at h0

/-- **The hypothesis of `pisotConjectureTrap_of_trapRelation` is false.** -/
theorem trapRelation_for_all_invertiblePisot_false :
    ¬ ∀ (n : ℕ) (σ : Subst n), σ.InvertiblePisot → σ.TrapRelation :=
  fun h => not_trapRelation_doubling (h 1 doubling doubling_invertiblePisot)

end PisotSpec
