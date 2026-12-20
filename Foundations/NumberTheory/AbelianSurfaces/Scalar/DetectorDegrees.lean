/- Ravel Project, various models
Invert all the fixed-point counts, not just the degree-one count.
The integer variable is the residue degree of a local Euler factor. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DetectorPole
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector
open Finset
open scoped Classical
noncomputable section

theorem invert_counts (c : ℕ → ℤ)
    (cancel : ∀ k > 0, ∑ d ∈ k.divisors, c d = 0) :
    ∀ k > 0, c k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro pos
    have e := cancel k pos
    rw [← Nat.cons_self_properDivisors pos.ne',sum_cons] at e
    have zero : ∑ d ∈ k.properDivisors, c d = 0 := by
      apply sum_eq_zero
      intro d hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
      exact ih d lt (Nat.pos_of_dvd_of_pos dv pos)
    rwa [zero,add_zero] at e

variable {G : Type} [Group G] [Fintype G]

def points (H : Subgroup G) (g : G) (d : ℕ) : ℕ :=
  (univ.filter (fun a : G ⧸ H => Function.minimalPeriod (g • ·) a = d)).card

theorem fixed_divisors (H : Subgroup G) (g : G) (k : ℕ) (pos : 0 < k) :
    fixed H (g^k) = ∑ d ∈ k.divisors, points H g d := by
  let period := fun a : G ⧸ H => Function.minimalPeriod (g • ·) a
  have eq (a : G ⧸ H) : (if g^k • a = a then 1 else 0 : ℕ) =
      ∑ d ∈ k.divisors, if period a = d then 1 else 0 := by
    rw [Finset.sum_ite_eq]
    simp only [Nat.mem_divisors,period,MulAction.pow_smul_eq_iff_minimalPeriod_dvd]
    split_ifs <;> first | rfl | omega
  have e := Finset.sum_congr (s₁ := univ) rfl (fun a _ => eq a)
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_boole,Nat.cast_id] at e
  exact e

theorem points_cancel (x g : G) (miss : ∀ k : ℕ, ¬IsConj (g^k) x) :
    ∀ d > 0, ∑ T ∈ cuts x, weight T * (points (meet T) g d : ℤ) = 0 := by
  apply invert_counts
  intro k pos
  rw [Finset.sum_comm]
  have eq := cancellation x g miss k
  simp_rw [fixed_divisors _ _ k pos,Nat.cast_sum,Finset.mul_sum] at eq
  exact eq

/-- At a place with the indicated cycle decomposition, the local degree
counts cancel integrally. This permits arbitrary residue degree and
arbitrary multiplicity of equal Euler factors. -/
theorem degree_cancel (x g : G) (miss : ∀ k : ℕ, ¬IsConj (g^k) x)
    (number : Subgroup G → ℕ → ℕ)
    (count : ∀ H k, 0 < k → fixed H (g^k) =
      ∑ d ∈ k.divisors, d * number H d) :
    ∀ d > 0, ∑ T ∈ cuts x, weight T * (number (meet T) d : ℤ) = 0 := by
  let c := fun d : ℕ => ∑ T ∈ cuts x, weight T * ((d:ℤ) * number (meet T) d)
  have z : ∀ d > 0, c d = 0 := by
    apply invert_counts
    intro k pos
    unfold c
    rw [Finset.sum_comm]
    have eq := cancellation x g miss k
    simp_rw [count _ k pos,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum] at eq
    exact eq
  intro d hd
  apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 by positivity)
  rw [mul_zero,Finset.mul_sum]
  refine (Finset.sum_congr rfl ?_).trans (z d hd)
  intro i _
  ring

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector
