import Mathlib
import Foundations.Substitutions.Dynamics.OriginalHistoryMemory

/-! A beta-localized state which is periodic modulo an invariant integer
lattice already belongs to that lattice. This uses neither det=±1 nor an
inverse on the lattice. It removes denominators created by localization;
it does not assert zero displacement or coincidence. -/
namespace Foundations.Substitutions.Dynamics.LocalizedPeriodicLattice

variable {G : Type*} [AddCommGroup G] [Module ℤ G]

theorem pow_mem (f : G →ₗ[ℤ] G) (L : Submodule ℤ G)
    (invariant : ∀ x ∈ L, f x ∈ L) (n : ℕ) {x : G} (member : x ∈ L) :
    (f^n) x ∈ L := by
  induction n with
  | zero => simpa using member
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact invariant _ ih

theorem periodic_mod_multiple (f : G →ₗ[ℤ] G) (L : Submodule ℤ G)
    (invariant : ∀ x ∈ L, f x ∈ L) (x : G) (period : ℕ)
    (periodic : (f^period) x-x ∈ L) (n : ℕ) : (f^(period*n)) x-x ∈ L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,Module.End.mul_apply]
    have equal : (f^(period*n)) ((f^period) x)-x=
        (f^(period*n)) ((f^period) x-x)+((f^(period*n)) x-x) := by
      rw [map_sub]
      abel
    rw [equal]
    exact L.add_mem (pow_mem f L invariant _ periodic) ih

/-- Nilpotent localization and positive periodicity have trivial
intersection in the quotient, uniformly at unit and nonunit beta. -/
theorem mem_of_localized_periodic (f : G →ₗ[ℤ] G) (L : Submodule ℤ G)
    (invariant : ∀ x ∈ L, f x ∈ L) (x : G)
    (localized : ∃ k : ℕ, (f^k) x ∈ L)
    (period : ℕ) (positive : 0<period) (periodic : (f^period) x-x ∈ L) : x ∈ L := by
  obtain ⟨k,hk⟩ := localized
  have bound : k≤period*k := by nlinarith
  have final : (f^(period*k)) x ∈ L := by
    have equal : period*k=(period*k-k)+k := (Nat.sub_add_cancel bound).symm
    rw [equal,pow_add,Module.End.mul_apply]
    exact pow_mem f L invariant _ hk
  have difference := periodic_mod_multiple f L invariant x period periodic k
  have member := L.sub_mem final difference
  convert member using 1 <;> abel

/-- Integer forcing gives the required periodic congruence. The state
itself need not be integral before the argument. -/
theorem run_error_mem (f : G →ₗ[ℤ] G) (L : Submodule ℤ G)
    (invariant : ∀ x ∈ L, f x ∈ L) (digits : List G)
    (integral : ∀ d ∈ digits, d ∈ L) (x : G) :
    OriginalHistoryMemory.run f id digits x-(f^digits.length) x ∈ L := by
  have zero_run : OriginalHistoryMemory.run f id digits 0 ∈ L := by
    induction digits with
    | nil => simp [OriginalHistoryMemory.run]
    | cons d digits ih =>
      have rest : ∀ e ∈ digits, e ∈ L := fun e he => integral e (by simp [he])
      have relation := OriginalHistoryMemory.run_difference f id digits d 0
      have same : ((f : G → G)^[digits.length]) d=(f^digits.length) d := by
        simp only [Module.End.pow_apply]
      rw [sub_zero,same] at relation
      have base := ih rest
      change OriginalHistoryMemory.run f id digits (f 0+d) ∈ L
      rw [map_zero,zero_add,sub_eq_iff_eq_add.mp relation]
      exact L.add_mem (pow_mem f L invariant _ (integral d (by simp))) base
  have relation := OriginalHistoryMemory.run_difference f id digits x 0
  have same : ((f : G → G)^[digits.length]) x=(f^digits.length) x := by
    simp only [Module.End.pow_apply]
  rw [sub_zero,same] at relation
  have equal : OriginalHistoryMemory.run f id digits x-(f^digits.length) x=
      OriginalHistoryMemory.run f id digits 0 := by
    rw [← relation]
    abel
  rwa [equal]

end Foundations.Substitutions.Dynamics.LocalizedPeriodicLattice
