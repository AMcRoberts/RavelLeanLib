import Mathlib
import Foundations.Substitutions.Dynamics.FiniteStrand
import Foundations.Spectral.PerronCoordinate

/-! The exact integer lattice inside the real alphabet-coordinate space. -/

namespace Foundations.Substitutions.Dynamics

open Foundations.WordSubstitution
open Foundations.Spectral
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

def integerLattice (A : Type*) [Fintype A] : AddSubgroup (A → ℝ) where
  carrier := {x | ∀ a, ∃ z : ℤ, x a = z}
  zero_mem' := by
    intro a
    exact ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy a
    rcases hx a with ⟨m, hm⟩
    rcases hy a with ⟨n, hn⟩
    exact ⟨m + n, by rw [Pi.add_apply, hm, hn]; norm_num⟩
  neg_mem' := by
    intro x hx a
    rcases hx a with ⟨m, hm⟩
    exact ⟨-m, by rw [Pi.neg_apply, hm]; norm_num⟩

omit [DecidableEq A] in
@[simp] theorem latticeToReal_mem_integerLattice (x : A → ℤ) :
    (fun a => (x a : ℝ)) ∈ integerLattice A := by
  intro a
  exact ⟨x a, rfl⟩

theorem incidenceApplyReal_mem_integerLattice
    (σ : Substitution A) {x : A → ℝ}
    (hx : x ∈ integerLattice A) :
    incidenceApplyReal σ x ∈ integerLattice A := by
  choose z hz using hx
  intro i
  refine ⟨∑ j, (incidenceMatrix σ i j : ℤ) * z j, ?_⟩
  simp only [incidenceApplyReal]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  rw [hz j]

end Foundations.Substitutions.Dynamics
