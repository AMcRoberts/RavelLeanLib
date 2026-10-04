import Mathlib
import Foundations.Substitutions.Dynamics.FiniteStrand

/-! Bi-infinite substitution strands and non-erasing letter dynamics. -/

namespace Foundations.Substitutions.Dynamics

open Foundations.WordSubstitution

variable {A : Type*} [Fintype A] [DecidableEq A]

@[ext] structure BiInfinitePointedStrand (A : Type*) [DecidableEq A] where
  vertex : ℤ → StrandLattice A
  label : ℤ → A
  step : ∀ n : ℤ, vertex (n + 1) - vertex n = basisVector (label n)

/-- Ambient lattice translation of a pointed strand. -/
def BiInfinitePointedStrand.translate
    (x : StrandLattice A) (γ : BiInfinitePointedStrand A) :
    BiInfinitePointedStrand A where
  vertex n := x + γ.vertex n
  label := γ.label
  step n := by
    funext a
    have h := congrFun (γ.step n) a
    simpa using h

/-- Integer re-pointing: move the parameter origin to the old vertex `k`,
and translate that vertex back to the lattice origin. -/
def BiInfinitePointedStrand.repoint
    (k : ℤ) (γ : BiInfinitePointedStrand A) :
    BiInfinitePointedStrand A where
  vertex n := γ.vertex (n + k) - γ.vertex k
  label n := γ.label (n + k)
  step n := by
    funext a
    have h := congrFun (γ.step (n + k)) a
    simpa [add_assoc, add_left_comm, add_comm] using h

omit [Fintype A] in
@[simp] theorem BiInfinitePointedStrand.repoint_vertex_zero
    (k : ℤ) (γ : BiInfinitePointedStrand A) :
    (γ.repoint k).vertex 0 = 0 := by
  funext a
  simp [BiInfinitePointedStrand.repoint]

omit [Fintype A] in
@[simp] theorem BiInfinitePointedStrand.repoint_label
    (k n : ℤ) (γ : BiInfinitePointedStrand A) :
    (γ.repoint k).label n = γ.label (n + k) := rfl

/-! =========================================================================
§3. ConstructorSemanticCertificate-letter dynamics and periodic words
========================================================================= -/

/-- Non-erasing is the exact hypothesis required to speak about the first
and last letters of every substituted letter. -/
structure NonErasing (σ : Substitution A) : Prop where
  image_ne_nil : ∀ a, σ a ≠ []

def firstLetter (σ : Substitution A) (h : NonErasing σ) (a : A) : A :=
  (σ a)[0]'(List.length_pos_of_ne_nil (h.image_ne_nil a))

def lastLetter (σ : Substitution A) (h : NonErasing σ) (a : A) : A :=
  (σ a).getLast (h.image_ne_nil a)

omit [Fintype A] [DecidableEq A] in
theorem firstLetter_mem_image (σ : Substitution A) (h : NonErasing σ) (a : A) :
    firstLetter σ h a ∈ σ a := by
  unfold firstLetter
  exact List.getElem_mem ..

omit [Fintype A] [DecidableEq A] in
theorem lastLetter_mem_image (σ : Substitution A) (h : NonErasing σ) (a : A) :
    lastLetter σ h a ∈ σ a := by
  unfold lastLetter
  exact List.getLast_mem ..

/-- Periodic letters for the boundary maps of §3. -/
def IsBoundaryPeriodic (f : A → A) (a : A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (f^[n]) a = a

omit [Fintype A] [DecidableEq A] in
theorem IsBoundaryPeriodic.iterate_multiple
    {f : A → A} {a : A} (h : IsBoundaryPeriodic f a) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ (f^[n]) a = a ∧ m ∣ n := by
  rcases h with ⟨p, hp, hpa⟩
  have hiter : ∀ k, (f^[p])^[k] a = a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, hpa]
  exact ⟨p * m, Nat.mul_pos hp hm, by rw [Function.iterate_mul]; exact hiter m, ⟨p, by ring⟩⟩

/-! =========================================================================
§5. Integer lattice and the canonical torus
========================================================================= -/


end Foundations.Substitutions.Dynamics

