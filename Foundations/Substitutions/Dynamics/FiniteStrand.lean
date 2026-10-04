import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics

/-! Finite substitution strands and their exact integer incidence action. -/

namespace Foundations.Substitutions.Dynamics

open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

open Foundations.WordSubstitution

def incidenceMatrixInt (σ : Substitution A) : Matrix A A ℤ :=
  (incidenceMatrix σ).map (fun n : ℕ => (n : ℤ))

/-! ## Finite-strand and balanced-pair library -/

open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

/-! -------------------------------------------------------------------------
§2. Finite strands as actual lattice paths
------------------------------------------------------------------------- -/

/-- The integer lattice used by finite substitution strands. -/
abbrev StrandLattice (A : Type*) := A → ℤ

/-- Standard basis vector `e_a`. -/
def basisVector (a : A) : StrandLattice A :=
  fun b => if b = a then 1 else 0

/-- Abelian displacement of a finite word. -/
def wordVector (w : List A) : StrandLattice A :=
  fun a => (parikh w a : ℤ)

omit [Fintype A] in
@[simp] theorem wordVector_nil :
    wordVector ([] : List A) = 0 := by
  funext a
  simp [wordVector]

omit [Fintype A] in
@[simp] theorem wordVector_singleton (a : A) :
    wordVector [a] = basisVector a := by
  funext b
  simp only [wordVector, basisVector, parikh]
  by_cases h : b = a
  · subst h; simp
  · simp [h, List.count_eq_zero, Ne.symm h]

omit [Fintype A] in
theorem wordVector_append (u v : List A) :
    wordVector (u ++ v) = wordVector u + wordVector v := by
  funext a
  simp [wordVector, Nat.cast_add]

/-- A finite pointed strand.  The basepoint and its word determine every
vertex and edge, so there is no redundant path field. -/
@[ext] structure FiniteStrand (A : Type*) [Fintype A] [DecidableEq A] where
  base : StrandLattice A
  word : List A

namespace FiniteStrand

/-- Vertex after the first `k` letters.  For `k ≥ |word|`, `List.take`
automatically gives the endpoint. -/
def vertex (γ : FiniteStrand A) (k : ℕ) : StrandLattice A :=
  γ.base + wordVector (γ.word.take k)

/-- Terminal vertex. -/
def endpoint (γ : FiniteStrand A) : StrandLattice A :=
  γ.base + wordVector γ.word

@[simp] theorem vertex_zero (γ : FiniteStrand A) :
    γ.vertex 0 = γ.base := by
  simp [vertex]

@[simp] theorem vertex_length (γ : FiniteStrand A) :
    γ.vertex γ.word.length = γ.endpoint := by
  simp [vertex, endpoint]

/-- Each edge is literally a standard basis step, the defining condition
of a finite pointed strand in Barge–Kwapisz §2. -/
theorem vertex_succ_sub_vertex (γ : FiniteStrand A) (k : ℕ)
    (hk : k < γ.word.length) :
    γ.vertex (k + 1) - γ.vertex k = basisVector γ.word[k] := by
  funext a
  simp only [vertex, Pi.add_apply, Pi.sub_apply]
  rw [List.take_succ_eq_append_getElem hk, wordVector_append,
    wordVector_singleton]
  simp

/-- Translation of a strand in the ambient lattice. -/
def translate (x : StrandLattice A) (γ : FiniteStrand A) : FiniteStrand A :=
  ⟨x + γ.base, γ.word⟩

theorem translate_vertex (x : StrandLattice A) (γ : FiniteStrand A) (k : ℕ) :
    (γ.translate x).vertex k = x + γ.vertex k := by
  funext a
  simp [translate, vertex]
  ring

theorem translate_endpoint (x : StrandLattice A) (γ : FiniteStrand A) :
    (γ.translate x).endpoint = x + γ.endpoint := by
  funext a
  simp [translate, endpoint]
  ring

/-- Concatenation by a word, preserving the initial basepoint. -/
def appendWord (γ : FiniteStrand A) (w : List A) : FiniteStrand A :=
  ⟨γ.base, γ.word ++ w⟩

theorem endpoint_appendWord (γ : FiniteStrand A) (w : List A) :
    (γ.appendWord w).endpoint = γ.endpoint + wordVector w := by
  funext a
  simp [appendWord, endpoint, wordVector]
  ring

end FiniteStrand

/-! -------------------------------------------------------------------------
The incidence action and Φ on finite strands
------------------------------------------------------------------------- -/

/-- Abelianization commutes with substitution. -/
theorem wordVector_substituteWord (σ : Substitution A) (w : List A) :
    wordVector (substituteWord σ w) =
      (incidenceMatrixInt σ).mulVec (wordVector w) := by
  show (fun a => (parikh (substituteWord σ w) a : ℤ)) =
    ((incidenceMatrix σ).map (fun n : ℕ => (n : ℤ))).mulVec
      (fun a => (parikh w a : ℤ))
  exact prefixVector_substituteWord σ w

/-- The finite-strand substitution map Φ.  On the basepoint it acts by the
incidence matrix; on the word it acts by substitution. -/
def substituteStrand (σ : Substitution A) (γ : FiniteStrand A) :
    FiniteStrand A :=
  ⟨(incidenceMatrixInt σ).mulVec γ.base, substituteWord σ γ.word⟩

/-- Barge–Kwapisz (2.1), exactly on finite strands:
`Φ(γ + x) = Φ(γ) + A x`. -/
theorem substituteStrand_translate (σ : Substitution A)
    (x : StrandLattice A) (γ : FiniteStrand A) :
    substituteStrand σ (γ.translate x) =
      (substituteStrand σ γ).translate ((incidenceMatrixInt σ).mulVec x) := by
  ext <;> simp [substituteStrand, FiniteStrand.translate, Matrix.mulVec_add]

/-- Endpoint equivariance under Φ. -/
theorem substituteStrand_endpoint (σ : Substitution A) (γ : FiniteStrand A) :
    (substituteStrand σ γ).endpoint =
      (incidenceMatrixInt σ).mulVec γ.endpoint := by
  funext a
  simp [substituteStrand, FiniteStrand.endpoint,
    wordVector_substituteWord, Matrix.mulVec_add]

/-- The vertex of `Φ γ` corresponding to the old vertex after `k` letters
occurs after the substituted prefix `σ(word.take k)`. -/
def substitutedCut (σ : Substitution A) (w : List A) (k : ℕ) : ℕ :=
  (substituteWord σ (w.take k)).length

omit [Fintype A] [DecidableEq A] in
/-- Substitution of a prefix is the prefix of the substituted word at the
expanded cut position. -/
theorem take_substituteWord_eq_substituteWord_take
    (σ : Substitution A) (w : List A) (k : ℕ) (hk : k ≤ w.length) :
    (substituteWord σ w).take (substitutedCut σ w k) =
      substituteWord σ (w.take k) := by
  have hw : w.take k ++ w.drop k = w := List.take_append_drop k w
  have hs :
      substituteWord σ w =
        substituteWord σ (w.take k) ++ substituteWord σ (w.drop k) := by
    rw [← substituteWord_append, hw]
  rw [hs]
  simp [substitutedCut]

/-- Vertex-level form of Φ: at every old vertex, the corresponding new
vertex is its incidence-matrix image. -/
theorem substituteStrand_vertex_at_cut
    (σ : Substitution A) (γ : FiniteStrand A) (k : ℕ)
    (hk : k ≤ γ.word.length) :
    (substituteStrand σ γ).vertex (substitutedCut σ γ.word k) =
      (incidenceMatrixInt σ).mulVec (γ.vertex k) := by
  funext a
  simp only [substituteStrand, FiniteStrand.vertex]
  rw [take_substituteWord_eq_substituteWord_take σ γ.word k hk,
    wordVector_substituteWord, Matrix.mulVec_add]

end Foundations.Substitutions.Dynamics
