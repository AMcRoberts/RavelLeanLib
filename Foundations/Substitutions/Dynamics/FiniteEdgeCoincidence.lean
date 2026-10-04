import Mathlib
import Foundations.Substitutions.Dynamics.FiniteStrand

/-! Exact labeled-edge and shared-edge predicates for finite substitution
strands. -/

namespace Foundations.Substitutions.Dynamics

open Foundations.Substitutions.Dynamics
open Foundations.WordSubstitution
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

structure LabeledEdge (A : Type*) where
  start : StrandLattice A
  label : A

def FiniteStrand.edgeAt (γ : FiniteStrand A) (k : ℕ) : Option (LabeledEdge A) :=
  if h : k < γ.word.length then
    some ⟨γ.vertex k, γ.word[k]⟩
  else
    none

def FiniteStrand.SharesEdge (γ η : FiniteStrand A) : Prop :=
  ∃ k l e, γ.edgeAt k = some e ∧ η.edgeAt l = some e

theorem singleton_piece_sharesEdge (x : StrandLattice A) (a : A) :
    (FiniteStrand.mk x [a]).SharesEdge (FiniteStrand.mk x [a]) := by
  refine ⟨0, 0, ⟨x, a⟩, ?_, ?_⟩ <;>
    simp [FiniteStrand.SharesEdge, FiniteStrand.edgeAt, FiniteStrand.vertex]

theorem coincidence_chunk_geometric
    (p : List A × List A) (a : A)
    (hp : p = ([a], [a])) (x : StrandLattice A) :
    (FiniteStrand.mk x p.1).SharesEdge (FiniteStrand.mk x p.2) := by
  subst p
  exact singleton_piece_sharesEdge x a

/-! Iterated geometric coincidence. -/

def iterateStrand (σ : Substitution A) (n : ℕ) (γ : FiniteStrand A) :
    FiniteStrand A :=
  (substituteStrand σ)^[n] γ

def EventuallyEdgeCoincident (σ : Substitution A)
    (γ η : FiniteStrand A) : Prop :=
  ∃ n : ℕ, (iterateStrand σ n γ).SharesEdge (iterateStrand σ n η)

theorem EventuallyEdgeCoincident.symm
    (σ : Substitution A) {γ η : FiniteStrand A}
    (h : EventuallyEdgeCoincident σ γ η) :
    EventuallyEdgeCoincident σ η γ := by
  rcases h with ⟨n, k, l, e, hk, hl⟩
  exact ⟨n, l, k, e, hl, hk⟩

theorem EventuallyEdgeCoincident.refl_of_nonempty
    (σ : Substitution A) (γ : FiniteStrand A)
    (hγ : γ.word ≠ []) :
    EventuallyEdgeCoincident σ γ γ := by
  have hlen : 0 < γ.word.length := List.length_pos_of_ne_nil hγ
  let e : LabeledEdge A := ⟨γ.vertex 0, γ.word[0]⟩
  refine ⟨0, 0, 0, e, ?_, ?_⟩ <;>
    simp [iterateStrand, FiniteStrand.edgeAt, hlen, e]

end Foundations.Substitutions.Dynamics
