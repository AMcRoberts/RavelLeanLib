import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.RauzyProjection
import Foundations.RauzyCentralTile
import Foundations.RauzyCentralTileWalk

/-! # Substitution combinatorics for the Siegel development (parted out of
`Sources/SiegelRauzyFractals.lean`; faithful transcription of Siegel–
Thuswaldner ch. 3, not routed through Queffélec). -/

namespace Foundations
namespace RauzySubstitutionCombinatorics

open Filter Topology Function
open scoped BigOperators Matrix
open Foundations.GraphIFS Foundations.RauzyCentralTile

def strongCoincidence {A : Type*} [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) : Prop :=
  ∀ j₁ j₂, ∃ k i p₁ p₂ s₁ s₂,
    Foundations.WordSubstitution.substituteIterate σ k j₁ = p₁ ++ [i] ++ s₁ ∧
    Foundations.WordSubstitution.substituteIterate σ k j₂ = p₂ ++ [i] ++ s₂ ∧
    (Foundations.WordSubstitution.parikh p₁ = Foundations.WordSubstitution.parikh p₂ ∨
      Foundations.WordSubstitution.parikh s₁ = Foundations.WordSubstitution.parikh s₂)

def dualExpansion {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : E →ₗ[ℝ] E) (digits : ℕ → E) (N : ℕ) : E :=
  Finset.sum (Finset.range N) (fun k => h^[k] (digits k))

def geometricPropertyFCoverage {E : Type*}
    (tile : Set E) (expansions : E → Prop) : Prop :=
  ∀ x, x ∈ tile → expansions x

def prefixSuffixDigit {A E : Type*}
    (projection : (A → ℤ) → E) (p : A → ℤ) : E := projection p

def dualExpansionTerm {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : E →ₗ[ℝ] E) (n : ℕ) (digit : E) : E := h^[n] digit

def dualExpansionPartialSum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : E →ₗ[ℝ] E) (digits : ℕ → E) (N : ℕ) : E :=
  Finset.sum (Finset.range N) (fun n => dualExpansionTerm h n (digits n))

def dualSubstitutionIterate {E : Type*}
    (dual : Set E → Set E) (U : Set E) (n : ℕ) : Set E :=
  dual^[n] U

def subdivisionAddressSet {E : Type*}
    (dual : Set E → Set E) (U : Set E) (n : ℕ) : Set E :=
  dualSubstitutionIterate dual U n

def subdivisionIncreasing {E : Type*}
    (dual : Set E → Set E) (U : Set E) : Prop :=
  ∀ n, subdivisionAddressSet dual U n ⊆ subdivisionAddressSet dual U (n + 1)

def geometricPropertyFByAddresses {E : Type*}
    (dual : Set E → Set E) (U targetSet : Set E) : Prop :=
  targetSet = ⋃ n, subdivisionAddressSet dual U n

def selfReplicatingTranslationSet (A E : Type*) [Fintype A]
    (projection : (A → ℤ) → E) (v : A → ℝ) : Set (E × A) :=
  {q | ∃ x : A → ℤ, q = (projection x, q.2) ∧
    0 ≤ ∑ a, (x a : ℝ) * v a ∧
      ∑ a, (x a : ℝ) * v a < v q.2}

structure Face (E A : Type*) [Fintype A] [DecidableEq A] where
  projectedPoint : E
  letter : A
  representative : A → ℤ
  projection : (A → ℤ) → E
  projection_equation : projectedPoint = projection representative
  pairing : A → ℝ
  lower_bound : 0 ≤ ∑ a, (representative a : ℝ) * pairing a
  upper_bound : ∑ a, (representative a : ℝ) * pairing a < pairing letter

def faceInteriorDisjoint {E A : Type*} [TopologicalSpace E]
    (faces : A → Set E) : Prop :=
  Pairwise (Disjoint on faces)

def oneDimensionalRealization {A E : Type*} [DecidableEq A] [AddCommGroup E]
    (h : E → E) (projection : (A → ℤ) → E)
    (σ : Foundations.WordSubstitution.Substitution A)
    (x : E) (i : A) : Set (E × A) :=
  {q | ∃ j p s, σ j = p ++ [i] ++ s ∧
      q = (h (x + projection (fun a => (Foundations.WordSubstitution.parikh p a : ℤ))), j)}

def dualSubstitution {A E : Type*} [DecidableEq A] [AddCommGroup E] [Module ℝ E]
    (h : E →ₗ[ℝ] E) (projection : (A → ℤ) → E)
    (σ : Foundations.WordSubstitution.Substitution A)
    (x : E) (i : A) : Set (E × A) :=
  {q | ∃ j p s, σ j = p ++ [i] ++ s ∧
      q = (h (x + projection (fun _ => 0)), j)}

def dualSubstitutionMapsDisjointSets {E A : Type*}
    (e : Set (E × A) → Set (E × A)) : Prop :=
  ∀ X Y, Disjoint X Y → Disjoint (e X) (e Y)

def lowerFaces {A E : Type*} (origin : E) : Set (E × A) :=
  {q | q.1 = origin}

def lowerFaceIterates {A E : Type*}
    (dual : Set (E × A) → Set (E × A)) (U : Set (E × A)) (m : ℕ) :
    Set (E × A) := dual^[m] U

/-- Finite dual reachability from a declared anchor; this is MT Property (F)
only when the anchor is arithmetic zero at every label. -/
def anchoredDescentCoverage {A E : Type*}
    (dual : Set (E × A) → Set (E × A)) (lowerFaces : Set (E × A))
    (translationSet : Set (E × A)) : Prop :=
  translationSet = ⋃ m : ℕ, dual^[m] lowerFaces

def geometricPropertyF {A E : Type*}
    (dual : Set (E × A) → Set (E × A)) (lowerFaces : Set (E × A))
    (translationSet : Set (E × A)) : Prop :=
  anchoredDescentCoverage dual lowerFaces translationSet

def superCoincidence {A : Type*} [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) : Prop :=
  ∀ i j, ∃ (n : ℕ) (k : A) (p s : List A),
    Foundations.WordSubstitution.substituteIterate σ n i = p ++ [k] ++ s ∧
    Foundations.WordSubstitution.substituteIterate σ n j = p ++ [k] ++ s

/-- Geometric Property F is constructively equivalent pointwise to possession
of a finite dual address. -/
theorem geometricPropertyF_mem_iff
    {E B : Type*}
    (dual : Set (E × B) → Set (E × B))
    (lowerFaces translationSet : Set (E × B))
    (hF : geometricPropertyF dual lowerFaces translationSet)
    (q : E × B) :
    q ∈ translationSet ↔ ∃ m : ℕ, q ∈ dual^[m] lowerFaces := by
  rw [hF]
  simp

/-- Extensional finite-depth form of geometric Property F. -/
theorem geometricPropertyF_iff_finite_depth
    {E B : Type*}
    (dual : Set (E × B) → Set (E × B))
    (lowerFaces translationSet : Set (E × B)) :
    geometricPropertyF dual lowerFaces translationSet ↔
      ∀ q : E × B,
        q ∈ translationSet ↔ ∃ m : ℕ, q ∈ dual^[m] lowerFaces := by
  constructor
  · intro hF q
    exact geometricPropertyF_mem_iff dual lowerFaces translationSet hF q
  · intro h
    change translationSet = ⋃ m : ℕ, dual^[m] lowerFaces
    ext q
    simpa using h q

theorem anchoredDescentCoverage_mem_iff {E B : Type*}
    (dual : Set (E × B) → Set (E × B)) (seed target : Set (E × B))
    (h : anchoredDescentCoverage dual seed target) (q : E × B) :
    q ∈ target ↔ ∃ n, q ∈ dual^[n] seed :=
  geometricPropertyF_mem_iff dual seed target h q

theorem anchoredDescentCoverage_iff_finite_depth {E B : Type*}
    (dual : Set (E × B) → Set (E × B)) (seed target : Set (E × B)) :
    anchoredDescentCoverage dual seed target ↔
      ∀ q, q ∈ target ↔ ∃ n, q ∈ dual^[n] seed :=
  geometricPropertyF_iff_finite_depth dual seed target

end RauzySubstitutionCombinatorics
end Foundations
