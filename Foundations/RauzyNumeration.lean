import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.RauzyProjection
import Foundations.GIFS
import Foundations.GraphAddress
import Foundations.GraphConnectivity
import Foundations.LatticeFinite
import Foundations.OverlapMeasure
import Foundations.GraphIFS.BoundaryGraph
import Foundations.RauzyCentralTile
import Foundations.RauzyCentralTileWalk
import Foundations.RauzySubstitutionCombinatorics

/-! # β-numeration and the Dumont–Thomas correspondence

Parted out of `Sources/SiegelRauzyFractals.lean` (Siegel–Thuswaldner, Mém.
SMF 118).  Faithful transcription of Siegel's own presentation — not routed
through Queffélec, *Substitution Dynamical Systems – Spectral Analysis*
-/

namespace Foundations
namespace RauzyNumeration

open Filter Topology Function
open MeasureTheory
open scoped BigOperators Matrix
open Foundations.GraphIFS Foundations.OverlapMeasure Foundations.RauzyCentralTile
open Foundations.RauzySubstitutionCombinatorics


def betaTransformation (β x : ℝ) (integerPart : ℝ → ℤ) : ℝ :=
  β * x - integerPart (β * x)

def betaDigit (β x : ℝ) (digitPart : ℝ → ℕ) : ℕ :=
  digitPart (β * x)

def betaExpansion (β ξ : ℝ) (integerPart : ℝ → ℤ)
    (digitPart : ℝ → ℕ) (n : ℕ) : ℕ :=
  betaDigit β ((fun x => betaTransformation β x integerPart)^[n] ξ) digitPart

def betaExpansionValue (β : ℝ) (digits : ℕ → ℕ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range n) (fun k => (digits k : ℝ) * β ^ k)

def eventuallyPeriodicExtension (preperiod period : List ℕ) : ℕ → ℕ :=
  fun n => if n < preperiod.length then preperiod.getD n 0
    else period.getD ((n - preperiod.length) % period.length) 0

def betaIntegerSet (β : ℝ) : Set ℝ :=
  {x | ∃ N : ℕ, ∃ digits : Fin (N + 1) → ℕ,
    x = ∑ k : Fin (N + 1), (digits k : ℝ) * β ^ k.1}

def canonicalEmbedding {B E : Type*} (embedding : B → E) : B → E :=
  embedding

def diagonalContraction {n : ℕ} (conjugates : Fin n → ℂ) :
    (Fin n → ℂ) → (Fin n → ℂ) :=
  fun x i => conjugates i * x i

def dumontThomasNumerationTile {B E : Type*} [TopologicalSpace E]
    (integers : Set B) (embedding : B → E) : Set E :=
  closure (embedding '' integers)

def dumontThomasNumerationSubtile {A B E : Type*} [TopologicalSpace E]
    (integers : Set B) (embedding : B → E) (state : A)
    (stateOf : B → A) : Set E :=
  closure (embedding '' {x | x ∈ integers ∧ stateOf x = state})

def siegelNumerationTile {B E : Type*} [TopologicalSpace E]
    (integers : Set B) (embedding : B → E) : Set E :=
  closure (embedding '' integers)

def numerationSuccessor {B : Type*} [LT B] (integers : Set B)
    (successor : B → B) (z : B) : Prop :=
  z ∈ integers ∧ successor z ∈ integers ∧ z < successor z

def numerationSubtileBySuccessor {B E : Type*}
    [LT B] [TopologicalSpace E]
    (integers : Set B) (embedding : B → E) (successor : B → B)
    (distance : B → B → E) (d : E) : Set E :=
  closure (embedding '' {z | z ∈ integers ∧ distance z (successor z) = d})

def walkLabels {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (i : A) : Type _ := CentralTileWalk T i

def admissibleWalk {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (i : A) (w : walkLabels T i) : Prop :=
  ∀ n, (w.edge n).1.2.1 = w.state (n + 1)

def indexedNumerationSubtile {B E : Type*} [TopologicalSpace E]
    (integers : Set B) (embedding : B → E) (index : B → ℕ) (i : ℕ) : Set E :=
  closure (embedding '' {z | z ∈ integers ∧ index z = i})

def dumontThomasExpansion {E : Type*} [AddCommMonoid E]
    (terms : ℕ → E) (N : ℕ) : E :=
  Finset.sum (Finset.range N) terms

def admissibleExpansion {B : Type*} (digits : ℕ → B) (allowed : Set B) : Prop :=
  ∀ n, digits n ∈ allowed

def purelyPeriodicDigits {B : Type*} (digits : ℕ → B) : Prop :=
  ∃ p, 0 < p ∧ ∀ n, digits (n + p) = digits n

def eventuallyPeriodicDigits {B : Type*} (digits : ℕ → B) : Prop :=
  ∃ p N, 0 < p ∧ ∀ n, N ≤ n → digits (n + p) = digits n

structure DumontThomasExpansionData (E : Type*) [AddCommMonoid E] where
  value : E
  digit : ℕ → E
  allowed : Set E
  admissible : ∀ n, digit n ∈ allowed
  exponent : ℕ → ℤ
  nonnegative_exponents : ∀ n, 0 ≤ exponent n
  integer_value : ∃ N, value = Finset.sum (Finset.range N) digit

def naturalExtension {E F : Type*} (centralTile : Set E)
    (expandingComponent : Set F) : Set (E × F) :=
  centralTile ×ˢ expandingComponent

def dumontThomasSubtile {A E : Type*} (central : Set E)
    (state : A) (stateOf : E → A) : Set E :=
  {x | x ∈ central ∧ stateOf x = state}

def affineImageOfSubtile {E F : Type*} (f : E → F)
    (subtile : Set E) : Set F := f '' subtile

def dumontThomasIntegerSet {B : Type*} (expansion : B → Prop) : Set B :=
  {x | expansion x}

def shiftRadixMap {d : ℕ} (r : Fin d → ℝ) (z : Fin d → ℤ)
    (integerPart : ℝ → ℤ) : Fin d → ℤ :=
  fun i => if h : i.1 + 1 < d then z ⟨i.1 + 1, h⟩
    else integerPart (∑ j, r j * (z j : ℝ))

def isShiftRadixSystem {d : ℕ} (τ : (Fin d → ℤ) → (Fin d → ℤ)) : Prop :=
  ∀ z, ∃ k : ℕ, τ^[k] z = 0

def naturalExtensionOrbit {E F : Type*}
    (centralTile : Set E) (expandingComponent : Set F)
    (orbit : ℕ → E × F) : Prop :=
  ∀ n, orbit n ∈ naturalExtension centralTile expandingComponent

def purelyPeriodicExpansion {B : Type*}
    (digits : ℕ → B) (period : ℕ) : Prop :=
  0 < period ∧ ∀ n, digits (n + period) = digits n

def pAdicExtension {E P : Type*}
    (centralTile : Set E) (pAdicComponent : Set P) : Set (E × P) :=
  centralTile ×ˢ pAdicComponent

def numerationEncode {B : Type*} (digits : ℕ → B) (length : ℕ) : List B :=
  (List.range length).map digits

def numerationDecode {B : Type*} [AddCommMonoid B]
    (weights : ℕ → B) (digits : ℕ → ℕ) (length : ℕ) : B :=
  (Finset.range length).sum (fun n => (digits n) • weights n)

def substitutionNumerationDigits {A : Type*} [DecidableEq A]
    (u : ℕ → A) (letter : A) : ℕ → Bool :=
  fun n => decide (u n = letter)


-- ── appended from Sources/SiegelRauzyFractals.lean (capstone-scaffolding split) ──

def proposition212Statement {B E : Type*} [LT B] [TopologicalSpace E]
    (integers : Set B) (embedding : B → E) (successor : B → B)
    (distance : B → B → E) (subtiles : ℕ → Set E) : Prop :=
  ∀ z, z ∈ integers → distance z (successor z) ∈ ⋃ i, subtiles i

def theorem215Statement {A : Type*} [Fintype A] [DecidableEq A]
    (G : Foundations.RauzyCentralTile.PrefixSuffixGraph A) : Prop := Set.Nonempty G.edges

end RauzyNumeration
end Foundations
