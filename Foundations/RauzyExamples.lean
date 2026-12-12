import Mathlib
import Foundations.WordSubstitution
import Foundations.RauzyProjection
import Foundations.RauzyCentralTile

/-! # Worked examples for the Siegel Rauzy-fractal development

Parted out of `Sources/SiegelRauzyFractals.lean`: the Tribonacci fractal, the
six example substitutions (σ₀…σ₆) of Siegel–Thuswaldner ch. 3, and the
illustrative GIFS-realization structures.  Nothing in the numbered results
depends on these. -/

namespace Foundations
namespace RauzyExamples

open Filter Topology Function
open scoped BigOperators Matrix
open Foundations.GraphIFS Foundations.RauzyCentralTile

def coloredRauzyFractal {A E : Type*} [DecidableEq A]
    [TopologicalSpace E]
    (u : ℕ → A) (projection : (A → ℤ) → E) (letter : A) : Set E :=
  closure {x | ∃ k, u k = letter ∧ x = projection (siegelPrefixVector u k)}

def tribonacciSubstitution : Foundations.WordSubstitution.Substitution (Fin 3) :=
  fun i => if i = 0 then [0, 1] else if i = 1 then [0, 2] else [0]

abbrev tribonacciContractingSpace := EuclideanSpace ℝ (Fin 2)

def tribonacciProjectedPrefixSet
    (u : ℕ → Fin 3) (projection : (Fin 3 → ℤ) → tribonacciContractingSpace) :
    Set tribonacciContractingSpace :=
  {x | ∃ n, x = projection (siegelPrefixVector u n)}

def tribonacciRauzyFractal
    (u : ℕ → Fin 3) (projection : (Fin 3 → ℤ) → tribonacciContractingSpace) :
    Set tribonacciContractingSpace :=
  closure (tribonacciProjectedPrefixSet u projection)

def tribonacciRauzySubtile
    (u : ℕ → Fin 3) (projection : (Fin 3 → ℤ) → tribonacciContractingSpace)
    (i : Fin 3) : Set tribonacciContractingSpace :=
closure {x | ∃ n, u n = i ∧ x = projection (siegelPrefixVector u n)}

def tribonacciIncidenceMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Foundations.WordSubstitution.incidenceMatrix tribonacciSubstitution

structure RauzyFractalBlock (A : Type*) [Fintype A] [DecidableEq A]
    (E : Type*) [TopologicalSpace E] [AddCommMonoid E] where
  substitution : Foundations.WordSubstitution.Substitution A
  incidence : Matrix A A ℕ
  incidence_eq : incidence = Foundations.WordSubstitution.incidenceMatrix substitution
  projection : (A → ℤ) → E
  brokenLine : Set (A → ℤ)
  centralTile : Set E
  centralTile_eq_closure : centralTile = closure (projection '' brokenLine)
  subtiles : A → Set E
  subtile_union : centralTile = ⋃ a, subtiles a
  graphDirected : ∀ a, subtiles a =
    ⋃ b, (fun x => projection (fun c => if c = a then 1 else 0) + x) '' subtiles b

def complexScaleSet (α : ℂ) (S : Set ℂ) : Set ℂ :=
  {z | ∃ x ∈ S, z = α * x}

def complexTranslateSet (S : Set ℂ) (t : ℂ) : Set ℂ :=
  {z | ∃ x ∈ S, z = x + t}

def tribonacciGIFSEquations (α : ℂ) (T : Fin 3 → Set ℂ) : Prop :=
  T 0 = complexScaleSet α (T 0 ∪ T 1 ∪ T 2) ∧
  T 1 = complexTranslateSet (complexScaleSet α (T 0)) 1 ∧
  T 2 = complexTranslateSet (complexScaleSet α (T 1)) 1

def GIFSCompactSolution (α : ℂ) (T : Fin 3 → Set ℂ) : Prop :=
  (∀ i, IsCompact (T i)) ∧
    (∀ i, (T i).Nonempty) ∧
    (∀ i, T i = closure (interior (T i))) ∧
    tribonacciGIFSEquations α T

def subdivisionMatrixIsTransposeOfIncidence
    (M : Matrix (Fin 3) (Fin 3) ℕ) : Prop :=
  M = Matrix.transpose tribonacciIncidenceMatrix

structure CompactGIFSRealization {A E : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace E] [AddCommMonoid E]
    (R : RauzyFractalBlock A E) where
  compact : IsCompact R.centralTile
  subtile_compact : ∀ a, IsCompact (R.subtiles a)
  closure_interior : ∀ a, R.subtiles a = closure (interior (R.subtiles a))
  unique : ∀ S : A → Set E,
    (∀ a, IsCompact (S a)) →
      (∀ a, S a = ⋃ b, (fun x => R.projection (fun c => if c = a then 1 else 0) + x) '' S b) →
      S = R.subtiles

structure HexagonDomainExchangeConstruction {A E : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace E] [AddCommMonoid E]
    where
  hexagon : Set E
  rhombi : Fin 3 → Set E
  rhombi_cover : hexagon = ⋃ i, rhombi i
  domain_exchange : E → E
  first_return : Set E → E → E
  substitution_return : first_return hexagon = domain_exchange

def substitutionZero : Foundations.WordSubstitution.Substitution (Fin 4) :=
  fun i => if i = 0 then [0, 0, 1] else if i = 1 then [0, 0, 2]
    else if i = 2 then [3] else [0]

def substitutionOne : Foundations.WordSubstitution.Substitution (Fin 5) :=
  fun i => if i = 0 then [0, 1] else if i = 1 then [2]
    else if i = 2 then [3] else if i = 3 then [4] else [0]

def substitutionTwo : Foundations.WordSubstitution.Substitution (Fin 3) :=
  fun i => if i = 0 then [1] else if i = 1 then [2] else [0, 1]

def substitutionThree : Foundations.WordSubstitution.Substitution (Fin 3) :=
  fun i => if i = 0 then [2] else if i = 1 then [1, 2]
    else [2, 0, 1, 1, 2]

def substitutionFour : Foundations.WordSubstitution.Substitution (Fin 3) :=
  fun i => if i = 0 then [0, 0, 0, 0, 1] else if i = 1 then [0, 0, 0, 0, 2]
    else [0]

def substitutionFive : Foundations.WordSubstitution.Substitution (Fin 3) :=
  fun i => if i = 0 then [0, 1, 2] else if i = 1 then [0] else [2, 0]

def substitutionSix : Foundations.WordSubstitution.Substitution (Fin 3) :=
  fun i => if i = 0 then [0, 1] else if i = 1 then [2, 0] else [0]

end RauzyExamples
end Foundations
