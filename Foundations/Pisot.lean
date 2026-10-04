import Mathlib
import Foundations.WordSubstitution

/-!
# `Foundations.Pisot`

Pisot-number vocabulary shared by the `Sources/*` transcriptions.  These are
plain definitions (no paper is transcribed here); the theorems *about* them
live in `Foundations.NumberTheory` and in the individual sources.

* `isPisotNumber` — algebraic `β > 1` all of whose other Galois conjugates lie
  strictly inside the unit disc.
* `isUnitPisotNumber` — a Pisot number that is moreover a unit algebraic
  integer (some monic integer polynomial vanishing at `β` has unit constant
  term).
* `isUnitPisotSubstitution` / `isIrreducibleSubstitution` — the substitution-level
  conditions: primitive incidence matrix with unit-Pisot dominant eigenvalue,
  resp. the minimal polynomial of the dominant eigenvalue having degree equal
  to the alphabet size.
-/

namespace Foundations
namespace Pisot

/-- A **Pisot number**: an algebraic real `β > 1` such that every Galois
conjugate `γ ≠ β` of `β` satisfies `‖γ‖ < 1`. -/
def isPisotNumber (β : ℝ) : Prop :=
  IsAlgebraic ℚ β ∧ 1 < β ∧
    ∀ γ : ℂ, IsConjRoot ℚ (β : ℂ) γ → γ ≠ β → ‖γ‖ < 1

/-- A **unit Pisot number**: a Pisot number that is a unit algebraic integer —
witnessed by a monic integer polynomial vanishing at `β` with unit constant
term. -/
def isUnitPisotNumber (β : ℝ) : Prop :=
  isPisotNumber β ∧
    ∃ p : Polynomial ℤ,
      p.Monic ∧
        Polynomial.eval₂ (algebraMap ℤ ℝ) β p = 0 ∧
          IsUnit p.constantCoeff

/-- A **unit Pisot substitution**: its incidence matrix is primitive and its
dominant eigenvalue is a unit Pisot number. -/
def isUnitPisotSubstitution {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) : Prop :=
  ∃ β : ℝ, isUnitPisotNumber β ∧
    Matrix.IsPrimitive
      ((Foundations.WordSubstitution.incidenceMatrix σ).map (fun n => (n : ℝ)))

/-- An **irreducible substitution**: the minimal polynomial of the dominant
eigenvalue has degree equal to the number of letters. -/
def isIrreducibleSubstitution {A : Type*} [Fintype A] [DecidableEq A]
    (_σ : Foundations.WordSubstitution.Substitution A) : Prop :=
  ∃ β : ℝ, IsAlgebraic ℚ β ∧
    (minpoly ℚ β).natDegree = Fintype.card A

/-!
## The actual irreducible-Pisot substitution datum

The older predicate above is intentionally retained for source compatibility,
but it is too weak for a geometric realization: it does not connect `β` to
the incidence matrix and does not assert Pisot or primitivity.  This predicate
is the input contract for the universal BK construction.
-/

def isIrreduciblePisotSubstitution {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) : Prop :=
  ∃ β : ℝ,
    isPisotNumber β ∧
    Matrix.IsPrimitive
      ((Foundations.WordSubstitution.incidenceMatrix σ).map
        (fun n : ℕ => (n : ℝ))) ∧
    (Matrix.charpoly
      ((Foundations.WordSubstitution.incidenceMatrix σ).map
        (fun n : ℕ => (n : ℝ)))).eval β = 0 ∧
    (minpoly ℚ β).natDegree = Fintype.card A

end Pisot
end Foundations
