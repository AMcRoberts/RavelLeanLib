import Mathlib
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.AdelicPowerBasis

namespace Foundations.FiniteAdelicCarrier.Executable

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Rational coordinate view of the authoritative exact path address.  The
path is still evaluated once by the integral constructor; this definition only
changes the realization of the resulting finite-rank state. -/
def rationalPowerBasisPathAddress
    (R : ExactPowerBasisRing) (weight : A → ZVector)
    (path : List (PrefixSuffixStep A)) : QCoordinateState R.rank :=
  rationalizeZVector R.rank (exactPowerBasisPathAddress R weight path)

omit [Fintype A] [DecidableEq A] in
/-- Equality of rational path states is exactly coefficientwise equality of the
authoritative integral path addresses. -/
theorem rationalPowerBasisPathAddress_eq_iff
    (R : ExactPowerBasisRing) (weight : A → ZVector)
    (p q : List (PrefixSuffixStep A)) :
    rationalPowerBasisPathAddress R weight p =
        rationalPowerBasisPathAddress R weight q ↔
      ∀ i : Fin R.rank,
        zcoeff (exactPowerBasisPathAddress R weight p) i =
          zcoeff (exactPowerBasisPathAddress R weight q) i := by
  exact rationalizeZVector_eq_iff R.rank
    (exactPowerBasisPathAddress R weight p)
    (exactPowerBasisPathAddress R weight q)


end Foundations.FiniteAdelicCarrier.Executable

