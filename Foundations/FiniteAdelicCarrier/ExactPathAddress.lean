import Mathlib
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.Substitutions.Dynamics.ExactQCarrier

namespace Foundations.FiniteAdelicCarrier.Executable

open Foundations.WordSubstitution

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Rational realization of the authoritative exact integral path address. -/
def rationalPowerBasisPathAddress
    (R : ExactPowerBasisRing) (weight : A → ZVector)
    (path : List (PrefixSuffixStep A)) : QCoordinateState R.rank :=
  rationalizeZVector R.rank (exactPowerBasisPathAddress R weight path)

omit [Fintype A] [DecidableEq A] in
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
