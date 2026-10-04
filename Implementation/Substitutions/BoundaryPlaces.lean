import Mathlib
import Foundations.Spectral.GeneralHNF
import Foundations.Substitutions.Semantics

/-!
# The `places`-shaped fields of `ConstructorSemanticCertificate`, discharged in closed form

`ConstructorSemanticCertificate`'s local-place obligations (`places`, `places_valid`,
`places_power_valid`, `places_strict_contract`, `places_cofinal`,
`separating_place`) are scrubbed down to accept the components a
`SemanticFamilyCertificate` produces, for *any* `DisplayedFiniteAdelicCompletionFamily`.

`n0` is kept genuinely free here, and stays free: `Foundations.Spectral.
levelFamily'_Valid`/`_PowerValid`/`_StrictBetaContractive`/`_cofinal` hold
for *every* `R : ExactPowerBasisRing` and *every* `n0` satisfying only
`0 < n0`, `2 ≤ n0.natAbs`, `Nat.Prime n0.natAbs` -- none of that depends on
`R.relation`. This file never commits to a specific prime; the constructive
second workflow, when it runs on an actual substitution, must supply the
family's own genuine `n0` (tied to that substitution), not an arbitrary
placeholder value fixed here.
-/

open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open Foundations.Substitutions.Semantics

namespace Implementation
namespace Substitutions

/-- The one-place finite-adelic family at a free scalar prime `n0`, for any
ring `R`. -/
noncomputable def dtBoundaryFamily (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    DisplayedFiniteAdelicCompletionFamily :=
  levelFamily' R n0 hn0

theorem dtBoundaryFamily_places_length (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    (dtBoundaryFamily R n0 hn0).places.length = 1 := rfl

/-- The (only) index into `dtBoundaryFamily`'s one-place list. -/
def dtBoundarySeparatingIndex (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    Fin (dtBoundaryFamily R n0 hn0).places.length :=
  ⟨0, by rw [dtBoundaryFamily_places_length]; omega⟩

/-- **Every place of `dtBoundaryFamily` is genuinely certified** --
`Valid`, `PowerValid`, `StrictBetaContractive`, and `CofinalBasisDivisibility`
all closed, unconditionally in `R`, for *any* `n0` satisfying only the three
hypotheses below -- no commitment to a specific prime. -/
theorem dtBoundaryFamily_placeCert (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (h2 : 2 ≤ n0.natAbs) (hprime : Nat.Prime n0.natAbs)
    (i : Fin (dtBoundaryFamily R n0 hn0).places.length) :
    BoundaryPlaceCertificate (dtBoundaryFamily R n0 hn0) i where
  affine_valid := levelFamily'_Valid R n0 hn0 hprime i
  power_valid := levelFamily'_PowerValid R n0 hn0 hprime i
  strict_contract := levelFamily'_StrictBetaContractive R n0 hn0 hprime i
  cofinal := levelFamily'_cofinal R n0 hn0 hprime h2 i

/-- **The full `SemanticFamilyCertificate` for `dtBoundaryFamily`**, free in
`n0` -- plug this into `ConstructorSemanticCertificate.places := (dtBoundaryFamily R n0 hn0).places`
together with `BoundaryPlaceCertificate.familyValid`/`familyAdelicValid`/
`familyStrictContractive`/`familySeparatingPlace` (or
`SemanticFamilyCertificate.valid`/`adelicValid`/`strictContractive`/
`hasSeparatingPlace`) to discharge `places_valid`, `places_power_valid`,
`places_strict_contract`, `places_cofinal`, and `separating_place`, for
whichever `n0` the constructive instantiation eventually picks. -/
noncomputable def dtBoundaryFamilyCert (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (h2 : 2 ≤ n0.natAbs) (hprime : Nat.Prime n0.natAbs) :
    SemanticFamilyCertificate (dtBoundaryFamily R n0 hn0) where
  place := dtBoundaryFamily_placeCert R n0 hn0 h2 hprime
  separating := dtBoundarySeparatingIndex R n0 hn0

end Substitutions
end Implementation
