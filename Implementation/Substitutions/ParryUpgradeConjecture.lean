import Implementation.Substitutions.ParryMTRealization

/-!
# The arithmetic images are dense in the relative carrier (was a conjecture; now PROVED)

**Update 2026-10-03:** `parryRelativeImagesDense` in `ParryRelativeDensity.lean` proves the
Prop below for every admitted relation (Kronecker density for the stable projection of `ℤⁿ`
via `Foundations.Spectral.PisotKronecker`, CRT for the β-primary data, `Φ^{-k}` scaling).
The text below is the original statement of intent.

B grade proves coverage and tiling on `H`, the closure of the arithmetic images.  The classical
Minervino--Thuswaldner statement is on the whole relative representation space
`ker ℓβ × betaLocal`; passing from `H` to it is exactly the density below.  It is expected to
be true (strong approximation for `ℚ(β)` with the Perron place omitted; the refined plan is
`deliverables/TODO-UPGRADE-H-TO-FULL-RELATIVE-CARRIER.md`, Route C: Kronecker for the stable
projection of `ℤⁿ`, local density with CRT, joint density), but it is not proved here, so it is
recorded as a `Prop` and is not a hypothesis or field of any definition or theorem.
-/

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization

/-- The images of all β-localized return vectors in the relative carrier (no positivity
or window restriction). -/
def parryArithmeticImages (p : ParrySourceParam) : Set (parryRelativeMTTarget p) :=
  {z | ∃ q : QCoordinateState p.1.length,
    q ∈ betaLocalizedReturnCarrier (parrySchema.basis () () p)
      (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight ∧
    z.val = parryGammaTranslation p q}

/-- (A-grade upgrade `H = relative target`; proved as `parryRelativeImagesDense`): for every admitted relation the
arithmetic images are dense in the relative carrier `ker ℓβ × betaLocal`. -/
def ParryRelativeImagesDense : Prop :=
  ∀ p : ParrySourceParam, Dense (parryArithmeticImages p)

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge
