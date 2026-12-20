import Implementation.Substitutions.SourceMTRealization

/-!
# The arithmetic images are dense in the relative carrier (was a conjecture; now PROVED)

**Update 2026-10-03:** `sourceRelativeImagesDense` in `ParryRelativeDensity.lean` proves the
Prop below for every admitted relation (Kronecker density for the stable projection of `ℤⁿ`
via `Foundations.Spectral.ContractingKronecker`, CRT for the β-primary data, `Φ^{-k}` scaling).
The text below is the original statement of intent.

B grade proves coverage and tiling on `H`, the closure of the arithmetic images.  The classical
Minervino--Thuswaldner statement is on the whole relative representation space
`ker ℓβ × betaLocal`; passing from `H` to it is exactly the density below.  It is expected to
be true (strong approximation for `ℚ(β)` with the Perron place omitted; the refined plan is
`deliverables/TODO-UPGRADE-H-TO-FULL-RELATIVE-CARRIER.md`, Route C: Kronecker for the stable
projection of `ℤⁿ`, local density with CRT, joint density), but it is not proved here, so it is
recorded as a `Prop` and is not a hypothesis or field of any definition or theorem.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization

/-- The images of all β-localized return vectors in the relative carrier (no positivity
or window restriction). -/
def sourceArithmeticImages (p : SourceData) : Set (sourceRelativeMTTarget p) :=
  {z | ∃ q : QCoordinateState p.rel.length,
    q ∈ betaLocalizedReturnCarrier (p.ring)
      (p.sigma) (finAlphabetTable p.N) p.weight ∧
    z.val = sourceGammaTranslation p q}

/-- (A-grade upgrade `H = relative target`; proved as `sourceRelativeImagesDense`): for every admitted relation the
arithmetic images are dense in the relative carrier `ker ℓβ × betaLocal`. -/
def SourceRelativeImagesDense : Prop :=
  ∀ p : SourceData, Dense (sourceArithmeticImages p)

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
