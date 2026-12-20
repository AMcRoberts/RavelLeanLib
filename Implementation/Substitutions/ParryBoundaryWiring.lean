import Mathlib
import Foundations.Substitutions.ParryBoundary
import Implementation.Substitutions.BoundaryPlaces
import Foundations.Spectral.QNativeMTFactors
import Foundations.Substitutions.Semantics

/-!
# Compatibility Boundary wiring with supplied legacy factors

`ConstructorSemanticCertificate parrySchema` for every relation the irreducible
internal law admits. Everything the constructor owns is built from the law: the
alphabet table, the weights (integer greedy vectors), reachability, the expansion
datum, the exact first-coincidence bound, the Γ-descent, and the place data.
This legacy entry point retains supplied letter-space factors for callers
that already have their boundedness proofs. The law-only Parry entry point
is `parryBoundaryClosed` in `ParryBoundaryClosed.lean`; it uses the power-basis
beta-conjugate carrier, not this generally overlarge letter-space projection.
-/

open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open Foundations.Substitutions
open Foundations.Substitutions.Semantics
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.ParryReturn

namespace Implementation
namespace Substitutions

/-- **The Boundary certificate of the Parry constructor.** -/
noncomputable def parryBoundaryOf
    (o : parrySchema.Outer) (l : parrySchema.LawParam o) (p : ParrySourceParam)
    (n0 : ℤ) (hn0 : 0 < n0) (h2n0 : 2 ≤ n0.natAbs) (hprime : Nat.Prime n0.natAbs)
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (stable : QNativeStableRealization (p.perronData o l))
    (K : QNativeLocalFieldRealization
      ⟨(universalSourceConstructor parrySchema o l p).ring,
        (dtBoundaryFamily (universalSourceConstructor parrySchema o l p).ring n0 hn0).places⟩ L)
    (hstable : ∀ b, Bornology.IsBounded
      ((stableExactQRealization (p.perronData o l)).qImage b))
    (hlocal : ∀ b, Bornology.IsBounded
      ((K.exactQRealization
        ⟨(universalSourceConstructor parrySchema o l p).ring,
          (dtBoundaryFamily (universalSourceConstructor parrySchema o l p).ring n0 hn0).places⟩
        (finAlphabetTable (p.scan.N)) p.weight
        (p.derived_weightTransport o l)).qImage b)) :
    ConstructorSemanticCertificate parrySchema o l p L where
  alphabetTable := finAlphabetTable (p.scan.N)
  weight := p.weight
  reachabilityLaw := parrySchema_reachability o l p
  expansionLaw := parrySchema_expansion o l p
  places := (dtBoundaryFamily (universalSourceConstructor parrySchema o l p).ring n0 hn0).places
  weight_valid := p.derived_weightTransport o l
  places_valid := (dtBoundaryFamilyCert
    (universalSourceConstructor parrySchema o l p).ring n0 hn0 h2n0 hprime).valid
  mtData := carrierMTRepresentation_of_factor_bounds
    ⟨(universalSourceConstructor parrySchema o l p).ring,
      (dtBoundaryFamily (universalSourceConstructor parrySchema o l p).ring n0 hn0).places⟩
    (p.perronData o l) (finAlphabetTable (p.scan.N)) p.weight
    (p.derived_weightTransport o l) (stable.toFactor (p.perronData o l)) K hstable hlocal
  expanding := p.expanding o l
  places_power_valid := (dtBoundaryFamilyCert
    (universalSourceConstructor parrySchema o l p).ring n0 hn0 h2n0 hprime).adelicValid.2
  places_strict_contract := (dtBoundaryFamilyCert
    (universalSourceConstructor parrySchema o l p).ring n0 hn0 h2n0 hprime).strictContractive
  places_cofinal := fun i => (dtBoundaryFamilyCert
    (universalSourceConstructor parrySchema o l p).ring n0 hn0 h2n0 hprime).place i |>.cofinal
  separating_place := fun _ => dtBoundarySeparatingIndex
    (universalSourceConstructor parrySchema o l p).ring n0 hn0
  gammaDual := parryGammaDual (derivedSubstitution (parrySchema.at o l) p)
    (parrySchema.basis o l p) (finAlphabetTable (p.scan.N)) p.weight
    (p.perronData o l) (p.expanding o l)
  gammaLowerFaces := parryGammaLowerFaces (p.scan_pos)
    (derivedSubstitution (parrySchema.at o l) p) (parrySchema.basis o l p)
    (finAlphabetTable (p.scan.N)) p.weight (p.perronData o l) (p.expanding o l)
  gammaDescent := p.gammaDescent o l
  coincidenceBound := p.coincidenceBound
  coincidenceBound_spec := parrySchema_boundedCoincidence o l p

end Substitutions
end Implementation
