import Implementation.Substitutions.ParryBoundaryWiring
import Implementation.Substitutions.ParryLocalFactor
import Foundations.Substitutions.Geometry.WeightedPowerBasisStable

/-! # The Parry Boundary with law-derived beta-conjugate and local factors

Only the relation admitted by the irreducible Pisot law and the selected
prime-place data are inputs. The stable carrier is the relation's power
basis, not the generally larger Parry letter space.
-/

namespace Implementation.Substitutions

open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Substitutions Foundations.Substitutions.Semantics
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.ParryReturn
open Foundations.Substitutions.Dynamics.ExactQCarrier

theorem parry_constructor_constant_ne_zero (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    zcoeff (universalSourceConstructor parrySchema o l p).ring.relation 0 ≠ 0 := by
  exact_mod_cast p.rel0_neg_ne

noncomputable def parryPowerBasisStable (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) : QNativeStableFactor (derivedSubstitution (parrySchema.at o l) p) :=
  weightedPowerBasisStableFactor p.domain p.law (parry_constructor_constant_ne_zero o l p)
    (finAlphabetTable (p.scan.N)) (derivedSubstitution (parrySchema.at o l) p) p.weight
    (p.derived_weightTransport o l)

@[simp] theorem parryPowerBasisStable_space (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) : (parryPowerBasisStable o l p).Space = (Fin p.1.length → ℝ) := rfl

theorem parryPowerBasisStable_point (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) (x : Foundations.Substitutions.Dynamics.StrandLattice (Fin (p.scan.N))) :
    (parryPowerBasisStable o l p).exact.point x =
      Foundations.Spectral.RationalLyapunov.powerBasisStableProjection p.domain
        (weightedRealState ⟨p.1.length,p.1.map Neg.neg⟩
          (finAlphabetTable (p.scan.N)) p.weight x) := rfl

theorem parryPowerBasisStable_bounded (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) (b : Fin (p.scan.N)) :
    Bornology.IsBounded ((parryPowerBasisStable o l p).exact.qImage b) :=
  weightedPowerBasisStableFactor_bounded p.domain p.law (parry_constructor_constant_ne_zero o l p)
    (finAlphabetTable (p.scan.N)) (derivedSubstitution (parrySchema.at o l) p) p.weight
    (p.derived_weightTransport o l) b

theorem parry_constructor_rank_pos (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) :
    0 < (universalSourceConstructor parrySchema o l p).ring.rank := p.pos

theorem parry_constructor_constant_ne_zero_ring (o : parrySchema.Outer)
    (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    zcoeff (universalSourceConstructor parrySchema o l p).ring.relation 0 ≠ 0 :=
  parry_constructor_constant_ne_zero o l p

/-- The local factor of the Parry Boundary: the product over the primes dividing `|rel₀|`. -/
noncomputable def parryLocalFactor (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) :
    QNativeLocalFieldRealization
      (betaFamily (universalSourceConstructor parrySchema o l p).ring)
      (betaLocal (universalSourceConstructor parrySchema o l p).ring) :=
  betaLocalFactor _ (parry_constructor_rank_pos o l p) (parry_constructor_constant_ne_zero_ring o l p)

theorem parryLocalFactor_bounded (o : parrySchema.Outer) (l : parrySchema.LawParam o)
    (p : ParrySourceParam) (b : Fin (p.scan.N)) :
    Bornology.IsBounded
      (((parryLocalFactor o l p).exactQRealization
        (betaFamily (universalSourceConstructor parrySchema o l p).ring)
        (finAlphabetTable (p.scan.N)) p.weight (p.derived_weightTransport o l)).qImage b) := by
  let R := (universalSourceConstructor parrySchema o l p).ring
  have h := betaLocal_bounded_image R
    (latticePowerBasisVector R.rank (finAlphabetTable (p.scan.N)) p.weight ''
      exactQ (derivedSubstitution (parrySchema.at o l) p) b)
  change Bornology.IsBounded ((fun x i => betaPoint R
    (latticePowerBasisVector R.rank (finAlphabetTable (p.scan.N)) p.weight x) i) ''
      exactQ (derivedSubstitution (parrySchema.at o l) p) b)
  simpa only [Set.image_image, Function.comp_apply] using h

/-- **The Boundary certificate of the Parry constructor, from the relation alone**: the
finite places are the primes dividing `|rel₀|` (none for a unit `β`), derived from the
ring.  No prime or place index is an argument. -/
noncomputable def parryBoundaryClosed
    (o : parrySchema.Outer) (l : parrySchema.LawParam o) (p : ParrySourceParam) :
    ConstructorSemanticCertificate parrySchema o l p
      (betaLocal (universalSourceConstructor parrySchema o l p).ring) where
  alphabetTable := finAlphabetTable (p.scan.N)
  weight := p.weight
  reachabilityLaw := parrySchema_reachability o l p
  expansionLaw := parrySchema_expansion o l p
  places := betaPlaces (universalSourceConstructor parrySchema o l p).ring
  weight_valid := p.derived_weightTransport o l
  places_valid := betaFamily_valid _
  mtData := carrierMTRepresentation_of_factor_bounds
    (betaFamily (universalSourceConstructor parrySchema o l p).ring) (p.perronData o l)
    (finAlphabetTable (p.scan.N)) p.weight (p.derived_weightTransport o l)
    (parryPowerBasisStable o l p) (parryLocalFactor o l p)
    (parryPowerBasisStable_bounded o l p) (parryLocalFactor_bounded o l p)
  expanding := p.expanding o l
  places_power_valid := betaFamily_powerValid _
  places_strict_contract := betaFamily_strictContractive _
  places_cofinal := betaFamily_cofinal _
  separating_place := fun h => ⟨0, h⟩
  gammaDual := parryGammaDual (derivedSubstitution (parrySchema.at o l) p)
    (parrySchema.basis o l p) (finAlphabetTable (p.scan.N)) p.weight
    (p.perronData o l) (p.expanding o l)
  gammaLowerFaces := parryGammaLowerFaces p.scan_pos
    (derivedSubstitution (parrySchema.at o l) p) (parrySchema.basis o l p)
    (finAlphabetTable (p.scan.N)) p.weight (p.perronData o l) (p.expanding o l)
  gammaDescent := p.gammaDescent o l
  coincidenceBound := p.coincidenceBound
  coincidenceBound_spec := parrySchema_boundedCoincidence o l p

end Implementation.Substitutions
