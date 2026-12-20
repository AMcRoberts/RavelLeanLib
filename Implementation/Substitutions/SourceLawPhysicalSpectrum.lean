import Implementation.Substitutions.SourceLawPureDiscreteSpectrum
import Foundations.Substitutions.Laws.ExecutableSourceCoverage
import Implementation.Substitutions.SourceTilingConfigurations
import Implementation.Substitutions.SourceBroadModelPhysicalBridge
import Implementation.Substitutions.ParrySingletonSolenoidFactor
import Foundations.Substitutions.Geometry.SpectralFactor
import Foundations.Substitutions.Geometry.MeasureSpectralFactor
import Foundations.Substitutions.Geometry.FlowRealization

/-! Law-level composition on the legal physical tiling system.

Source coverage and physical-factor coverage are separate producer contracts.
The physical profile is defined by literal endpoint translation on `PhysicalTiling`.
A spectral factor may pass through the broad adelic compact model and may discard
model characters. No configuration inverse to the full companion solenoid is required.
-/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Substitutions.Geometry Foundations.Substitutions.Semantics
open Foundations.FiniteAdelicCarrier.Executable MeasureTheory
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

instance physicalTilingMeasurableSpace (p : ParrySourceParam) :
    MeasurableSpace (PhysicalTiling p) := borel (PhysicalTiling p)

instance physicalTilingBorelSpace (p : ParrySourceParam) :
    BorelSpace (PhysicalTiling p) := ⟨rfl⟩

/-! The consumer is the general one (`SpectralSource`, `SpectralComponent`, `Realization` in
`Foundations.Substitutions.Geometry.FlowRealization`), with any source and any target flow.
What follows is the default configuration only: source = companion solenoid of the row along
its Perron direction, target = the row's physical tiling flow.  Another matrix or eigendirection
is a different `CompanionSolenoid.spectralSource`, not a different consumer. -/

/-- Default source: the row's companion solenoid along the Perron direction. -/
noncomputable abbrev rowSource (p : ParrySourceParam) :=
  CompanionSolenoid.spectralSource (companion p) (direction p)

/-- The Koopman profile of physical translation (the general `flowProfile`). -/
noncomputable abbrev physicalTranslationProfile (p : ParrySourceParam)
    (μ : Measure (PhysicalTiling p))
    (preserving : ∀ t, MeasurePreserving ((physicalTilingFlow p).act t) μ μ) :=
  flowProfile (physicalTilingFlow p) μ preserving

/-- Default-configuration spectral component. -/
abbrev PhysicalSpectrumComponent (p : ParrySourceParam) :=
  SpectralComponent (rowSource p) (physicalTilingFlow p)

/-- Default-configuration realization data. -/
abbrev PhysicalRealizationData (p : ParrySourceParam) :=
  Realization (rowSource p) (physicalTilingFlow p)

/-- Connect the existing broad legal realization to the spectral producer.
Physical equivariance follows from the already-proved tile-set flow identities;
it is not supplied as an additional physical-system hypothesis. -/
noncomputable def PhysicalRealizationData.ofBroadModel (p : ParrySourceParam)
    (produce : PhaseSpace p → BroadModelPhysicalRealization p)
    (measurable : Measurable (fun z => broadModelToPhysical p (produce z)))
    (modelTranslation : ∀ t, ∀ᵐ z ∂CompanionSolenoid.haar (companion p),
      (produce ((flow p).act t z)).model =
        (sourceCompactModelFlow p).act t (produce z).model) : PhysicalRealizationData p where
  realize z := broadModelToPhysical p (produce z)
  measurable := measurable
  flow_measurable t := (physicalTranslate_continuous p t).measurable
  translation t := by
    filter_upwards [modelTranslation t] with z hz
    apply physicalTileSet_injective p
    change physicalTileSet p (produce ((flow p).act t z)).physical =
      physicalTileSet p ((physicalTilingFlow p).act t (produce z).physical)
    rw [(produce ((flow p).act t z)).realizes, hz,
      sourceCompactModelTileSet_flow, physicalTileSet_flow, (produce z).realizes]

/-- The existing inverse hierarchy address, projected to its actual level-zero
physical tiling. The hierarchy is not substituted for the physical flow. -/
noncomputable def singletonPhysicalRealization (p : ParrySourceParam) (hN : p.scan.N = 1) :
    PhysicalRealizationData p where
  realize z := (singletonHierarchyInverse p hN z).coord 0
  measurable := ((singleton_hierarchy_coord_continuous p hN 0).comp
    (singletonHierarchyInverse_continuous p hN)).measurable
  flow_measurable t := (physicalTranslate_continuous p t).measurable
  translation t := Filter.Eventually.of_forall fun z => by
    have h := singleton_level_translation p hN t (singletonHierarchyInverse p hN z) 0
    simp only [pow_zero, inv_one, one_mul] at h
    have hi : (singletonHierarchyFlow p hN).act t (singletonHierarchyInverse p hN z) =
        singletonHierarchyInverse p hN ((flow p).act t z) := by
      change singletonHierarchyInverse p hN ((flow p).act t
        (singletonHierarchyFactor p hN (singletonHierarchyInverse p hN z))) = _
      rw [show singletonHierarchyFactor p hN (singletonHierarchyInverse p hN z) = z from
        (singletonHierarchyEquiv p hN).apply_symm_apply z]
    simp only [hi] at h
    exact h

/-- A literal eigenfunction on the unmarked physical tiling, with integer frequency. -/
noncomputable def singletonPhysicalCharacter (p : ParrySourceParam) (hN : p.scan.N = 1)
    (m : ℤ) (C : PhysicalTiling p) : ℂ :=
  fourier m (singletonOrigin p hN C)

theorem singletonPhysicalCharacter_translation (p : ParrySourceParam) (hN : p.scan.N = 1)
    (m : ℤ) : IsFlowEigenfunction (physicalTilingFlow p) (m : ℝ)
      (singletonPhysicalCharacter p hN m) := by
  intro t C
  unfold singletonPhysicalCharacter
  rw [singleton_origin_translation]
  generalize singletonOrigin p hN C = a
  induction a using Quotient.inductionOn with
  | h a =>
    rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply]
    unfold circleCharacter
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem singletonPhysicalCharacter_seed_value (p : ParrySourceParam) (hN : p.scan.N = 1)
    (m : ℤ) (seed : PhaseSeedCode) :
    singletonPhysicalCharacter p hN m
      ((singletonPhysicalRealization p hN).realize (seedPhase p seed)) =
      Complex.exp (2*Real.pi*Complex.I*((m : ℚ)*seedState p seed 0 (singletonBasisIndex p) : ℝ)) := by
  change fourier m (singletonOrigin p hN
    (singletonTiling p hN ((seedPhase p seed).coord 0 (singletonBasisIndex p)))) = _
  rw [show singletonOrigin p hN (singletonTiling p hN _) = _ from
    (singletonCircleEquiv p hN).apply_symm_apply _]
  change fourier m (((seedState p seed 0 (singletonBasisIndex p)) : ℝ) : UnitAddCircle) = _
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

#print axioms PhysicalRealizationData.ofBroadModel
#print axioms singletonPhysicalRealization

/-- Coverage of the physical producer on the same source that classification materializes. -/
def PhysicalComponentCoverage (provided : Law) : Prop :=
  ∀ p : ParrySourceParam, provided p.rel → Nonempty (PhysicalSpectrumComponent p)

/-- Intrinsic physical-producer coverage: every already-admissible source
has physical output. No supplied classification name or runtime settings occur. -/
def PhysicalProducerCoverage : Prop :=
  ∀ p : ParrySourceParam, Nonempty (PhysicalSpectrumComponent p)

/-- An intrinsic producer serves every supplied law on its checked source domain. -/
theorem physicalComponentCoverage_of_producer (provided : Law)
    (produce : PhysicalProducerCoverage) : PhysicalComponentCoverage provided :=
  fun p _ => produce p

/-- Coverage of the geometric physical producer, on every row admitted by the supplied law. -/
def PhysicalRealizationCoverage (provided : Law) : Prop :=
  ∀ p : ParrySourceParam, provided p.rel → Nonempty (PhysicalRealizationData p)

/-- Physical-producer coverage flows to spectral-component coverage without assuming spectrum,
character completeness, measure invariance, or an inverse to the model. -/
theorem physicalComponentCoverage_of_realizationCoverage
    (provided : Law) (coverage : PhysicalRealizationCoverage provided) :
    PhysicalComponentCoverage provided := by
  intro p admitted
  obtain ⟨realization⟩ := coverage p admitted
  exact ⟨realization.spectrumComponent⟩

#print axioms physicalComponentCoverage_of_realizationCoverage

/-- The combined conclusion carries the actual physical system and its complete character images. -/
structure PhysicalLawConclusion (rel : List ℤ) where
  source : ParrySourceParam
  source_relation : source.rel = rel
  physical : PhysicalSpectrumComponent source
  geometric : LawConclusion parrySchema () () source
    (Implementation.Substitutions.parryCarrier source)
  spectrum : PureDiscreteSpectra physical.profile
  eigenfunctions : ∀ r, physical.eigenfunction r = 0 ∨
    physical.profile.IsEigenfunction (physical.eigenfunction r)
  complete : (Submodule.span ℂ (Set.range physical.eigenfunction)).topologicalClosure = ⊤

def physicalLawConclusionOfComponents (p : ParrySourceParam)
    (C : PhysicalSpectrumComponent p) : PhysicalLawConclusion p.rel where
  source := p
  source_relation := rfl
  physical := C
  geometric := Implementation.Substitutions.parry_lawConclusion p
  spectrum := C.pureDiscrete
  eigenfunctions := C.eigenfunction_correct
  complete := C.eigenfunctions_complete

/-- The existing singleton address constructor supplies an actual physical row conclusion. -/
noncomputable def singletonPhysicalLawConclusion (p : ParrySourceParam) (hN : p.scan.N = 1) :
    PhysicalLawConclusion p.rel :=
  physicalLawConclusionOfComponents p (singletonPhysicalRealization p hN).spectrumComponent

#print axioms singletonPhysicalLawConclusion
#print axioms singletonPhysicalCharacter_translation
#print axioms singletonPhysicalCharacter_seed_value

/-- Coverage propagates through the composition of source and physical producers. -/
theorem coveredLaw_physicalConclusion
    (provided : Law) (sourceCoverage : ParrySourceParam.Covers provided)
    (physicalCoverage : PhysicalComponentCoverage provided)
    (rel : List ℤ) (hrel : provided rel) : Nonempty (PhysicalLawConclusion rel) := by
  obtain ⟨p, hp⟩ := (ParrySourceParam.stage_exists_iff_sourceLaw rel).2
    (sourceCoverage rel hrel)
  subst rel
  obtain ⟨C⟩ := physicalCoverage p hrel
  exact ⟨physicalLawConclusionOfComponents p C⟩

/-- Eventual materialization uses the physical producer on the classifier's actual source. -/
theorem coveredLaw_eventually_physicalConclusion
    (provided : Law) (sourceCoverage : ParrySourceParam.Covers provided)
    (physicalCoverage : PhysicalComponentCoverage provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ N, ∀ M, N ≤ M →
      ∃ (inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩)
        (hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .ok inv)
        (certificate : GreedyBoundCertificate rel) (checked : certificate.check = true),
        classifyRelation rel M = .certified certificate checked ∧
        let p := ParrySourceParam.ofCertified rel inv hinv certificate checked
        ∃ C : PhysicalSpectrumComponent p,
          PureDiscreteSpectra C.profile ∧
          (∀ r, C.eigenfunction r = 0 ∨ C.profile.IsEigenfunction (C.eigenfunction r)) ∧
          (Submodule.span ℂ (Set.range C.eigenfunction)).topologicalClosure = ⊤ := by
  obtain ⟨inv, hinv, certificate, checked⟩ := sourceCoverage rel hrel
  obtain ⟨N, hN⟩ := sourceLaw_eventually_certified rel (sourceCoverage rel hrel)
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨certificate, checked, hclass⟩ := hN M hM
  let p := ParrySourceParam.ofCertified rel inv hinv certificate checked
  obtain ⟨C⟩ := physicalCoverage p hrel
  exact ⟨inv, hinv, certificate, checked, hclass, C,
    C.pureDiscrete, C.eigenfunction_correct, C.eigenfunctions_complete⟩

/-- The law says that every methodology supplies its semantic output on its admitted rows. -/
structure CoveredPhysicalMethodologies (provided : Law) : Prop where
  source : ParrySourceParam.Covers provided
  physical : PhysicalComponentCoverage provided

/-- Coverage of the final methodology is scoped solely to rows admitted by the supplied law. -/
def FinalPhysicalMethodCovered (provided : Law) : Prop :=
  ∀ rel, provided rel → Nonempty (PhysicalLawConclusion rel)

/-- Covered constituent methodologies compose to a covered final methodology. -/
theorem finalPhysicalMethodCovered_of_methodologies
    (provided : Law) (methods : CoveredPhysicalMethodologies provided) :
    FinalPhysicalMethodCovered provided :=
  fun rel hrel => coveredLaw_physicalConclusion provided methods.source methods.physical rel hrel

/-- A final physical conclusion necessarily carries the successful source output. -/
theorem PhysicalLawConclusion.sourceLaw {rel : List ℤ} (C : PhysicalLawConclusion rel) :
    ParrySourceParam.SourceLaw rel := by
  rw [← C.source_relation]
  exact C.source.sourceLaw

/-- The negative control flows through the semantic final methodology, independent of settings. -/
theorem finalPhysicalMethod_not_covered_permissive :
    ¬ FinalPhysicalMethodCovered Law.permissive := by
  intro hcover
  obtain ⟨C⟩ := hcover [0] trivial
  exact ParrySourceParam.not_sourceLaw_zero C.sourceLaw

/-- Consequently all methodologies cannot show coverage for the permissive law. -/
theorem methodologies_not_covered_permissive :
    ¬ CoveredPhysicalMethodologies Law.permissive := by
  intro hmethods
  exact finalPhysicalMethod_not_covered_permissive
    (finalPhysicalMethodCovered_of_methodologies Law.permissive hmethods)

/-- Explicit coverage of the exact constituent methods. The physical artifact is encoded
producer output; its interpretation supplies the physical component's structural data. -/
structure CoveredExactPhysicalMethodologies (provided : Law) where
  Artifact : ParrySourceParam → Type
  physicalMethod : ExactMethod (Σ rel : List ℤ, ParrySourceParam)
    (fun input => Artifact input.2) ℕ
  interpret : ∀ input artifact, physicalMethod.valid input artifact →
    PhysicalSpectrumComponent input.2
  sourceCoverage : ParrySourceParam.Covers provided
  physicalCoverage : physicalMethod.Covers
    (fun input => provided input.1 ∧ checkedSourceMethod.valid input.1 input.2)

namespace CoveredExactPhysicalMethodologies
variable {provided : Law} (methods : CoveredExactPhysicalMethodologies provided)

/-- Runtime settings affect this exact execution only; they never restrict the law. -/
def method := checkedSourceMethod.chain methods.physicalMethod

/-- Chain the actual producers' finite-completion witnesses. -/
theorem finiteCompletion : methods.method.Covers provided :=
  checkedSourceMethod.chain_covered methods.physicalMethod provided
    (checkedSourceMethod_covered provided methods.sourceCoverage) methods.physicalCoverage

/-- Correctness of the checked outputs gives the semantic physical conclusion for that row. -/
theorem semanticOfValid (rel : List ℤ)
    (output : Σ source : ParrySourceParam, methods.Artifact source)
    (valid : methods.method.valid rel output) : Nonempty (PhysicalLawConclusion rel) := by
  obtain ⟨sourceValid, physicalValid⟩ := valid
  change output.1.rel = rel at sourceValid
  let component := methods.interpret ⟨rel, output.1⟩ output.2 physicalValid
  have conclusion := physicalLawConclusionOfComponents output.1 component
  rw [← sourceValid]
  exact ⟨conclusion⟩

/-- Law-level conclusion: every admitted row has a finite exact execution and the semantic
physical conclusion. There is no user-selected runtime budget in this theorem. -/
theorem conclusionAvailableInFiniteTime :
    ∀ rel, provided rel → ∃ settings output,
      methods.method.execute rel settings = some output ∧
        Nonempty (PhysicalLawConclusion rel) :=
  methods.method.conclusion_of_coverage provided
    (fun rel => Nonempty (PhysicalLawConclusion rel)) methods.finiteCompletion methods.semanticOfValid

/-- Exact materialization plus semantics, or more computation plus the same semantics. -/
def run (rel : List ℤ) (admitted : provided rel) (settings : ℕ × ℕ) :=
  methods.method.runCovered provided (fun rel => Nonempty (PhysicalLawConclusion rel))
    methods.finiteCompletion methods.semanticOfValid rel admitted settings

end CoveredExactPhysicalMethodologies

/-- The permissive negative control propagates through the exact producer coverage contracts. -/
theorem exactMethodologies_not_covered_permissive :
    ¬ Nonempty (CoveredExactPhysicalMethodologies Law.permissive) := by
  rintro ⟨methods⟩
  exact ParrySourceParam.not_sourceCoverage_permissive methods.sourceCoverage

#print axioms CoveredExactPhysicalMethodologies.conclusionAvailableInFiniteTime
#print axioms exactMethodologies_not_covered_permissive

#print axioms finalPhysicalMethodCovered_of_methodologies
#print axioms finalPhysicalMethod_not_covered_permissive

#print axioms coveredLaw_physicalConclusion
#print axioms coveredLaw_eventually_physicalConclusion
end Implementation.Substitutions.SourceCoordinates
