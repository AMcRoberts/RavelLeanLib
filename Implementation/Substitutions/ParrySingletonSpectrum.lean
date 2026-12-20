import Implementation.Substitutions.ParrySingletonSolenoidFactor
import Implementation.Substitutions.SourceConfigurationSpectrum

/-! The integer-base (single-letter, degree-one) rows as one instance of the general
`SourceConfigurationConjugacy`: the configuration hierarchies carry the pushforward of the solenoid's
Haar measure under the exact inverse.  All spectral conclusions are the general theorems of
`ParryConfigurationSpectrum`, applied to this instance. -/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Substitutions.Geometry MeasureTheory
open Foundations.FiniteAdelicCarrier.Executable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def singletonInvariantMeasure (p : ParrySourceParam) (hN : p.scan.N = 1) :=
  singletonHierarchyMeasure p hN (CompanionSolenoid.haar (companion p))

instance singletonInvariantMeasure_probability (p : ParrySourceParam) (hN : p.scan.N = 1) :
    IsProbabilityMeasure (singletonInvariantMeasure p hN) :=
  Measure.isProbabilityMeasure_map (singletonHierarchyMeasurableEquiv p hN).symm.measurable.aemeasurable

theorem singleton_translation_invariant (p : ParrySourceParam) (hN : p.scan.N = 1) (t : ℝ) :
    MeasurePreserving ((singletonHierarchyFlow p hN).act t)
      (singletonInvariantMeasure p hN) (singletonInvariantMeasure p hN) :=
  (singleton_inverse_measurePreserving p hN _).comp
    ((CompanionSolenoid.shift_measurePreserving (companion p) (direction p) t).comp
      (singleton_factor_measurePreserving p hN _))

/-- The integer-base conjugacy: an exact homeomorphism of the hierarchy space with the solenoid. -/
noncomputable def singletonConjugacy (p : ParrySourceParam) (hN : p.scan.N = 1) :
    SourceConfigurationConjugacy p (SingletonTilingHierarchy p hN) where
  realFlow := singletonHierarchyFlow p hN
  μ := singletonInvariantMeasure p hN
  probability := singletonInvariantMeasure_probability p hN
  factor := singletonHierarchyFactor p hN
  inv := singletonHierarchyInverse p hN
  factor_mp := singleton_factor_measurePreserving p hN _
  inv_mp := singleton_inverse_measurePreserving p hN _
  left_inv := Filter.Eventually.of_forall fun C => (singletonHierarchyEquiv p hN).symm_apply_apply C
  factor_translation := singleton_factor_translation p hN
  translation_mp := singleton_translation_invariant p hN

end Implementation.Substitutions.SourceCoordinates
