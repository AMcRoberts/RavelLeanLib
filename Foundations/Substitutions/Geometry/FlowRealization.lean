import Foundations.Substitutions.Geometry.MeasureSpectralFactor
import Foundations.Spectral.CompanionSolenoidSpectrum

/-! # Spectral realizations of real flows (general consumer)

A *spectral source* is a probability-preserving real flow carrying a complete family of `L²`
eigenfunctions (for instance the translation flow on the solenoid of any integer matrix along
any eigendirection, `CompanionSolenoid.spectralSource`).  A *realization* of a source in a target
flow `F` is a measurable map that intertwines the flows almost everywhere.  From a realization
alone we obtain:

* the pushforward measure, which is a probability measure invariant under `F`;
* a spectral factor from the source's Koopman profile to `F`'s Koopman profile;
* pure discrete spectrum of `F`, and completeness of the transported eigenfunctions.

No tiling, substitution, or row data appears here; nothing about the target flow is assumed
beyond measurability of each time-`t` map. -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations Foundations.FiniteAdelicCarrier.Executable

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The Koopman profile of a measure-preserving real flow. -/
noncomputable def flowProfile (F : RealFlow Y) (μ : Measure Y)
    (preserving : ∀ t, MeasurePreserving (F.act t) μ μ) :
    SpectralProfile (Multiplicative ℝ) (Lp ℂ 2 μ) where
  action t := Lp.compMeasurePreservingₗ ℂ (F.act t.toAdd) (preserving t.toAdd)
  action_one := by
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving (F.act 0) _ v = v
    have he : F.act 0 = id := funext F.zero_act
    simp only [he, Lp.compMeasurePreserving_id_apply]
  action_mul := by
    intro t s
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving (F.act (t * s).toAdd) _ v =
      Lp.compMeasurePreserving (F.act t.toAdd) _ (Lp.compMeasurePreserving (F.act s.toAdd) _ v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : F.act (t * s).toAdd = F.act s.toAdd ∘ F.act t.toAdd := by
      funext x
      change F.act (t.toAdd + s.toAdd) x = _
      rw [add_comm]
      exact F.add_act _ _ _
    simp only [he]
  norm_preserving := by intro t v; exact Lp.norm_compMeasurePreserving v _

theorem flowProfile_action (F : RealFlow Y) (μ : Measure Y)
    (preserving : ∀ t, MeasurePreserving (F.act t) μ μ) (t : Multiplicative ℝ) (v : Lp ℂ 2 μ) :
    (flowProfile F μ preserving).action t v =
      Lp.compMeasurePreserving (F.act t.toAdd) (preserving t.toAdd) v := rfl

/-- A probability-preserving real flow with a complete family of `L²` eigenfunctions. -/
structure SpectralSource (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  probability : IsProbabilityMeasure μ
  flow : RealFlow X
  preserving : ∀ t, MeasurePreserving (flow.act t) μ μ
  Index : Type
  character : Index → Lp ℂ 2 μ
  eigen : ∀ r, (flowProfile flow μ preserving).IsEigenfunction (character r)
  complete : (Submodule.span ℂ (Set.range character)).topologicalClosure = ⊤

namespace SpectralSource
variable (S : SpectralSource X)

noncomputable abbrev profile := flowProfile S.flow S.μ S.preserving

/-- A complete eigenfamily gives pure discrete spectrum. -/
theorem pureDiscrete : PureDiscreteSpectra S.profile := by
  have hd : Dense ((Submodule.span ℂ (Set.range S.character)) : Set (Lp ℂ 2 S.μ)) := by
    rw [dense_iff_closure_eq]
    simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using
      congrArg SetLike.coe S.complete
  apply hd.mono
  exact Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact S.eigen r)

end SpectralSource

/-- A spectral factor of a source inside the Koopman profile of a target flow, together with the
target's invariant probability measure.  Pure discrete spectrum and completeness are derived. -/
structure SpectralComponent (S : SpectralSource X) (F : RealFlow Y) where
  μ : Measure Y
  probability : IsProbabilityMeasure μ
  preserving : ∀ t, MeasurePreserving (F.act t) μ μ
  factor : SpectralFactor S.profile (flowProfile F μ preserving)

namespace SpectralComponent
variable {S : SpectralSource X} {F : RealFlow Y} (C : SpectralComponent S F)

noncomputable abbrev profile := flowProfile F C.μ C.preserving

/-- The profile is literal translation by the target flow. -/
theorem profile_is_translation (t : Multiplicative ℝ) (u : Lp ℂ 2 C.μ) :
    C.profile.action t u = Lp.compMeasurePreserving (F.act t.toAdd) (C.preserving t.toAdd) u :=
  rfl

/-- The image of a source eigenfunction; a factor may send it to zero. -/
noncomputable abbrev eigenfunction (r : S.Index) : Lp ℂ 2 C.μ := C.factor.map (S.character r)

theorem eigenfunction_correct (r : S.Index) :
    C.eigenfunction r = 0 ∨ C.profile.IsEigenfunction (C.eigenfunction r) :=
  C.factor.image_eigenfunction_or_zero (S.eigen r)

theorem eigenfunction_of_nonzero (r : S.Index) (hne : C.eigenfunction r ≠ 0) :
    C.profile.IsEigenfunction (C.eigenfunction r) :=
  C.factor.eigenfunction_of_image_ne_zero (S.eigen r) hne

theorem eigenfunctions_complete :
    (Submodule.span ℂ (Set.range C.eigenfunction)).topologicalClosure = ⊤ :=
  C.factor.completeFamily _ S.complete

theorem pureDiscrete : PureDiscreteSpectra C.profile :=
  C.factor.pureDiscrete S.pureDiscrete

end SpectralComponent

/-- A measurable realization of a source in a target flow, equivariant almost everywhere. -/
structure Realization (S : SpectralSource X) (F : RealFlow Y) where
  realize : X → Y
  measurable : Measurable realize
  flow_measurable : ∀ t, Measurable (F.act t)
  translation : ∀ t, (realize ∘ S.flow.act t) =ᵐ[S.μ] (F.act t ∘ realize)

namespace Realization
variable {S : SpectralSource X} {F : RealFlow Y} (R : Realization S F)

/-- The target measure is the pushforward of the source measure. -/
noncomputable def measure : Measure Y := Measure.map R.realize S.μ

theorem measurePreserving : MeasurePreserving R.realize S.μ R.measure := ⟨R.measurable, rfl⟩

theorem measure_probability : IsProbabilityMeasure R.measure := by
  have := S.probability
  exact Measure.isProbabilityMeasure_map R.measurable.aemeasurable

theorem translation_preserving (t : ℝ) : MeasurePreserving (F.act t) R.measure R.measure :=
  measurePreserving_of_semiconjugacy_ae _ _ _ _ _ R.measurePreserving (S.preserving t)
    (R.flow_measurable t) (R.translation t)

/-- Every spectral obligation follows from the realization. -/
noncomputable def spectrumComponent : SpectralComponent S F where
  μ := R.measure
  probability := R.measure_probability
  preserving := R.translation_preserving
  factor := measureSpectralFactor _ _ S.flow F R.realize R.measurePreserving S.preserving
    R.translation_preserving R.translation S.profile
    (flowProfile F R.measure R.translation_preserving) (fun _ _ => rfl) (fun _ _ => rfl)

theorem pureDiscrete : PureDiscreteSpectra R.spectrumComponent.profile :=
  R.spectrumComponent.pureDiscrete

/-- Realizations agreeing almost everywhere give the same target measure. -/
theorem measure_congr {R' : Realization S F} (h : R.realize =ᵐ[S.μ] R'.realize) :
    R.measure = R'.measure :=
  Measure.map_congr h

end Realization

end Foundations.Substitutions.Geometry

namespace Foundations.Spectral.CompanionSolenoid
open MeasureTheory Foundations.Substitutions.Geometry Foundations.FiniteAdelicCarrier.Executable
variable {n : ℕ}

/-- The companion profile is the Koopman profile of the translation flow. -/
theorem profile_eq_flowProfile (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A) :
    profile A D = flowProfile (translationFlow A D) (haar A) (shift_measurePreserving A D) :=
  rfl

/-- The solenoid of any integer matrix, translated along any eigendirection, is a spectral
source; its characters are the eigenfamily. -/
noncomputable def spectralSource (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A) :
    SpectralSource (Solenoid A) where
  μ := haar A
  probability := inferInstance
  flow := translationFlow A D
  preserving := shift_measurePreserving A D
  Index := ℕ × (Fin n → ℤ)
  character := characterL2 A (haar A)
  eigen r := characterL2_eigenfunction A D r
  complete := span_charactersL2_dense A (haar A)

theorem spectralSource_profile (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A) :
    (spectralSource A D).profile = profile A D := rfl

end Foundations.Spectral.CompanionSolenoid

#print axioms Foundations.Substitutions.Geometry.Realization.pureDiscrete
#print axioms Foundations.Spectral.CompanionSolenoid.spectralSource
