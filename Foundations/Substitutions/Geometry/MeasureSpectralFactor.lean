import Foundations.Substitutions.Geometry.SpectralFactorPullback
import Foundations.Substitutions.Geometry.SpectralUnitaryTransfer

/-! A measurable physical realization transports the model measure and gives
an actual physical spectral factor. Translation compatibility may hold almost
everywhere, allowing boundary choices without narrowing the covered law. -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory
open Foundations.FiniteAdelicCarrier.Executable

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Invariance of the physical measure follows from the realization and model invariance. -/
theorem measurePreserving_of_semiconjugacy_ae
    (μ : Measure X) (ν : Measure Y) (T : X → X) (S : Y → Y) (f : X → Y)
    (hf : MeasurePreserving f μ ν) (hT : MeasurePreserving T μ μ)
    (hS : Measurable S) (equivariant : (f ∘ T) =ᵐ[μ] (S ∘ f)) :
    MeasurePreserving S ν ν := by
  refine ⟨hS, ?_⟩
  calc
    Measure.map S ν = Measure.map S (Measure.map f μ) := by rw [hf.map_eq]
    _ = Measure.map (S ∘ f) μ := Measure.map_map hS hf.measurable
    _ = Measure.map (f ∘ T) μ := Measure.map_congr equivariant.symm
    _ = ν := (hf.comp hT).map_eq

/-- Pullback respects actual time actions even when the realization has boundary exceptions. -/
theorem lpPullback_translation_ae (μ : Measure X) (ν : Measure Y)
    (T : RealFlow X) (S : RealFlow Y) (f : X → Y)
    (hf : MeasurePreserving f μ ν) (t : ℝ)
    (hT : MeasurePreserving (T.act t) μ μ)
    (hS : MeasurePreserving (S.act t) ν ν)
    (equivariant : (f ∘ T.act t) =ᵐ[μ] (S.act t ∘ f)) (v : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving (T.act t) hT (Lp.compMeasurePreserving f hf v) =
      Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving (S.act t) hS v) := by
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (hf.comp hT),
    Lp.coeFn_compMeasurePreserving v (hS.comp hf), equivariant] with x hleft hright heq
  rw [hleft, hright]
  simpa only [Function.comp_apply] using congrArg v heq

/-- Construct the Hilbert factor from the geometric producer's measurable realization.
The supplied profile identities tie the conclusion to the actual source and physical actions. -/
noncomputable def measureSpectralFactor
    (μ : Measure X) (ν : Measure Y) (T : RealFlow X) (S : RealFlow Y) (f : X → Y)
    (hf : MeasurePreserving f μ ν)
    (hT : ∀ t, MeasurePreserving (T.act t) μ μ)
    (hS : ∀ t, MeasurePreserving (S.act t) ν ν)
    (equivariant : ∀ t, (f ∘ T.act t) =ᵐ[μ] (S.act t ∘ f))
    (P : SpectralProfile (Multiplicative ℝ) (Lp ℂ 2 μ))
    (Q : SpectralProfile (Multiplicative ℝ) (Lp ℂ 2 ν))
    (source_action : ∀ t v, P.action t v = Lp.compMeasurePreserving (T.act t.toAdd) (hT t.toAdd) v)
    (physical_action : ∀ t v, Q.action t v = Lp.compMeasurePreserving (S.act t.toAdd) (hS t.toAdd) v) :
    SpectralFactor P Q :=
  SpectralFactor.ofIsometricPullback P Q (Lp.compMeasurePreservingₗᵢ ℂ f hf) (by
    intro t v
    change Lp.compMeasurePreserving f hf (Q.action t v) =
      P.action t (Lp.compMeasurePreserving f hf v)
    rw [source_action, physical_action]
    exact (lpPullback_translation_ae μ ν T S f hf t.toAdd (hT t.toAdd)
      (hS t.toAdd) (equivariant t.toAdd) v).symm)

#print axioms measureSpectralFactor
end Foundations.Substitutions.Geometry
