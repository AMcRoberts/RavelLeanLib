import Foundations.Substitutions.Geometry.SpectralProfile
import Foundations.NaturalExtensionDynamics

/-! Hilbert-space transfer of eigenfunctions and their dense span through
an actual unitary equivalence. This does not manufacture a degree-one
geometric factor or identify point separation with L2 completeness. -/
namespace Foundations.Substitutions.Geometry
open Topology
variable {Time H K : Type*} [Group Time]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def SpectralProfile.unitaryTransport (P : SpectralProfile Time H) (U : H ≃ₗᵢ[ℂ] K) :
    SpectralProfile Time K where
  action t := U.toLinearEquiv.toLinearMap.comp ((P.action t).comp U.symm.toLinearEquiv.toLinearMap)
  action_one := by ext v; simp [P.action_one]
  action_mul := by intro t s; ext v; simp [P.action_mul]
  norm_preserving := by intro t v; simp [P.norm_preserving]

theorem SpectralProfile.eigenfunction_unitaryTransport (P : SpectralProfile Time H)
    (U : H ≃ₗᵢ[ℂ] K) {v : H} (hv : P.IsEigenfunction v) :
    (P.unitaryTransport U).IsEigenfunction (U v) := by
  obtain ⟨hne,χ,hχ,hv⟩ := hv
  refine ⟨?_,χ,hχ,?_⟩
  · simpa using hne
  · intro t
    change U (P.action t (U.symm (U v))) = χ t • U v
    rw [U.symm_apply_apply,hv t]
    exact U.map_smul _ _

theorem pureDiscreteSpectra_unitaryTransport (P : SpectralProfile Time H)
    (U : H ≃ₗᵢ[ℂ] K) (hP : PureDiscreteSpectra P) :
    PureDiscreteSpectra (P.unitaryTransport U) := by
  have hd := U.surjective.denseRange.dense_image U.continuous hP
  apply hd.mono
  rintro _ ⟨v,hv,rfl⟩
  change U v ∈ Submodule.span ℂ {w | (P.unitaryTransport U).IsEigenfunction w}
  induction hv using Submodule.span_induction with
  | mem v hv => exact Submodule.subset_span (P.eigenfunction_unitaryTransport U hv)
  | zero => simp
  | add v w hv hw ihv ihw => simpa using Submodule.add_mem _ ihv ihw
  | smul c v hv ih => simpa using Submodule.smul_mem _ c ih

end Foundations.Substitutions.Geometry

namespace Foundations.Substitutions.Geometry
open MeasureTheory
open Foundations.FiniteAdelicCarrier.Executable
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The actual L2 pullback of a measure-preserving configuration/phase
correspondence. Surjectivity is proved using its inverse, not inferred from
point-separating characters. Null boundary fibres require restriction to
full-measure sets before applying this exact correspondence. -/
noncomputable def measureUnitaryPullback (μ : Measure X) (ν : Measure Y)
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) (by
    intro f
    refine ⟨Lp.compMeasurePreserving e.symm (he.symm e) f, ?_⟩
    change Lp.compMeasurePreserving e he
      (Lp.compMeasurePreserving e.symm (he.symm e) f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hcomp : (e.symm : Y → X) ∘ e = id := by
      funext x
      exact e.symm_apply_apply x
    simp only [hcomp,Lp.compMeasurePreserving_id_apply])

/-- Boundary fibres may have several configurations. A measurable inverse
almost everywhere suffices for a surjective L2 pullback; no pointwise
injectivity of the phase factor is required. -/
noncomputable def measureUnitaryPullbackAE (μ : Measure X) (ν : Measure Y)
    (f : X → Y) (g : Y → X)
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (hgf : (g ∘ f) =ᵐ[μ] id) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ f hf) (by
    intro v
    refine ⟨Lp.compMeasurePreserving g hg v, ?_⟩
    change Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg v) = v
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving v (hg.comp hf)).trans
      (hgf.mono fun x hx => congrArg v hx))

/-- The measure pullback intertwines the actual translation operators when
the geometric factor intertwines translations. The frequency is unchanged;
this is not an inflation-spectrum statement. -/
theorem lpPullback_translation (μ : Measure X) (ν : Measure Y)
    (T : RealFlow X) (S : RealFlow Y) (f : X → Y)
    (hf : MeasurePreserving f μ ν) (t : ℝ)
    (hT : MeasurePreserving (T.act t) μ μ)
    (hS : MeasurePreserving (S.act t) ν ν)
    (he : ∀ x, f (T.act t x) = S.act t (f x)) (v : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving (T.act t) hT (Lp.compMeasurePreserving f hf v) =
      Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving (S.act t) hS v) := by
  rw [← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]
  have hh : f ∘ T.act t = S.act t ∘ f := funext he
  simp only [hh]

end Foundations.Substitutions.Geometry
