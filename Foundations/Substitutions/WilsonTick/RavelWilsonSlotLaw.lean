import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Foundations.Substitutions.WilsonTick.RavelWilsonSlotBalance
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace Foundations.Logic.Survival.SlotBalance
open MeasureTheory Filter Topology
noncomputable section
/-- The reference readings enter only through this sign law. A linear
combination of centered columns that is nonnegative on the support has
zero expectation and hence vanishes on every point of the support. -/
theorem support_balance {Ω I : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [HereditarilyLindelofSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → I → ℂ) (hf : Continuous f)
    (L : (I → ℂ) →ₗ[ℝ] ℝ)
    (sign : ∀ x ∈ μ.support, 0 ≤ L (f x - fun i => ∫ U, f U i ∂μ)) :
    ∀ x ∈ μ.support, L (f x - fun i => ∫ U, f U i ∂μ) = 0 := by
  let t := fun i => ∫ U, f U i ∂μ
  let H : (I → ℂ) →L[ℝ] ℝ := L.toContinuousLinearMap
  let D := fun x => f x - t
  have hc : Continuous D := hf.sub continuous_const
  have int : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have avg : (∫ x, f x ∂μ) = t := by
    funext i
    exact eval_integral (f := f) (fun j => (continuous_apply j).comp hf |>.integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)) i
  have zero : (∫ x, D x ∂μ) = 0 := by
    rw [show D = fun x => f x - t from rfl,integral_sub int (integrable_const _),avg,
      integral_const,probReal_univ,one_smul,sub_self]
  have nonneg : 0 ≤ᵐ[μ] fun x => H (D x) := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact sign x hx
  have c := H.continuous.comp hc
  have van : (∫ x, H (D x) ∂μ) = 0 := by
    rw [H.integral_comp_comm (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),zero,map_zero]
  intro x hx
  change H (D x) = 0
  by_contra bad
  have hpos : 0 < μ (Function.support (fun y => H (D y))) :=
    (Measure.mem_support_iff_forall x).mp hx _ (c.continuousAt.eventually_ne bad)
  exact (integral_pos_iff_support_of_nonneg_ae nonneg
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) |>.mpr hpos).ne' van

/-- A centered column cannot have one strict sign. -/
theorem signed_witness {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [HereditarilyLindelofSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Continuous f) :
    ∃ x ∈ μ.support, f x ≤ ∫ y, f y ∂μ := by
  let F := fun x (_ : Unit) => (f x : ℂ)
  let L : (Unit → ℂ) →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (LinearMap.proj ())
  have val (x) : L (F x - fun i => ∫ U, F U i ∂μ) = f x - ∫ y, f y ∂μ := by
    change ((f x : ℂ) - ∫ U, (f U : ℂ) ∂μ).re = _
    rw [integral_complex_ofReal,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  by_contra absent
  have pos (x) (hx : x ∈ μ.support) : 0 < L (F x - fun i => ∫ U, F U i ∂μ) := by
    rw [val,sub_pos]
    exact lt_of_not_ge fun h => absent ⟨x,hx,h⟩
  obtain ⟨x,hx⟩ := Measure.nonempty_support (μ := μ) (NeZero.ne _)
  exact (pos x hx).ne' (support_balance μ F
    (continuous_pi fun _ => Complex.continuous_ofReal.comp hf) L (fun y hy => (pos y hy).le) x hx)

end
end Foundations.Logic.Survival.SlotBalance
