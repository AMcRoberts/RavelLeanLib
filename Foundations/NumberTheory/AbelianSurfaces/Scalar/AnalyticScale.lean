/- Ravel Project, various models
Weight-two dilation of actual normalized analytic periods.
No differentiability, tangent, or growth data in the input. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AnalyticOrbit
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodWindow
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField MeasureTheory
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)
    {K : Subgroup (FinitePart F)} (f : analyticSections K) (op : IsOpen (K : Set (FinitePart F)))
    (φ : Ambient F → ℂ) (η : Global F →* ℂ) (cη : Continuous η)
    (lift : ∀ y : Global F, φ (QuotientGroup.mk y) = adelic K f.val y⁻¹ / η y⁻¹)

include op cη lift in
theorem reading_continuous : Continuous φ := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  have eq : φ ∘ QuotientGroup.mk = fun x : Global F => adelic K f.val x⁻¹ / η x⁻¹ :=
    funext lift
  rw [eq]
  exact ((Discrete.adelic_cont K f op).comp continuous_inv).div (cη.comp continuous_inv)
    (fun g => ((Group.isUnit g⁻¹).map η).ne_zero)

variable [∀ r, MeasurableSpace (Orbit F r)] [∀ r, BorelSpace (Orbit F r)]
    [∀ r, CompactSpace (Orbit F r)] (ν : ∀ r, Measure (Orbit F r))
    [∀ r, IsProbabilityMeasure (ν r)] (r : Parabolic)
    [MeasurableConstSMul (radical F r) (Orbit F r)]
    [SMulInvariantMeasure (radical F r) (Orbit F r) (ν r)]

set_option maxHeartbeats 800000 in
include op cη lift in
theorem analytic_scale (g : Global F) (t : ℝ) (ht : 0 < t) :
    constantTerm ν φ r (g * expand hv (-Real.log t)) = (t:ℂ)^2 * constantTerm ν φ r g := by
  obtain ⟨cd,df⟩ := regular_dilation hv f op r φ η cη lift g
  have slideReg (s a b : ℝ) := regular_slide hv f op r φ η cη lift (dilated hv g s) a b
  refine period_of_frame hv ν r φ (reading_continuous f op φ η cη lift) g
    (slope r φ (dilated hv g)) cd df
    (fun s => slope r φ (slide hv (dilated hv g s) 1 0))
    (fun s => slope r φ (slide hv (dilated hv g s) 0 1))
    (fun s => (slideReg s 1 0).1) (fun s => (slideReg s 0 1).1) ?_ ?_ ?_ t ht
  · intro s z x
    have h := (slideReg s 1 0).2 z x
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      congrArg (fun u => sample r φ u x) (slide_a hv _ r y).symm)
  · intro s z x
    have h := (slideReg s 0 1).2 z x
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      congrArg (fun u => sample r φ u x) (slide_b hv _ r y).symm)
  · intro s x
    have e : slope r φ (dilated hv g) s x =
        slope r φ (dilated hv (dilated hv g s)) 0 x := by
      apply (df s x).unique
      apply shift_deriv s
      have h := (regular_dilation hv f op r φ η cη lift (dilated hv g s)).2 0 x
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
        congrArg (fun u => sample r φ u x) (dilated_shift hv g s y))
    rw [e]
    exact quotient_jet hv f r φ η lift (dilated hv g s) x

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
