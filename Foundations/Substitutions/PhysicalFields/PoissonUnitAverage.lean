import Foundations.Substitutions.PhysicalFields.BoundedPrimitiveCauchy
import Foundations.Substitutions.PhysicalFields.ActualCauchySummability

/-! Universal one-endpoint spatial averaging estimate. The integrated
positive Poisson kernel on a unit time interval is controlled by its
height-one endpoint weight with O(1/y), uniformly in the endpoint.
This is a kernel estimate for ALL endpoints, not a substitution example. -/
namespace PoissonUnitAverage
open MeasureTheory BoundedPrimitiveCauchy ActualCauchySummability
open scoped ENNReal
noncomputable section

def unitTime : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)

instance unitTime_probability : IsProbabilityMeasure unitTime := by
  constructor
  simp [unitTime]

def average (f : ℝ → ℝ) : ℝ := ∫ t, f t ∂unitTime

theorem unitTime_mem : ∀ᵐ t ∂unitTime, t ∈ Set.Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem weighted_poisson_on_unit (r y t : ℝ) (hy : 0 < y) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1+r^2)*poisson r y t ≤ 2+3*poisson r y t := by
  have hd : 0 < (t-r)^2+y^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  have ht2 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hs : r^2 ≤ 2*(t-r)^2+2 := by nlinarith [sq_nonneg (2*t-r)]
  change (1+r^2)/((t-r)^2+y^2) ≤ 2+3/((t-r)^2+y^2)
  calc
    _ ≤ (2*((t-r)^2+y^2)+3)/((t-r)^2+y^2) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg y]) hd.le
    _ = _ := by field_simp <;> ring

theorem average_poisson_integrable (r y : ℝ) (hy : y ≠ 0) : Integrable (poisson r y) unitTime :=
  (poisson_integrable r y hy).integrableOn

theorem average_poisson_le_total (r y : ℝ) (hy : 0 < y) : average (poisson r y) ≤ Real.pi/y := by
  have h : average (poisson r y) ≤ ∫ t : ℝ, poisson r y t :=
    setIntegral_le_integral (poisson_integrable r y (ne_of_gt hy))
      (ae_of_all _ (fun t => by unfold poisson; positivity))
  rw [poisson_integral r y hy] at h
  exact h

/-- Integrating first gains one height power over the pointwise peak.
The height-one weight makes the bound summable over all actual endpoints. -/
theorem average_poisson_weighted_bound (r y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    average (poisson r y) ≤ ((2+3*Real.pi)/y)*(1+r^2)⁻¹ := by
  have hi := average_poisson_integrable r y (ne_of_gt hy)
  have hb : ∀ᵐ t ∂unitTime, (1+r^2)*poisson r y t ≤ 2+3*poisson r y t := by
    filter_upwards [unitTime_mem] with t ht
    exact weighted_poisson_on_unit r y t hy ⟨ht.1.le,ht.2⟩
  have hIntegral := integral_mono_ae (hi.const_mul (1+r^2))
    ((integrable_const 2).add (hi.const_mul 3)) hb
  change (∫ t, (1+r^2)*poisson r y t ∂unitTime) ≤ ∫ t, 2+3*poisson r y t ∂unitTime at hIntegral
  rw [integral_const_mul,integral_add (integrable_const 2) (hi.const_mul 3),integral_const_mul] at hIntegral
  have hstep : (1+r^2)*average (poisson r y) ≤ 2+3*average (poisson r y) := by
    simpa only [average,integral_const,probReal_univ,one_smul] using hIntegral
  have htotal := average_poisson_le_total r y hy
  have hnum : 2+3*(Real.pi/y) ≤ (2+3*Real.pi)/y := by
    apply (le_div_iff₀ hy).mpr
    have he : (2+3*(Real.pi/y))*y=2*y+3*Real.pi := by field_simp <;> ring
    rw [he]
    linarith
  change average (poisson r y) ≤ ((2+3*Real.pi)/y)/(1+r^2)
  apply (le_div_iff₀ (by positivity : 0 < 1+r^2)).mpr
  nlinarith

theorem kernel_norm_eq_poisson (r y t : ℝ) : ‖kernel t y r‖=poisson r y t := by
  rw [kernel_norm]
  unfold poisson
  congr 1
  ring

#print axioms unitTime_probability
#print axioms weighted_poisson_on_unit
#print axioms average_poisson_integrable
#print axioms average_poisson_le_total
#print axioms average_poisson_weighted_bound
#print axioms kernel_norm_eq_poisson
end
end PoissonUnitAverage
