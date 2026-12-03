import Foundations.Substitutions.Model.GeometryField

/-! Operational gravitational response of the coupled finite field model.
The uniform response is derived from its actual incidence Laplacian. -/
namespace Foundations.Substitutions.Model

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem geometry_constant_laplacian (source target : E → V) (weight : E → ℝ) (value : ℝ) :
    (geometryLaplacian source target weight).mulVec (fun _ => value)=0 := by
  funext v
  simp [geometry_laplacian_apply]

theorem geometry_total_laplacian_zero (source target : E → V) (weight : E → ℝ)
    (field : V → ℝ) : ∑ v, (geometryLaplacian source target weight).mulVec field v=0 := by
  simp only [geometry_laplacian_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum]
  simp [Finset.sum_sub_distrib]

/-- The coefficient g/μ is measured by a uniform unit source, not assigned
as an unexplained output constant. -/
noncomputable def gravitationalSusceptibility (coupling screeningMass : ℝ) : ℝ := coupling/screeningMass

theorem geometry_uniform_response (source target : E → V) (weight : E → ℝ)
    (μ : ℝ) (nonzero : μ≠0) (coupling density : ℝ) :
    (geometryOperator source target weight μ).mulVec
        (fun _ => gravitationalSusceptibility coupling μ*density)=
      (fun _ => coupling*density) := by
  rw [geometryOperator,Matrix.add_mulVec,geometry_constant_laplacian,zero_add,
    Matrix.diagonal_const_mulVec]
  funext v
  simp only [Pi.smul_apply,smul_eq_mul,gravitationalSusceptibility]
  field_simp
  <;> ring

/-- Integrated field equation: internal edge flux cancels. -/
theorem geometry_integrated_source_law (source target : E → V) (weight : E → ℝ)
    (μ coupling : ℝ) (field density : V → ℝ)
    (equation : (geometryOperator source target weight μ).mulVec field=coupling • density) :
    μ*(∑ v, field v)=coupling*(∑ v, density v) := by
  have total := congrArg (fun f : V → ℝ => ∑ v, f v) equation
  simp only [geometryOperator,Matrix.add_mulVec,Matrix.diagonal_const_mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    geometry_total_laplacian_zero,zero_add] at total
  exact total

/-- A massless model with a nonzero net source has no stationary field;
reporting a finite uniform static coupling in that case would be incorrect. -/
theorem massless_nonzero_source_no_static_field (source target : E → V) (weight : E → ℝ)
    (coupling : ℝ) (nonzeroCoupling : coupling≠0) (density : V → ℝ)
    (nonzeroSource : (∑ v, density v)≠0) :
    ¬ ∃ field, (geometryOperator source target weight 0).mulVec field=coupling • density := by
  rintro ⟨field,equation⟩
  have total := geometry_integrated_source_law source target weight 0 coupling field density equation
  rw [zero_mul] at total
  exact (mul_ne_zero nonzeroCoupling nonzeroSource) total.symm

end Foundations.Substitutions.Model
