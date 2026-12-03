import Foundations.Substitutions.Geometry.SpectralFactor

/-! A physical factor map gives an isometric L² pullback into the model.
Its Hilbert adjoint is a surjective spectral factor in the other direction.
Thus physical coverage needs a genuine realization, not an assumed spectral
factor or an inverse that retains invisible hierarchy information. -/
namespace Foundations.Substitutions.Geometry
open scoped InnerProduct

variable {Time H K : Type*} [Group Time]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace SpectralProfile

def actionIsometry (P : SpectralProfile Time H) (t : Time) : H →ₗᵢ[ℂ] H where
  toLinearMap := P.action t
  norm_map' := P.norm_preserving t

theorem action_inv_cancel (P : SpectralProfile Time H) (t : Time) (v : H) :
    P.action t (P.action t⁻¹ v) = v := by
  have h := congrArg (fun A : H →ₗ[ℂ] H => A v) (P.action_mul t t⁻¹)
  simpa only [mul_inv_cancel, P.action_one, LinearMap.id_apply, LinearMap.comp_apply] using h.symm

theorem inner_action (P : SpectralProfile Time H) (t : Time) (x y : H) :
    inner ℂ (P.action t x) y = inner ℂ x (P.action t⁻¹ y) := by
  calc
    inner ℂ (P.action t x) y =
        inner ℂ (P.action t x) (P.action t (P.action t⁻¹ y)) := by
      rw [P.action_inv_cancel]
    _ = inner ℂ x (P.action t⁻¹ y) :=
      (P.actionIsometry t).inner_map_map x (P.action t⁻¹ y)
end SpectralProfile

/-- The adjoint of the actual physical pullback provides the spectral factor.
All surjectivity and spectral compatibility obligations are proved here. -/
noncomputable def SpectralFactor.ofIsometricPullback
    (P : SpectralProfile Time H) (Q : SpectralProfile Time K)
    (pullback : K →ₗᵢ[ℂ] H)
    (equivariant : ∀ t v, pullback (Q.action t v) = P.action t (pullback v)) :
    SpectralFactor P Q where
  map := pullback.toContinuousLinearMap.adjoint
  dense_range := by
    have hsurj : Function.Surjective pullback.toContinuousLinearMap.adjoint := by
      intro v
      refine ⟨pullback v, ?_⟩
      have h := congrArg (fun A : K →L[ℂ] K => A v) pullback.adjoint_comp_self
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap] using h
    exact hsurj.denseRange
  intertwines := by
    intro t v
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, P.inner_action, Q.inner_action,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [LinearIsometry.coe_toContinuousLinearMap, equivariant]

#print axioms SpectralFactor.ofIsometricPullback
end Foundations.Substitutions.Geometry
