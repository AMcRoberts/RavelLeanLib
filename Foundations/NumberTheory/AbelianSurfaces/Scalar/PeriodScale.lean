/- Ravel Project, various models
Integrate the weight-two infinitesimal equation in logarithmic time. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodTangent
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CriticalPeriod
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodPacking
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Betti Matrix
noncomputable section

theorem integrate_weight (p : ℝ → ℂ) (hp : ∀ s, HasDerivAt p (2*p s) s)
    (t : ℝ) (ht : 0 < t) : p (Real.log t) = (t:ℂ)^2 * p 0 := by
  let g := fun s : ℝ => p s / (Real.exp s : ℂ)^2
  have h (s : ℝ) : HasDerivAt g 0 s := by
    have e : HasDerivAt (fun x : ℝ => (Real.exp x : ℂ)) (Real.exp s : ℂ) s :=
      (Real.hasDerivAt_exp s).ofReal_comp
    have ne : (Real.exp s : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero s))
    have a := (hp s).div (e.pow 2) ne
    convert a using 1 <;> first | rfl | norm_num
    rw [show 2 * p s * Complex.exp ↑s ^ 2 - p s * (2 * Complex.exp ↑s * Complex.exp ↑s) = 0 by ring,zero_div]
  have eq := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) (Real.log t) 0
  simp only [g,Real.exp_log ht,Real.exp_zero,Complex.ofReal_one,one_pow,div_one] at eq
  rw [div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))] at eq
  exact eq.trans (mul_comm _ _)

/-- Each point may have different frame and differential. The only directions
required inside the radical are the two directions common to both flags. -/
theorem frame_scale (p : ℝ → ℂ)
    (jets : ∀ s, ∃ (Z Y B : Plane) (d : Frame →ₗ[ℂ] ℂ),
      Y * B = 1 ∧ Zᵀ = Z ∧
      HasDerivAt p (d (torusTangent * fromRows (Z*Y) Y)) s ∧
      d (translation axis * fromRows (Z*Y) Y) = 0 ∧
      d (translation crossAxis * fromRows (Z*Y) Y) = 0 ∧
      ∀ D : Plane, d (fromRows (Z*Y) Y * D) = -2 * trace D * p s)
    (t : ℝ) (ht : 0 < t) : p (Real.log t) = (t:ℂ)^2 * p 0 := by
  apply integrate_weight p _ t ht
  intro s
  obtain ⟨Z,Y,B,d,hy,hz,h,u,v,w⟩ := jets s
  rwa [period_derivative Z Y B hy hz d _ u v w] at h

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
