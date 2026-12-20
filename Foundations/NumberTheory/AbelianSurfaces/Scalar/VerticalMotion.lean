/- Ravel Project, various models
Complexify only the vertical differential of the real compact action.
In right quotient coordinates the inverse contributes minus signs on
both shear derivatives. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MovingChart
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti MeasureTheory NumberField
noncomputable section

theorem vertical_extension (d : Frame →ₗ[ℂ] ℂ) (W : Frame) (p : ℂ)
    (unitary : ∀ K : Plane, Kᴴ = -K → d (W * K) = -2 * trace K * p)
    (D : Plane) : d (W * D) = -2 * trace D * p := by
  let L : Plane →ₗ[ℂ] ℂ := {
    toFun := fun X => d (W * X) + 2 * trace X * p
    map_add' := by intro X Y; rw [Matrix.mul_add,map_add,trace_add]; ring
    map_smul' := by
      intro c X
      rw [Matrix.mul_smul,map_smul,trace_smul]
      simp only [RingHom.id_apply,smul_eq_mul]
      ring }
  have kill (K : Plane) (h : Kᴴ = -K) : L K = 0 := by
    change d (W * K) + 2 * trace K * p = 0
    rw [unitary K h]; ring
  have a := kill (D - Dᴴ) (by simp)
  have b := kill (Complex.I • (D + Dᴴ)) (by simp [add_comm])
  rw [map_smul,smul_eq_mul,mul_eq_zero] at b
  have c := b.resolve_left Complex.I_ne_zero
  rw [map_add] at c
  rw [map_sub] at a
  have z : L D = 0 := by linear_combination (a+c)/2
  change d (W * D) + 2 * trace D * p = 0 at z
  linear_combination z

theorem frame_split (Z Y B : Plane) (hy : Y * B = 1) (hz : Zᵀ = Z)
    (d : Frame →ₗ[ℂ] ℂ) (p : ℂ)
    (unitary : ∀ K : Plane, Kᴴ = -K → d (fromRows (Z*Y) Y * K) = -2 * trace K * p) :
    let W := fromRows (Z*Y) Y
    d (torusTangent * W) = (-2 * Z 0 0) * d (-(translation axis * W)) +
      (-Z 0 1) * d (-(translation crossAxis * W)) + 2*p := by
  have ht : translation (axis * Z + Z * axis) =
      (2 * Z 0 0) • translation axis + Z 0 1 • translation crossAxis := by
    rw [two_translations Z hz]
    ext i j
    cases i <;> cases j <;> simp [translation]
  dsimp only
  rw [split_tangent Z Y B hy,ht,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    map_add,map_add,map_smul,map_smul,vertical_extension d _ p unitary,vertical_trace Y B hy]
  simp only [map_neg,smul_eq_mul]
  ring

variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F}
    (hv : v.IsReal) [∀ r, MeasurableSpace (Orbit F r)] [∀ r, BorelSpace (Orbit F r)]
    [∀ r, CompactSpace (Orbit F r)] (ν : ∀ r, Measure (Orbit F r))
    [∀ r, IsProbabilityMeasure (ν r)] (r : Parabolic)
    [MeasurableConstSMul (radical F r) (Orbit F r)]
    [SMulInvariantMeasure (radical F r) (Orbit F r) (ν r)]

def dilated (g : Global F) (s : ℝ) := g * expand hv (-s)

theorem period_of_frame (f : Ambient F → ℂ) (cf : Continuous f) (g : Global F)
    (d : ℝ → Orbit F r → ℂ) (cd : Continuous (Function.uncurry d))
    (df : ∀ s x, HasDerivAt (fun t => sample r f (dilated hv g t) x) (d s x) s)
    (u w : ℝ → ℝ → Orbit F r → ℂ)
    (cu : ∀ s, Continuous (Function.uncurry (u s)))
    (cw : ∀ s, Continuous (Function.uncurry (w s)))
    (du : ∀ s z x, HasDerivAt (fun t => sample r f
      (dilated hv g s * (motion r (localized hv t) 0).val) x) (u s z x) z)
    (dw : ∀ s z x, HasDerivAt (fun t => sample r f
      (dilated hv g s * (motion r 0 (localized hv t)).val) x) (w s z x) z)
    (frame : ∀ s x, ∃ L : Frame →ₗ[ℂ] ℂ,
        let W := movingFrame ((dilated hv g s)⁻¹).1 v
        d s x = L (torusTangent * W) ∧
        u s 0 x = L (-(translation axis * W)) ∧
        w s 0 x = L (-(translation crossAxis * W)) ∧
        ∀ K : Plane, Kᴴ = -K → L (W*K) =
          -2 * trace K * sample r f (dilated hv g s) x)
    (t : ℝ) (ht : 0 < t) :
    constantTerm ν f r (g * expand hv (-Real.log t)) = (t:ℂ)^2 * constantTerm ν f r g := by
  have split (s : ℝ) : ∃ α β : ℂ, ∀ x, d s x = α * u s 0 x + β * w s 0 x +
      2 * sample r f (dilated hv g s) x := by
    obtain ⟨Z,Y,B,hy,hz,hW⟩ := moving_chart hv ((dilated hv g s)⁻¹).1
    refine ⟨-2 * Z 0 0,-Z 0 1,fun x => ?_⟩
    have j := frame s x
    rw [hW] at j
    obtain ⟨L,h1,h2,h3,h4⟩ := j
    rw [h1,h2,h3]
    exact frame_split Z Y B hy hz L _ h4
  have e := integrate_radical ν r f cf (dilated hv g) d cd df (localized hv)
    u w cu cw du dw split t ht
  rwa [show dilated hv g 0 = g by rw [dilated,neg_zero,expand_zero,mul_one]] at e
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
