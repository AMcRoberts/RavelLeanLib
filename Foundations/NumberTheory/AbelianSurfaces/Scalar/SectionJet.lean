/- Ravel Project, various models
The common differential at an arbitrary adelic representative. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CompactWeight
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti NumberField Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)
    {K : Subgroup (FinitePart F)} (f : analyticSections K)

omit [NumberField F] in
theorem unitary_initial (D : Plane) (hd : Dᴴ = -D) :
    unitaryLift hv (rot D 0) (rot_unit D hd 0) = 1 := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) rfl
  change singleBlock hv (rot D 0) = 1
  rw [rot_zero]
  apply four_ext
  intro w
  by_cases hw : w = v
  · subst w
    have h : realBlock 1 = 1 := by
      have r : (1:Plane).map Complex.re = 1 := by
        ext i j; simp [Matrix.one_apply,apply_ite]
      have i : (1:Plane).map Complex.im = 0 := by
        ext i j; simp [Matrix.one_apply,apply_ite]
      rw [realBlock,r,i,neg_zero,fromBlocks_one]
    rw [single_here,h]; simp
  · rw [single_away hv _ w hw]; simp

theorem norm_one (a : Arch F) (h : multiplier _ a = 1) : normMultiplier F a = 1 := by
  change (∏ w, infiniteRead w (multiplier _ a).val) = 1
  rw [h]; simp

def framedAt (l a : Arch F) (b : FinitePart F) (q : Arch F) :=
  adelic K f.val (l*q*a,b)

def insertLeft (v : InfinitePlace F) (l : Arch F) : Frame →ₗ[ℂ] Frame where
  toFun W := atPlace (infiniteRead v) l * W
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

theorem actual_jet (l a : Arch F) (b : FinitePart F) :
    ∃ L : Frame →ₗ[ℂ] ℂ,
      HasDerivAt (fun t => framedAt f l a b (expand hv t).1)
        (L (torusTangent * movingFrame a v)) 0 ∧
      (∀ x y : ℝ, HasDerivAt (fun t => framedAt f l a b (shear hv x y t))
        (L (translation (upperPlane (x:ℂ) (y:ℂ)) * movingFrame a v)) 0) ∧
      (∀ D : Plane, Dᴴ = -D → L (movingFrame a v * D) =
        -2 * trace D * adelic K f.val (l*a,b)) := by
  obtain ⟨d,hd⟩ := moving_differential f (l*a) b v
  refine ⟨d.comp (insertLeft v l),?_,?_,?_⟩
  · have h := hd (fun t => l*(expand hv t).1*a) (velocity v l a torusTangent) 0
      (by rw [expand_zero]; simp) (by
        intro t
        rw [map_mul,map_mul,norm_one (expand hv t).1 rfl,mul_one,map_mul]) (by
        intro w hw t
        simp only [movingFrame,atPlace_mul,expand_other hv w hw,Matrix.mul_one])
      (expand_path hv l a)
    unfold velocity at h
    rw [Matrix.mul_assoc] at h
    exact h
  · intro x y
    have h := hd (fun t => l*shear hv x y t*a)
      (velocity v l a (translation (upperPlane (x:ℂ) (y:ℂ)))) 0
      (by rw [shear_zero,mul_one]) (by
        intro t
        rw [map_mul,map_mul,norm_one (shear hv x y t) rfl,mul_one,map_mul]) (by
        intro w hw t
        simp only [movingFrame,atPlace_mul,shear_other hv w hw,Matrix.mul_one])
      (shear_path hv l a x y 0)
    unfold velocity at h
    rw [Matrix.mul_assoc] at h
    exact h
  · intro D hD
    let c := fun s => l*a*unitaryLift hv (rot D s) (rot_unit D hD s)
    have path : HasDerivAt (fun t => movingFrame (c t) v) (movingFrame (l*a) v * D) 0 := by
      simp only [c,unitary_here]
      exact rot_frame _ _
    have j := hd c _ 0 (by unfold c; rw [unitary_initial hv D hD,mul_one]) (by
      intro t
      unfold c
      rw [map_mul,norm_one (unitaryLift hv _ _) rfl,mul_one])
      (fun w hw t => unitary_other hv _ _ _ w hw) path
    have eq := j.unique (compact_weight_deriv hv f (l*a) b D hD)
    have e : movingFrame (l*a) v * D = insertLeft v l (movingFrame a v * D) := by
      change _ = atPlace (infiniteRead v) l * (movingFrame a v * D)
      simp only [movingFrame,atPlace_mul,Matrix.mul_assoc]
    rw [e] at eq
    exact eq
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
