/- Ravel Project, various models
At a real place compute all three left variation derivatives in a
single chart, allowing an arbitrary unipotent representative on the left. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SectionDifferential
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti NumberField Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section

def rising : Four ℂ := fromBlocks axis 0 0 0
def falling : Four ℂ := fromBlocks 0 0 0 axis

theorem tangent_blocks : rising - falling = torusTangent := by
  ext i j; cases i <;> cases j <;> simp [rising,falling,torusTangent]

variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)

def shear (a b t : ℝ) : Arch F :=
  upper (localized hv (t*a)) (localized hv (t*b))

omit [NumberField F] in
theorem localized_zero : localized hv 0 = 0 := by
  funext w
  change localized hv 0 w = 0
  by_cases h : w = v
  · subst w; simp [localized]
  · simp [localized,h]

omit [NumberField F] in
theorem shear_zero (a b : ℝ) : shear hv a b 0 = 1 := by
  rw [shear,zero_mul,zero_mul,localized_zero]
  exact Subtype.ext (Prod.ext (Units.ext upper_zero) rfl)

omit [NumberField F] in
theorem shear_read (a b t : ℝ) :
    atPlace (infiniteRead v) (shear hv a b t) =
      1 + (t:ℂ) • translation (upperPlane (a:ℂ) (b:ℂ)) := by
  change (upperMatrix (localized hv (t*a)) (localized hv (t*b))).map (infiniteRead v) = _
  rw [upperMatrix,translation,fromBlocks_map,Matrix.map_one,Matrix.map_zero]
  all_goals try first | exact map_zero _ | exact map_one _
  have h : (upperPlane (localized hv (t*a)) (localized hv (t*b))).map (infiniteRead v) =
      (t:ℂ) • upperPlane (a:ℂ) (b:ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperPlane,read_localized]
  rw [h]
  ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]

theorem expand_read (s : ℝ) :
    atPlace (infiniteRead v) (expand hv s).1 =
      1 + ((Real.exp s : ℂ)-1) • rising + ((Real.exp (-s) : ℂ)-1) • falling := by
  change (torusMatrix (realUnit hv s)).map (infiniteRead v) = _
  have h (t : ℝ) : (axisBlock (factor hv t)).map (infiniteRead v) =
      1 + ((Real.exp t : ℂ)-1) • axis := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisBlock,axis,read_factor]
  rw [torusMatrix,fromBlocks_map,Matrix.map_zero]
  all_goals try first | exact map_zero _ | exact map_one _
  change fromBlocks ((axisBlock (factor hv s)).map (infiniteRead v)) 0 0
    ((axisBlock (factor hv (-s))).map (infiniteRead v)) = _
  rw [h,h]
  ext i j; cases i <;> cases j <;> simp [rising,falling,Matrix.one_apply]

omit [NumberField F] in
theorem shear_other (w : InfinitePlace F) (hw : w ≠ v) (a b t : ℝ) :
    atPlace (infiniteRead w) (shear hv a b t) = 1 := by
  have h (s : ℝ) : infiniteRead w (localized hv s) = 0 := by
    change InfinitePlace.Completion.extensionEmbedding w (localized hv s w) = _
    simp [localized,hw]
  change (upperMatrix (localized hv (t*a)) (localized hv (t*b))).map (infiniteRead w) = _
  rw [upperMatrix,fromBlocks_map,Matrix.map_one,Matrix.map_zero,← upper_zero,upperMatrix]
  all_goals try first | exact map_zero _ | exact map_one _
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperPlane,h]

theorem expand_other (w : InfinitePlace F) (hw : w ≠ v) (s : ℝ) :
    atPlace (infiniteRead w) (expand hv s).1 = 1 := by
  have h (t : ℝ) : (axisBlock (factor hv t)).map (infiniteRead w) = 1 := by
    have e : infiniteRead w (factor hv t) = 1 := by
      change InfinitePlace.Completion.extensionEmbedding w (factor hv t w) = _
      simp [factor,hw]
    ext i j; fin_cases i <;> fin_cases j <;> simp [axisBlock,e]
  change (torusMatrix (realUnit hv s)).map (infiniteRead w) = _
  rw [torusMatrix,fromBlocks_map,Matrix.map_zero]
  all_goals try first | exact map_zero _ | exact map_one _
  exact (congrArg₂ (fun X Y : Plane => fromBlocks X (0:Plane) 0 Y) (h s) (h (-s))).trans
    fromBlocks_one

def velocity (v : InfinitePlace F) (l a : Arch F) (T : Four ℂ) :=
  atPlace (infiniteRead v) l * T * movingFrame a v

omit [NumberField F] in
theorem shear_path (l a : Arch F) (x y s : ℝ) :
    HasDerivAt (fun t => movingFrame (l * shear hv x y t * a) v)
      (velocity v l a (translation (upperPlane (x:ℂ) (y:ℂ)))) s := by
  let U := velocity v l a (translation (upperPlane (x:ℂ) (y:ℂ)))
  have e (t : ℝ) : movingFrame (l * shear hv x y t * a) v =
      movingFrame (l*a) v + (t:ℂ) • U := by
    simp only [movingFrame,atPlace_mul,shear_read,U,velocity,Matrix.mul_add,Matrix.mul_one,
      Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc]
  simp_rw [e]
  have h := ((hasDerivAt_id' s).ofReal_comp.smul_const U).const_add (movingFrame (l*a) v)
  simp only [Complex.ofReal_one,one_smul] at h
  exact h

theorem expand_path (l a : Arch F) :
    HasDerivAt (fun t => movingFrame (l * (expand hv t).1 * a) v)
      (velocity v l a torusTangent) 0 := by
  let U := velocity v l a rising
  let V := velocity v l a falling
  have e (t : ℝ) : movingFrame (l * (expand hv t).1 * a) v =
      movingFrame (l*a) v + ((Real.exp t:ℂ)-1) • U + ((Real.exp (-t):ℂ)-1) • V := by
    simp only [movingFrame,atPlace_mul,expand_read,U,V,velocity,Matrix.mul_add,Matrix.mul_one,
      Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc]
  simp_rw [e]
  have a1 := (((Real.hasDerivAt_exp 0).ofReal_comp.sub_const 1).smul_const U).const_add
    (movingFrame (l*a) v)
  have a2 := ((((hasDerivAt_id' (0:ℝ)).neg.exp).ofReal_comp.sub_const 1).smul_const V)
  have eq : velocity v l a torusTangent = U - V := by
    rw [← tangent_blocks]
    simp only [velocity,Matrix.mul_sub,Matrix.sub_mul,U,V]
  rw [eq,sub_eq_add_neg]
  have h := a1.add a2
  simp only [Pi.neg_apply,Real.exp_zero,neg_zero,Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_smul,mul_neg,mul_one] at h
  exact h
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
