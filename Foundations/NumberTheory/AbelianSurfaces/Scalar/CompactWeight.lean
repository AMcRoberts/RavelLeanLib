/- Ravel Project, various models
Differentiate the actual compact type on a single real completion. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.UnitaryLift
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField NormedSpace
noncomputable section

def rot (D : Plane) (s : ℝ) : Plane := exp (s • D)

theorem rot_zero (D : Plane) : rot D 0 = 1 := by simp [rot]

open scoped Matrix.Norms.Operator in
theorem rot_unit (D : Plane) (hd : Dᴴ = -D) (s : ℝ) :
    (rot D s)ᴴ * rot D s = 1 := by
  have h : s • D ∈ skewAdjoint Plane := by
    change (s • D)ᴴ = -(s • D)
    rw [conjTranspose_smul,hd,star_trivial,smul_neg]
  have hstar : ContinuousStar Plane := ⟨by
    apply continuous_matrix
    intro i j
    exact (continuous_id.matrix_elem j i).star⟩
  exact (@exp_mem_unitary_of_mem_skewAdjoint Plane _ _ _ _ hstar _ h).1

open scoped Matrix.Norms.Operator in
theorem rot_deriv (D : Plane) : HasDerivAt (rot D) D 0 := by
  have h := hasDerivAt_exp_smul_const D (0:ℝ)
  rw [zero_smul,exp_zero,Matrix.one_mul] at h
  exact h

open scoped Matrix.Norms.Elementwise in
theorem rot_entry (D : Plane) (i j : Fin 2) :
    HasDerivAt (fun s => rot D s i j) (D i j) 0 := by
  let L : Plane →ₗ[ℝ] ℂ := {
    toFun := fun X => X i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (rot_deriv D)

theorem rot_det (D : Plane) : HasDerivAt (fun s => (rot D s).det) (trace D) 0 := by
  have h := ((rot_entry D 0 0).fun_mul (rot_entry D 1 1)).sub
    ((rot_entry D 0 1).fun_mul (rot_entry D 1 0))
  simp only [rot_zero,Matrix.one_apply,ite_true,one_mul,mul_one,Fin.zero_ne_one,
    Ne.symm Fin.zero_ne_one,ite_false,zero_mul,mul_zero,add_zero,sub_zero] at h
  simp only [Matrix.det_fin_two,trace,Fin.sum_univ_two,diag_apply]
  exact h

open scoped Matrix.Norms.Elementwise in
theorem rot_frame (W : Frame) (D : Plane) :
    HasDerivAt (fun s => W * rot D s) (W*D) 0 := by
  let L : Plane →ₗ[ℝ] Frame := {
    toFun := fun X => W * X
    map_add' := by intros; rw [Matrix.mul_add]
    map_smul' := by intros; rw [Matrix.mul_smul]; rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (rot_deriv D)

variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)
    {K : Subgroup (FinitePart F)} (f : analyticSections K)

theorem unitary_value (U : Plane) (hu : Uᴴ * U = 1) (a : Arch F) (b : FinitePart F) :
    adelic K f.val (a * unitaryLift hv U hu,b) =
      1 / U.det^2 * adelic K f.val (a,b) := by
  classical
  let D : InfinitePlace F → Plane := fun w => if w = v then U else 1
  have frames (w : InfinitePlace F) :
      movingFrame (a * unitaryLift hv U hu) w = movingFrame a w * D w := by
    by_cases hw : w = v
    · subst w; simp only [D,ite_true,unitary_here]
    · rw [unitary_other hv U hu a w hw]; simp [D,hw]
  have mult : normMultiplier F (a * unitaryLift hv U hu) = normMultiplier F a * 1 := by
    rw [map_mul]
    have e : normMultiplier F (unitaryLift hv U hu) = 1 := by
      change (∏ w, infiniteRead w (1 : InfiniteAdeleRing F)) = 1
      simp
    rw [e]
  have prod : (∏ w, (D w).det^2) = U.det^2 := by
    rw [Finset.prod_eq_single v]
    · simp [D]
    · intro w _ hw; simp [D,hw]
    · simp
  have eq := f.val.property.2.2 (point a) (point (a * unitaryLift hv U hu)) D 1 frames mult b
  rw [prod,one_pow] at eq
  exact eq

theorem compact_weight_deriv (a : Arch F) (b : FinitePart F) (D : Plane) (hd : Dᴴ = -D) :
    HasDerivAt (fun s => adelic K f.val (a * unitaryLift hv (rot D s) (rot_unit D hd s),b))
      (-2 * trace D * adelic K f.val (a,b)) 0 := by
  simp_rw [unitary_value]
  have h := (((rot_det D).pow 2).inv (by simp [rot_zero])).const_mul (1:ℂ)
  have j := h.mul_const (adelic K f.val (a,b))
  simp [rot_zero] at j
  simp only [one_div]
  convert j using 1 <;> first | rfl | ring
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
