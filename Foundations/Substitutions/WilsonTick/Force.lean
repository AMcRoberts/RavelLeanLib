import Foundations.Substitutions.WilsonTick.Group

/-! The force of the Wilson energy: its exact slope along every motion of the links. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set _root_.YangMills
open scoped Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : ℕ+}

abbrev Link (l : ℕ+) := Site l × Axis

/-- A momentum on every link. -/
abbrev Momentum (g : GaugeGroup) (l : ℕ+) := Link l → g.lieAlgebra

/-- Move every link by its momentum. -/
noncomputable def moveAll (X : Momentum g l) (U : Configuration g l) : Configuration g l := fun e => move (X e) * U e

noncomputable def realTrace (g : GaugeGroup) : Mat g →ₗ[ℝ] ℝ where
  toFun M := (Matrix.trace M).re
  map_add' := by simp
  map_smul' := by simp

theorem realTrace_apply (M : Mat g) : realTrace g M = (Matrix.trace M).re := rfl

/-- The real trace of `A X(e) B`. -/
noncomputable def term (e : Link l) (A B : g.image) : Momentum g l →ₗ[ℝ] ℝ :=
  realTrace g ∘ₗ LinearMap.mulLeft ℝ (mat A) ∘ₗ LinearMap.mulRight ℝ (mat B) ∘ₗ g.lieAlgebra.subtype ∘ₗ LinearMap.proj e

theorem term_apply (e : Link l) (A B : g.image) (X : Momentum g l) :
    term e A B X = (Matrix.trace (mat A * ((X e : Mat g) * mat B))).re := rfl

/-- The slope of one face. -/
noncomputable def faceSlope (U : Configuration g l) (x : Site l) (i j : Axis) : Momentum g l →ₗ[ℝ] ℝ :=
  let a := U (x,i)
  let b := U (x + Pi.single i 1,j)
  let c := U (x + Pi.single j 1,i)
  let d := U (x,j)
  term (x,i) 1 (a*b*c⁻¹*d⁻¹) + term (x + Pi.single i 1,j) a (b*c⁻¹*d⁻¹)
    - term (x + Pi.single j 1,i) (a*b*c⁻¹) d⁻¹ - term (x,j) (a*b*c⁻¹*d⁻¹) 1

/-- The slope of the Wilson energy. -/
noncomputable def slope (U : Configuration g l) : Momentum g l →ₗ[ℝ] ℝ :=
  -(((g.n+1 : ℕ) : ℝ)⁻¹ • ∑ p : Site l × Directions, faceSlope U p.1 p.2.val.1 p.2.val.2)

theorem move_zero : move (0 : g.lieAlgebra) = 1 := mat_injective (by rw [mat_move]; simp)

theorem link_deriv (X : g.lieAlgebra) (u : g.image) : HasDerivAt (fun t : ℝ => mat (move (t • X) * u)) ((X : Mat g) * mat u) 0 := by
  exact (move_deriv X).mul_const (mat u)

theorem link_inv_deriv (X : g.lieAlgebra) (u : g.image) :
    HasDerivAt (fun t : ℝ => mat (move (t • X) * u)⁻¹) (-(mat u⁻¹ * (X : Mat g))) 0 := by
  have h := (move_deriv (-X)).const_mul (mat u⁻¹)
  have e : (fun t : ℝ => mat (move (t • X) * u)⁻¹) = fun t : ℝ => mat u⁻¹ * mat (move (t • -X)) := by
    funext t
    rw [mul_inv_rev,mat_mul,smul_neg,move_neg]
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  rw [Submodule.coe_neg,Matrix.mul_neg]

theorem face_deriv (U : Configuration g l) (X : Momentum g l) (x : Site l) (i j : Axis) :
    HasDerivAt (fun t : ℝ => (Matrix.trace (mat (plaquette (moveAll (t • X) U) x i j))).re) (faceSlope U x i j X) 0 := by
  have ha := link_deriv (X (x,i)) (U (x,i))
  have hb := link_deriv (X (x + Pi.single i 1,j)) (U (x + Pi.single i 1,j))
  have hc := link_inv_deriv (X (x + Pi.single j 1,i)) (U (x + Pi.single j 1,i))
  have hd := link_inv_deriv (X (x,j)) (U (x,j))
  have h := ha.mul (hb.mul (hc.mul hd))
  have tr := (LinearMap.toContinuousLinearMap (realTrace g)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  refine HasDerivAt.congr_deriv tr ?_
  change realTrace g _ = _
  rw [realTrace_apply]
  simp only [Pi.mul_apply,zero_smul,move_zero,one_mul]
  simp only [faceSlope,LinearMap.sub_apply,LinearMap.add_apply,term_apply,mat_mul,mat_one,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_add,Matrix.trace_add,Matrix.trace_neg,Complex.add_re,
    Complex.neg_re,Matrix.mul_assoc]
  ring

/-- The slope is the derivative of the Wilson energy of the definition. -/
theorem energy_deriv (U : Configuration g l) (X : Momentum g l) :
    HasDerivAt (fun t : ℝ => wilsonEnergy (moveAll (t • X) U)) (slope U X) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (p : Site l × Directions) _ =>
    (((face_deriv U X p.1 p.2.val.1 p.2.val.2).div_const ((g.n+1 : ℕ) : ℝ)).const_sub 1)
  refine HasDerivAt.congr_deriv h ?_
  rw [slope,LinearMap.neg_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

instance : FiniteDimensional ℝ g.lieAlgebra := inferInstance

/-- The force on every link: minus the gradient of the Wilson energy. -/
noncomputable def force (U : Configuration g l) : Momentum g l := fun e =>
  (pair.toDual pair_nondegenerate).symm (-(slope U ∘ₗ LinearMap.single ℝ (fun _ : Link l => g.lieAlgebra) e))

theorem pair_force (U : Configuration g l) (e : Link l) (Y : g.lieAlgebra) :
    pair (force U e) Y = -slope U (Pi.single e Y) := by
  rw [force,LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

/-- The energy falls at the rate force times motion. -/
theorem energy_force (U : Configuration g l) (X : Momentum g l) :
    HasDerivAt (fun t : ℝ => wilsonEnergy (moveAll (t • X) U)) (-∑ e, pair (force U e) (X e)) 0 := by
  refine (energy_deriv U X).congr_deriv ?_
  simp only [pair_force,Finset.sum_neg_distrib,neg_neg]
  rw [← map_sum]
  congr 1
  exact (Finset.univ_sum_single X).symm

/-- The frame change of the definition's lattice. -/
def gauge (t : Site l → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹

theorem plaquette_gauge (t : Site l → g.image) (U : Configuration g l) (x : Site l) (i j : Axis) :
    plaquette (gauge t U) x i j = t x * plaquette U x i j * (t x)⁻¹ := by
  have c : x + Pi.single i 1 + Pi.single j 1 = x + Pi.single j 1 + Pi.single i 1 := add_right_comm _ _ _
  simp only [plaquette,gauge,c]
  group

theorem energy_gauge (t : Site l → g.image) (U : Configuration g l) : wilsonEnergy (gauge t U) = wilsonEnergy U := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaquette_gauge]
  have e : ∀ v u : g.image, Matrix.trace (mat (v*u*v⁻¹)) = Matrix.trace (mat u) := fun v u => by
    rw [mat_mul,mat_mul,Matrix.trace_mul_cycle,mat_inv_mul,Matrix.one_mul]
  have := e (t p.1) (plaquette U p.1 p.2.val.1 p.2.val.2)
  simp only [mat] at this
  rw [this]

noncomputable def gaugeMom (t : Site l → g.image) (X : Momentum g l) : Momentum g l := fun e => frame (t e.1) (X e)

theorem moveAll_gauge (t : Site l → g.image) (X : Momentum g l) (U : Configuration g l) :
    moveAll (gaugeMom t X) (gauge t U) = gauge t (moveAll X U) := by
  funext e
  simp only [moveAll,gaugeMom,gauge,move_frame]
  group

theorem slope_gauge (t : Site l → g.image) (U : Configuration g l) (X : Momentum g l) :
    slope (gauge t U) (gaugeMom t X) = slope U X := by
  have h := energy_deriv (gauge t U) (gaugeMom t X)
  have e : (fun s : ℝ => wilsonEnergy (moveAll (s • gaugeMom t X) (gauge t U))) = fun s : ℝ => wilsonEnergy (moveAll (s • X) U) := by
    funext s
    have q : s • gaugeMom t X = gaugeMom t (s • X) := funext fun e => by simp [gaugeMom]
    rw [q,moveAll_gauge,energy_gauge]
  rw [e] at h
  exact h.unique (energy_deriv U X)

/-- The force turns with the frames. -/
theorem force_gauge (t : Site l → g.image) (U : Configuration g l) : force (gauge t U) = gaugeMom t (force U) := by
  funext e
  have key : ∀ Y, pair (force (gauge t U) e) Y = pair (gaugeMom t (force U) e) Y := by
    intro Y
    have s : (Pi.single e Y : Momentum g l) = gaugeMom t (Pi.single e (frame (t e.1)⁻¹ Y)) := by
      funext f
      by_cases h : f = e
      · subst h
        simp [gaugeMom,frame_inv]
      · simp [gaugeMom,Pi.single_eq_of_ne h]
    rw [pair_force,s,slope_gauge,← pair_force]
    rw [← pair_frame (t e.1) (force U e),frame_inv]
    rfl
  have z : force (gauge t U) e - gaugeMom t (force U) e = 0 := by
    apply pair_zero
    have k := key (force (gauge t U) e - gaugeMom t (force U) e)
    rw [LinearMap.BilinForm.sub_left,k,sub_self]
  exact sub_eq_zero.mp z

end Foundations.Substitutions.WilsonTick
