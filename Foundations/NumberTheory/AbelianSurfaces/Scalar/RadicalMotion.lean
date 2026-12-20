/- Ravel Project, various models
The two common real translation directions, inside the actual adelic radicals. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceInput
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodScale

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti Matrix NumberField MeasureTheory
noncomputable section
variable {R : Type} [CommRing R]

def upperPlane (a b : R) : Matrix (Fin 2) (Fin 2) R := !![a,b;b,0]
def upperMatrix (a b : R) : Four R := fromBlocks 1 (upperPlane a b) 0 1

theorem upper_mul (a b c d : R) :
    upperMatrix a b * upperMatrix c d = upperMatrix (a+c) (b+d) := by
  have e : upperPlane c d + upperPlane a b = upperPlane (a+c) (b+d) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperPlane,add_comm]
  simp [upperMatrix,fromBlocks_multiply,e]

theorem upper_zero : upperMatrix (0:R) 0 = 1 := by
  have h : upperPlane (0:R) 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperPlane]
  rw [upperMatrix,h,fromBlocks_one]

def upper (a b : R) : GSp R :=
  ⟨(⟨upperMatrix a b,upperMatrix (-a) (-b),by rw [upper_mul]; simp [upper_zero],
      by rw [upper_mul]; simp [upper_zero]⟩,1),by
    change (upperMatrix a b)ᵀ * Matrix.J (Fin 2) R * upperMatrix a b = (1:R) • _
    have e : (upperPlane a b)ᵀ = upperPlane a b := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp [upperMatrix,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,e]⟩

theorem upper_lowers (r : Parabolic) (a b : R) : lowers r (upperMatrix a b - 1) := by
  intro i j
  cases r <;> fin_cases i <;> fin_cases j <;>
    simp [grade,upperMatrix,upperPlane]

theorem upper_member (r : Parabolic) (a b : R) : upper a b ∈ unipotent r R :=
  ⟨rfl,upper_lowers r a b,upper_lowers r (-a) (-b)⟩

theorem upper_add (a b c d : R) : upper a b * upper c d = upper (a+c) (b+d) := by
  apply Subtype.ext
  apply Prod.ext
  · exact Units.ext (upper_mul _ _ _ _)
  · exact one_mul _

def axisBlock (a : R) : Matrix (Fin 2) (Fin 2) R := !![a,0;0,1]
def torusMatrix (t : Rˣ) : Four R :=
  fromBlocks (axisBlock t.val) 0 0 (axisBlock t.inv)

theorem axis_mul (a b : R) : axisBlock a * axisBlock b = axisBlock (a*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisBlock,mul_apply,Fin.sum_univ_two]

theorem axis_one : axisBlock (1:R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisBlock]

theorem axis_symm (a : R) : (axisBlock a)ᵀ = axisBlock a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem torus_mul (t s : Rˣ) :
    torusMatrix t * torusMatrix s = torusMatrix (t*s) := by
  simp [torusMatrix,fromBlocks_multiply,axis_mul,mul_comm]

theorem torus_one : torusMatrix (1:Rˣ) = 1 := by
  simp [torusMatrix,axis_one,fromBlocks_one]

def torus (t : Rˣ) : GSp R :=
  ⟨(⟨torusMatrix t,torusMatrix t⁻¹,by rw [torus_mul,mul_inv_cancel,torus_one],
    by rw [torus_mul,inv_mul_cancel,torus_one]⟩,1),by
    change (torusMatrix t)ᵀ * Matrix.J (Fin 2) R * torusMatrix t = (1:R) • _
    simp [torusMatrix,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,
      axis_symm,axis_mul,axis_one]⟩

theorem torus_exchange (t : Rˣ) (a b : R) :
    torus t * upper a b = upper (t.val^2*a) (t.val*b) * torus t := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change torusMatrix t * upperMatrix a b = upperMatrix _ _ * torusMatrix t
    have e : axisBlock t.val * upperPlane a b =
        upperPlane (t.val^2*a) (t.val*b) * axisBlock t.inv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [axisBlock,upperPlane,mul_apply,Fin.sum_univ_two]
      · change t.val*a = t.val^2*a*t.inv
        rw [mul_right_comm _ a _,pow_two,mul_assoc t.val t.val t.inv,t.val_inv,mul_one]
      · change b = t.val*b*t.inv
        rw [mul_right_comm,t.val_inv,one_mul]
    simp [torusMatrix,upperMatrix,fromBlocks_multiply,e]
  · rfl

variable {F : Type} [Field F] [NumberField F]

def motion (r : Parabolic) (a b : InfiniteAdeleRing F) : radical F r :=
  ⟨(upper a b,1),upper_member r _ _,(unipotent r _).one_mem⟩

def clock (t : (InfiniteAdeleRing F)ˣ) : Global F := (torus t,1)

theorem clock_exchange (r : Parabolic) (t : (InfiniteAdeleRing F)ˣ)
    (a b : InfiniteAdeleRing F) :
    clock t * (motion r a b).val =
      (motion r (t.val^2*a) (t.val*b)).val * clock t :=
  Prod.ext (torus_exchange t a b) rfl

variable [∀ r, MeasurableSpace (Orbit F r)] (ν : ∀ r, Measure (Orbit F r))
  (r : Parabolic) [MeasurableConstSMul (radical F r) (Orbit F r)]
  [SMulInvariantMeasure (radical F r) (Orbit F r) (ν r)]

theorem period_horizontal (f : Ambient F → ℂ) (g : Global F) (t : (InfiniteAdeleRing F)ˣ)
    (a b : InfiniteAdeleRing F) :
    constantTerm ν f r (g * (motion r a b).val * clock t) =
      constantTerm ν f r (g * clock t) := by
  have h := clock_exchange r t (t.inv^2*a) (t.inv*b)
  rw [← mul_assoc,← mul_pow,t.val_inv,one_pow,one_mul,← mul_assoc,t.val_inv,one_mul] at h
  rw [mul_assoc,← h,← mul_assoc,constantTerm_invariant]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
