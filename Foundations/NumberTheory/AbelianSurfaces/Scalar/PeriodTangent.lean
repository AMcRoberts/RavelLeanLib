/- Ravel Project, various models
The first diagonal direction acts through two shared radical directions
and one vertical frame direction. Computation in the moving frame. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiWeight
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti Matrix
noncomputable section

def axis : Plane := !![1,0;0,0]
def crossAxis : Plane := !![0,1;1,0]
def torusTangent : Four ℂ := fromBlocks axis 0 0 (-axis)
def translation (T : Plane) : Four ℂ := fromBlocks 0 T 0 0

theorem two_translations (Z : Plane) (hz : Zᵀ = Z) :
    axis * Z + Z * axis = (2 * Z 0 0) • axis + Z 0 1 • crossAxis := by
  have h : Z 1 0 = Z 0 1 := congrArg (fun a : Plane => a 0 1) hz
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis,crossAxis,mul_apply,Fin.sum_univ_two,h,two_mul,vecMul,dotProduct]

theorem vertical_trace (Y B : Plane) (hy : Y * B = 1) :
    trace (-(B * axis * Y)) = -1 := by
  rw [trace_neg,trace_mul_comm,← Matrix.mul_assoc,hy,one_mul]
  simp [axis,Matrix.trace,Fin.sum_univ_two]

theorem split_tangent (Z Y B : Plane) (hy : Y * B = 1) :
    let W := fromRows (Z * Y) Y
    torusTangent * W = translation (axis * Z + Z * axis) * W + W * (-(B * axis * Y)) := by
  dsimp only [torusTangent,translation]
  rw [fromBlocks_mul_fromRows,fromBlocks_mul_fromRows,fromRows_mul]
  simp only [zero_mul,add_zero,zero_add,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.add_mul,← Matrix.mul_assoc,show Z * Y * B = Z by rw [Matrix.mul_assoc,hy,mul_one],hy,one_mul]
  ext i j
  cases i <;> simp [fromRows,Sum.elim]

/-- Applied to the integrated complex differential, the two translation
terms vanish by invariance, leaving precisely the weight-two derivative. -/
theorem period_derivative (Z Y B : Plane) (hy : Y * B = 1) (hz : Zᵀ = Z)
    (d : Frame →ₗ[ℂ] ℂ) (p : ℂ)
    (u : d (translation axis * fromRows (Z*Y) Y) = 0)
    (v : d (translation crossAxis * fromRows (Z*Y) Y) = 0)
    (weight : ∀ D : Plane, d (fromRows (Z*Y) Y * D) = -2 * trace D * p) :
    d (torusTangent * fromRows (Z*Y) Y) = 2*p := by
  have ht : translation (axis * Z + Z * axis) =
      (2 * Z 0 0) • translation axis + Z 0 1 • translation crossAxis := by
    rw [two_translations Z hz]
    ext i j
    cases i <;> cases j <;> simp [translation]
  rw [split_tangent Z Y B hy,ht,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    map_add,map_add,map_smul,map_smul,u,v,weight,vertical_trace Y B hy]
  simp
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
