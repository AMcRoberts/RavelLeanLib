-- Directly maintained Lean proof of component actions.
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
set_option maxRecDepth 4096
open scoped Matrix
open Matrix
namespace Foundations.Substitutions.ComponentActions
def basis : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 1, -1], ![1, -1, 2], ![1, 0, -1]]
def rotation : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, -2, 3], ![0, -1, 1]]
def reflectionAction : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 2, -3], ![0, 1, -2]]
def reset : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![2, 0, 1], ![1, 0, 0]]
def complement : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![-2, 0, -1], ![-1, 0, -1]]
def coreProjection : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
def hiddenReset : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![0, 0]]
def aggregateConstant : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, -1], ![-1, 0, 1], ![0, 0, 0]]
def aggregateSlope : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]]
def diagonalConstant : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
def diagonalSlope : Matrix (Fin 3) (Fin 3) ℤ := ![![3, 0, 0], ![0, 0, 0], ![0, 0, 0]]
def aggregate (c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := aggregateConstant + c • aggregateSlope
def reduced (c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := diagonalConstant + c • diagonalSlope
def hiddenDifference : Fin 3 → ℤ := ![0, 2, 1]
theorem rotation_order_three : rotation^3 = 1 := by decide
theorem reflection_order_two : reflectionAction^2 = 1 := by decide
theorem hidden_reset_nilpotent : hiddenReset^2 = 0 := by decide
theorem same_aggregate : rotation + reflectionAction = reset + complement := by decide
theorem projection_preserved : coreProjection * reset = coreProjection := by decide
theorem hidden_difference_nonzero : hiddenDifference ≠ 0 := by decide
theorem hidden_difference_projects_zero : coreProjection.mulVec hiddenDifference = 0 := by decide
theorem reset_merges : reset.mulVec (reset.mulVec hiddenDifference) = 0 := by decide
theorem reconstructed_components (c : ℤ) : basis * reduced c = aggregate c * basis := by
  have h0 : basis * diagonalConstant = aggregateConstant * basis := by decide
  have h1 : basis * diagonalSlope = aggregateSlope * basis := by decide
  simp only [reduced, aggregate, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h0, h1]
#eval reset.mulVec (reset.mulVec hiddenDifference)
#print axioms reconstructed_components
end Foundations.Substitutions.ComponentActions
