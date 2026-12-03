import Mathlib

/-! The native two-sheet quantum frame algebra. This is a uniform
construction on a complex doublet, not a substitution-specific example. -/
namespace Foundations.Substitutions.Model

def sheetExchangeMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0,-Complex.I;Complex.I,0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]

theorem sheetExchange_unitary : sheetExchangeMatrix∈Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sheetExchangeMatrix,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose]

theorem sheetExchange_determinant : sheetExchangeMatrix.det = -1 := by
  norm_num [sheetExchangeMatrix,Matrix.det_fin_two]

/-- In particular the actual swap must not silently be relabeled as an
SU(2) matrix. Its faithful native connection lies in U(2). -/
theorem sheetExchange_not_determinant_one : sheetExchangeMatrix.det≠1 := by
  rw [sheetExchange_determinant]
  norm_num

theorem twoSheet_hermitian_decomposition (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hermitian : A.IsHermitian) :
    A=(((A 0 0).re+(A 1 1).re)/2:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)+
      (A 0 1).re • sheetExchangeMatrix+(-(A 0 1).im) • pauliY+
      (((A 0 0).re-(A 1 1).re)/2:ℝ) • pauliZ := by
  have diagonal0 := congrArg Complex.im (hermitian.apply 0 0)
  have diagonal1 := congrArg Complex.im (hermitian.apply 1 1)
  have offDiagonal := hermitian.apply 1 0
  have offReal := congrArg Complex.re offDiagonal
  have offImaginary := congrArg Complex.im offDiagonal
  simp only [Complex.star_def,Complex.conj_re,Complex.conj_im] at diagonal0 diagonal1 offReal offImaginary
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [sheetExchangeMatrix,pauliY,pauliZ,Matrix.smul_apply,Matrix.one_apply] <;> linarith

theorem twoSheet_nonabelian_bracket :
    sheetExchangeMatrix*pauliY-pauliY*sheetExchangeMatrix=(2*Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sheetExchangeMatrix,pauliY,pauliZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;> ring

/-- The fundamental traceless doublet Casimir, with generators σ_j/2. -/
theorem fundamental_doublet_casimir :
    (1/4:ℂ) • (sheetExchangeMatrix*sheetExchangeMatrix+pauliY*pauliY+pauliZ*pauliZ)=
      (3/4:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sheetExchangeMatrix,pauliY,pauliZ,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,Matrix.one_apply]

end Foundations.Substitutions.Model
