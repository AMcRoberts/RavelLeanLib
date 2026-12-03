import Mathlib

namespace Foundations.Substitutions.Model

theorem determinant_four_expansion {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det=
      A 0 0*(A 1 1*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 1*A 3 3-A 2 3*A 3 1)+A 1 3*(A 2 1*A 3 2-A 2 2*A 3 1))-
      A 0 1*(A 1 0*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 2-A 2 2*A 3 0))+
      A 0 2*(A 1 0*(A 2 1*A 3 3-A 2 3*A 3 1)-A 1 1*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 1-A 2 1*A 3 0))-
      A 0 3*(A 1 0*(A 2 1*A 3 2-A 2 2*A 3 1)-A 1 1*(A 2 0*A 3 2-A 2 2*A 3 0)+A 1 2*(A 2 0*A 3 1-A 2 1*A 3 0)) := by
  have minor0 : A.submatrix Fin.succ (0 : Fin 4).succAbove=!![A 1 1,A 1 2,A 1 3; A 2 1,A 2 2,A 2 3; A 3 1,A 3 2,A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have minor1 : A.submatrix Fin.succ (1 : Fin 4).succAbove=!![A 1 0,A 1 2,A 1 3; A 2 0,A 2 2,A 2 3; A 3 0,A 3 2,A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have minor2 : A.submatrix Fin.succ (2 : Fin 4).succAbove=!![A 1 0,A 1 1,A 1 3; A 2 0,A 2 1,A 2 3; A 3 0,A 3 1,A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have minor3 : A.submatrix Fin.succ (3 : Fin 4).succAbove=!![A 1 0,A 1 1,A 1 2; A 2 0,A 2 1,A 2 2; A 3 0,A 3 1,A 3 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,minor0,minor1,minor2,minor3]
  norm_num [Matrix.det_fin_three,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
  <;> ring

end Foundations.Substitutions.Model
