import Foundations.Substitutions.Dynamics.ContactTheory
open Foundations.Substitutions.Dynamics.ContactTheory Foundations.WordSubstitution

def sigE : Substitution (Fin 3) := ![[0, 1, 0], [1, 2], [2, 0, 1]]

noncomputable def betaE : ℝ := (3 + Real.sqrt 5) / 2

theorem betaE_sq : betaE ^ 2 = 3 * betaE - 1 := by
  unfold betaE
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

theorem betaE_gt : 2 < betaE := by
  unfold betaE
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem sigE_charpoly_root : (incMat sigE).charpoly.eval betaE = 0 := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp [incMat, sigE, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sub_apply, List.count_cons]
  nlinarith [betaE_sq]

theorem sigE_adj_pos : ∀ c, 0 < (Matrix.adjugate (Matrix.scalar (Fin 3) betaE - incMat sigE)) 0 c := by
  intro c
  fin_cases c <;>
  (simp [Matrix.adjugate_fin_three, incMat, sigE, Matrix.scalar_apply, Matrix.sub_apply] <;>
    nlinarith [betaE_sq, betaE_gt])

noncomputable def wE : Weight sigE :=
  Weight.ofAdjugate sigE betaE (by linarith [betaE_gt]) sigE_charpoly_root 0 sigE_adj_pos
