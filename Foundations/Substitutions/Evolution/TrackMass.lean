import Foundations.Substitutions.Evolution.TrackExtent
import Foundations.Substitutions.Model.NeutralAlgebra

/-! A finite transverse model for co-moving carrier tracks in four letters.
Count the three possible forward translations of an oriented edge,
killing a translation if the two origins change. The drift translation
becomes a loop in the quotient. This is an additional choice of transfer
on tracks, distinct from the substitution overlap matrix. -/

namespace Foundations.Substitutions.Evolution.TrackMass
open Foundations.Substitutions.Model Matrix
noncomputable section

def rail : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;0,1]
def fork : Matrix (Fin 3) (Fin 3) ℝ := !![1,1,1;0,1,0;0,0,1]

def energy {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :=
  dotProduct v ((neutralHamiltonian 3 (fun _ => 1) C).mulVec v)

theorem rail_energy (x y : ℝ) :
    9 * energy rail ![x,y] = (2*x-y)^2 + (2*y)^2 := by
  simp [energy,neutralHamiltonian,neutralBoundary,survivalMatrix,rail,
    Matrix.mulVec, dotProduct,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  ring

theorem fork_energy (x y z : ℝ) :
    9 * energy fork ![x,y,z] = (2*x-y-z)^2 + (2*y)^2 + (2*z)^2 := by
  simp [energy,neutralHamiltonian,neutralBoundary,survivalMatrix,fork,
    Matrix.mulVec, dotProduct,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  ring

def railFloor := (9 - Real.sqrt 17)/18
def forkFloor := (2:ℝ)/9

theorem rail_min (x y : ℝ) :
    railFloor * (x^2+y^2) ≤ energy rail ![x,y] := by
  let t := (Real.sqrt 17 - 1)/2
  have pos : 0 < t := by
    unfold t
    nlinarith [Real.sqrt_nonneg (17:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
  have rel : t^2+t=4 := by
    unfold t
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
  have eq : t * (9 * energy rail ![x,y] - (4-t)*(x^2+y^2)) = (t*x-2*y)^2 := by
    rw [rail_energy]
    linear_combination y^2 * rel
  have b := nonneg_of_mul_nonneg_right (eq.symm ▸ sq_nonneg (t*x-2*y) :
    0 ≤ t * (9 * energy rail ![x,y] - (4-t)*(x^2+y^2))) pos
  have e : 9*railFloor=4-t := by unfold railFloor t; ring
  rw [← e] at b
  linarith

theorem rail_attained :
    let t := (Real.sqrt 17 - 1)/2
    energy rail ![2,t] = railFloor * (2^2+t^2) := by
  intro t
  have rel : t^2+t=4 := by
    unfold t
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
  have e : 9*railFloor=4-t := by unfold railFloor t; ring
  apply mul_left_cancel₀ (by norm_num : (9:ℝ) ≠ 0)
  rw [rail_energy,← mul_assoc,e]
  linear_combination t * rel

theorem fork_min (x y z : ℝ) :
    forkFloor * (x^2+y^2+z^2) ≤ energy fork ![x,y,z] := by
  have e := fork_energy x y z
  unfold forkFloor
  nlinarith [sq_nonneg (x-y-z),sq_nonneg (y-z)]

theorem fork_attained :
    energy fork ![2,1,1] = forkFloor * (2^2+1^2+1^2) := by
  unfold forkFloor
  linarith [fork_energy 2 1 1]

theorem floor_ratio (s : ℝ) (hs : 0 < s) :
    (railFloor / s) / (forkFloor / s) = (9 - Real.sqrt 17)/4 := by
  unfold railFloor forkFloor
  field_simp
  ring

/-- For one ordered pair of origins, the measured delay is constant
across the lanes. It is not generally a ground eigenvector. -/
theorem measured (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    energy rail ![a,a] / (2*a^2) = 5/18 ∧
    energy fork ![b,b,b] / (3*b^2) = 8/27 := by
  constructor
  · apply (div_eq_iff (by positivity : (2:ℝ)*a^2 ≠ 0)).mpr
    linarith [rail_energy a a]
  · apply (div_eq_iff (by positivity : (3:ℝ)*b^2 ≠ 0)).mpr
    linarith [fork_energy b b b]

theorem profile_ratio (s : ℝ) (hs : 0 < s) :
    ((5/18:ℝ)/s) / ((8/27:ℝ)/s) = 15/16 := by
  field_simp
  ring
end
end Foundations.Substitutions.Evolution.TrackMass
