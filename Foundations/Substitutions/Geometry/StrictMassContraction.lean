import Mathlib.Data.Real.Basic

/-! The explicit scalar reason a strict weighted neighbor drift forces
vanishing contact mass. No arithmetic proof search selects a witness here. -/
namespace Foundations.Substitutions.Geometry

theorem mass_eq_zero_of_strict_contraction {mass factor : ℝ}
    (nonnegative : 0 ≤ mass) (strict : factor < 1) (bounded : mass ≤ factor*mass) : mass = 0 := by
  rcases eq_or_lt_of_le nonnegative with zero | positive
  · exact zero.symm
  · have smaller : factor*mass < mass := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right strict positive
    exact False.elim ((not_lt_of_ge bounded) smaller)

theorem scaled_drift_lt_one {scale drift expansion : ℝ}
    (positive : 0 < scale) (strict : drift < expansion) (bounded : scale*expansion ≤ 1) :
    scale*drift < 1 :=
  (mul_lt_mul_of_pos_left strict positive).trans_le bounded

end Foundations.Substitutions.Geometry
