import Mathlib

/-! The exact Wilson deficit of a commutator of two SU(2) links (unit quaternions).

For unit quaternions `u = a + x`, `v = b + y` (`a, b` real, `x, y` pure imaginary):

* `comm_deficit`: `1 - Re (u v u⁻¹ v⁻¹) = ‖u v - v u‖² / 2`.
* `comm_eq_cross`: `u v - v u = 2 (x × y)`, so `‖u v - v u‖² = 4 ‖x × y‖²`.
* `deficit_cross`: `1 - Re (u v u⁻¹ v⁻¹) = 2 ‖x × y‖²`.
* `cross_lagrange`: `‖x × y‖² = ‖x‖² ‖y‖² - ⟪x, y⟫²`.

So a pair of constant link modes costs exactly `2 ‖x‖² ‖y‖² sin² θ` per face: positive and quartic in
the link size when `x, y` are not parallel; zero exactly when `u, v` commute (`deficit_zero_iff`).
-/

namespace Foundations.Substitutions.WilsonTick.SU2

open Quaternion

noncomputable section

set_option autoImplicit false

/-- The cross product of the imaginary parts, as a pure quaternion. -/
def cross (u v : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (u * v - v * u)

/-- Squared length of the imaginary part. -/
def imSq (u : ℍ[ℝ]) : ℝ := u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2

/-- Dot product of the imaginary parts. -/
def imDot (u v : ℍ[ℝ]) : ℝ := u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK

lemma norm_sq_eq (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq ‖q‖, ← normSq_eq_norm_mul_self, normSq_def']

lemma inv_unit (u : ℍ[ℝ]) (hu : ‖u‖ = 1) : u⁻¹ = star u := by
  have h : normSq u = 1 := by rw [normSq_eq_norm_mul_self, hu]; norm_num
  rw [inv_def, h, inv_one, one_smul]

/-- **Commutator deficit**: `1 - Re (u v u⁻¹ v⁻¹) = ‖u v - v u‖² / 2` for unit quaternions. -/
theorem comm_deficit (u v : ℍ[ℝ]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - (u * v * u⁻¹ * v⁻¹).re = ‖u * v - v * u‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, inner_def, star_mul, inv_unit u hu, inv_unit v hv, norm_mul, norm_mul, hu, hv]
  have : u * v * (star u * star v) = u * v * star u * star v := by noncomm_ring
  rw [this]; ring

/-- The commutator is twice the cross product of the imaginary parts. -/
theorem comm_eq_cross (u v : ℍ[ℝ]) : u * v - v * u = (2 : ℝ) • cross u v := by
  rw [cross, smul_smul]; norm_num

lemma norm_cross_sq (u v : ℍ[ℝ]) :
    ‖cross u v‖ ^ 2 = (u.imJ * v.imK - u.imK * v.imJ) ^ 2 + (u.imK * v.imI - u.imI * v.imK) ^ 2 +
      (u.imI * v.imJ - u.imJ * v.imI) ^ 2 := by
  rw [norm_sq_eq]; simp [cross, Quaternion.re_smul]; ring

/-- **Exact deficit**: `1 - Re (u v u⁻¹ v⁻¹) = 2 ‖x × y‖²`. -/
theorem deficit_cross (u v : ℍ[ℝ]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - (u * v * u⁻¹ * v⁻¹).re = 2 * ‖cross u v‖ ^ 2 := by
  rw [comm_deficit u v hu hv, comm_eq_cross, norm_smul, mul_pow]
  norm_num; ring

/-- Lagrange identity: `‖x × y‖² = ‖x‖² ‖y‖² - ⟪x, y⟫²`. -/
theorem cross_lagrange (u v : ℍ[ℝ]) : ‖cross u v‖ ^ 2 = imSq u * imSq v - imDot u v ^ 2 := by
  rw [norm_cross_sq]; simp only [imSq, imDot]; ring

/-- The deficit vanishes exactly on commuting pairs. -/
theorem deficit_zero_iff (u v : ℍ[ℝ]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - (u * v * u⁻¹ * v⁻¹).re = 0 ↔ u * v = v * u := by
  rw [comm_deficit u v hu hv, ← sub_eq_zero (a := u * v)]
  constructor
  · intro h
    have : ‖u * v - v * u‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  · intro h; rw [h]; simp

/-- **Quartic size**: with `|x|, |y| ≤ ε`, the deficit is at most `2 ε⁴`; it equals
`2 |x|² |y|² sin² θ`. -/
theorem deficit_le (u v : ℍ[ℝ]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - (u * v * u⁻¹ * v⁻¹).re = 2 * (imSq u * imSq v - imDot u v ^ 2) ∧
      1 - (u * v * u⁻¹ * v⁻¹).re ≤ 2 * imSq u * imSq v := by
  rw [deficit_cross u v hu hv, cross_lagrange]
  exact ⟨rfl, by nlinarith [sq_nonneg (imDot u v)]⟩

end

end Foundations.Substitutions.WilsonTick.SU2
