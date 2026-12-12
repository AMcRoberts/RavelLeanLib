import Foundations.Substitutions.WilsonTick.Inject
import Foundations.Substitutions.WilsonTick.HolonomyAnchor
import Foundations.Substitutions.WilsonTick.Shared

/-! The adjoint discrepancy of a centered conditional SU(2) draw. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset Quaternion SU2
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (K)

noncomputable section

set_option autoImplicit false

attribute [local fun_prop] Quaternion.continuous_imI Quaternion.continuous_imJ
  Quaternion.continuous_imK

def transSecond (κ : ℝ) : ℝ := ∫ y, (y : ℍ[ℝ]).imI ^ 2 * fc κ y ∂σ

/-- Mixed color terms cancel in the centered radial law. -/
theorem mean_cross_sq (κ : ℝ) (x : ℍ[ℝ]) :
    (∫ y, ‖cross (y : ℍ[ℝ]) x‖ ^ 2 * fc κ y ∂σ) = 2 * transSecond κ * imSq x := by
  let c : Fin 6 → ℝ := ![x.imJ ^ 2 + x.imK ^ 2, x.imI ^ 2 + x.imK ^ 2,
    x.imI ^ 2 + x.imJ ^ 2, -2 * x.imI * x.imJ, -2 * x.imI * x.imK, -2 * x.imJ * x.imK]
  let f : Fin 6 → ℍ[ℝ] → ℝ := ![fun y => y.imI ^ 2, fun y => y.imJ ^ 2, fun y => y.imK ^ 2,
    fun y => y.imI * y.imJ, fun y => y.imI * y.imK, fun y => y.imJ * y.imK]
  have hf (i : Fin 6) : Continuous (f i) := by fin_cases i <;> simp [f] <;> fun_prop
  calc
    _ = ∫ y, (∑ i ∈ (Finset.univ : Finset (Fin 6)), c i * f i (y : ℍ[ℝ])) * fc κ y ∂σ := by
      apply integral_congr_ae
      filter_upwards with y
      congr 1
      rw [norm_cross_sq]
      simp [Fin.sum_univ_succ, c, f]
      ring
    _ = ∑ i ∈ (Finset.univ : Finset (Fin 6)), c i * ∫ y, f i (y : ℍ[ℝ]) * fc κ y ∂σ :=
      int_sum _ c f hf
    _ = _ := by
      simp [Fin.sum_univ_succ, c, f, E_JJ, E_KK, E_IJ, E_IK, E_JK, transSecond, imSq]
      ring

/-- The conditional single-link draw changes only the nonscalar part in this
quadratic adjoint comparison. -/
theorem mean_adjoint_defect (κ : ℝ) (x : ℍ[ℝ]) :
    (∫ y, ‖(y : ℍ[ℝ]) * x * (y : ℍ[ℝ])⁻¹ - x‖ ^ 2 * fc κ y ∂σ) =
      8 * transSecond κ * imSq x := by
  simp_rw [adjoint_defect_sq _ x (unit_of _), mul_assoc]
  rw [integral_const_mul, mean_cross_sq]
  ring

theorem mean_adjoint_defect_lower {κ : ℝ} (x : ℍ[ℝ]) (hκ2 : 2 ≤ κ)
    (hκK : 16 * Real.exp (-2) * K / c0 ≤ κ) :
    8 * (c0 / κ / 3) * imSq x ≤
      ∫ y, ‖(y : ℍ[ℝ]) * x * (y : ℍ[ℝ])⁻¹ - x‖ ^ 2 * fc κ y ∂σ := by
  rw [mean_adjoint_defect]
  have hx : 0 ≤ imSq x := by unfold imSq; positivity
  have hlow : c0 / κ / 3 ≤ transSecond κ := Ey2_lower hκ2 hκK
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (by norm_num)) hx

/-- The component of the averaged conjugation in its original direction. -/
theorem mean_adjoint_inner {κ : ℝ} (hκ : 1 ≤ κ) (x : ℍ[ℝ]) :
    (∫ y, inner ℝ (transport (y : ℍ[ℝ]) x) x * fc κ y ∂σ) =
      ‖x‖ ^ 2 - 4 * transSecond κ * imSq x := by
  let f : ℍ[ℝ] → ℝ := fun y => inner ℝ (transport y x) x
  have hf : Continuous f := by unfold f transport; fun_prop
  have base (y : S3) : ‖transport (y : ℍ[ℝ]) x - x‖ ^ 2 =
      2 * ‖x‖ ^ 2 - 2 * f y := by
    have hy := unit_of y
    have he : ‖transport (y : ℍ[ℝ]) x‖ = ‖x‖ := by
      simp [transport, norm_mul, hy]
    rw [norm_sub_sq_real, he]
    unfold f
    ring
  have h := mean_adjoint_defect κ x
  simp_rw [inv_unit _ (unit_of _)] at h
  change (∫ y, ‖transport (y : ℍ[ℝ]) x - x‖ ^ 2 * fc κ y ∂σ) = _ at h
  simp_rw [base, sub_mul, mul_assoc] at h
  rw [integral_sub (((integrable_cont (fc_cont κ)).const_mul (‖x‖ ^ 2)).const_mul 2)
    ((integrable_cont (cont_fc_mul hf)).const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, fc_int hκ, mul_one] at h
  change (∫ y, f y * fc κ y ∂σ) = _
  linarith

private lemma transport_inner (y x z : ℍ[ℝ]) :
    inner ℝ (transport y x) z = inner ℝ x (transport (star y) z) := by
  rw [Quaternion.inner_def, Quaternion.inner_def]
  simp only [transport, star_mul, star_star]
  have h (u v : ℍ[ℝ]) : (u * v).re = (v * u).re := by
    simp only [Quaternion.re_mul]; ring
  rw [show y * x * star y * star z = y * (x * star y * star z) by noncomm_ring, h y]
  congr 1; noncomm_ring

/-- The centered draw fixes the scalar channel and multiplies the imaginary
channel by `1 - 4 * transSecond κ`. -/
theorem mean_adjoint_pair {κ : ℝ} (hκ : 1 ≤ κ) (x z : ℍ[ℝ]) :
    (∫ y, inner ℝ (transport (y : ℍ[ℝ]) x) z * fc κ y ∂σ) =
      inner ℝ x z - 4 * transSecond κ * imDot x z := by
  let B (a b : ℍ[ℝ]) : ℝ := ∫ y, inner ℝ (transport (y : ℍ[ℝ]) a) b * fc κ y ∂σ
  change B x z = _
  have bint (a b : ℍ[ℝ]) : Integrable (fun y : S3 => inner ℝ (transport (y : ℍ[ℝ]) a) b * fc κ y) σ := by
    apply integrable_cont (cont_fc_mul (κ := κ) (G := fun y => inner ℝ (transport y a) b) _)
    unfold transport
    fun_prop
  have hs : B x z = B z x := by
    calc
      _ = ∫ y, inner ℝ (transport (star (y : ℍ[ℝ])) z) x * fc κ y ∂σ := by
        apply integral_congr_ae
        filter_upwards with y
        exact congrArg (fun a : ℝ => a * fc κ y)
          ((transport_inner (y : ℍ[ℝ]) x z).trans (real_inner_comm _ _))
      _ = _ := iso_inv starIso (fun q => by change (star q).re = q.re; exact Quaternion.re_star q)
        κ (fun y => inner ℝ (transport y z) x)
  have hadd : B (x + z) (x + z) = B x x + B x z + B z x + B z z := by
    unfold B
    have hex (y : S3) : transport (y : ℍ[ℝ]) (x + z) =
        transport (y : ℍ[ℝ]) x + transport (y : ℍ[ℝ]) z := by
      simp [transport, mul_add, add_mul]
    simp_rw [hex, inner_add_left, inner_add_right, add_mul]
    have h := integral_add ((bint x x).add (bint x z)) ((bint z x).add (bint z z))
    simp only [Pi.add_apply] at h
    rw [h, integral_add (bint x x) (bint x z), integral_add (bint z x) (bint z z)]
    ring
  have hx : B x x = ‖x‖ ^ 2 - 4 * transSecond κ * imSq x := mean_adjoint_inner hκ x
  have hz : B z z = ‖z‖ ^ 2 - 4 * transSecond κ * imSq z := mean_adjoint_inner hκ z
  have hsum : B (x + z) (x + z) = ‖x + z‖ ^ 2 - 4 * transSecond κ * imSq (x + z) :=
    mean_adjoint_inner hκ (x + z)
  have hq : imSq (x + z) = imSq x + imSq z + 2 * imDot x z := by
    simp only [imSq, imDot, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
    ring
  rw [norm_add_sq_real, hq, hadd, hx, hz, ← hs] at hsum
  linarith

def centeredCommutatorDefect (y z : S3) : ℝ :=
  1 - ((y : ℍ[ℝ]) * (z : ℍ[ℝ]) * (y : ℍ[ℝ])⁻¹ * (z : ℍ[ℝ])⁻¹).re

/-- Two independently centered conditional links expose a non-Abelian defect.
The exact scalar coefficient is the product of their transverse variances. -/
theorem mean_centered_commutator (κ η : ℝ) :
    (∫ z : S3, (∫ y : S3, centeredCommutatorDefect y z * fc κ y ∂σ) * fc η z ∂σ) =
      12 * transSecond κ * transSecond η := by
  have hinner (z : S3) :
      (∫ y : S3, centeredCommutatorDefect y z * fc κ y ∂σ) =
        4 * transSecond κ * imSq (z : ℍ[ℝ]) := by
    simp_rw [centeredCommutatorDefect, deficit_cross _ _ (unit_of _) (unit_of _), mul_assoc]
    rw [integral_const_mul, mean_cross_sq]
    ring
  have him : ∫ z : S3, imSq (z : ℍ[ℝ]) * fc η z ∂σ = 3 * transSecond η := by
    let f : Fin 3 → ℍ[ℝ] → ℝ := ![fun x => x.imI ^ 2, fun x => x.imJ ^ 2, fun x => x.imK ^ 2]
    have hf (i : Fin 3) : Continuous (f i) := by fin_cases i <;> simp [f] <;> fun_prop
    have h := int_sum (κ := η) Finset.univ (fun _ : Fin 3 => (1 : ℝ)) f hf
    simp only [f, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, one_mul, add_zero] at h
    rw [E_JJ, E_KK] at h
    have he (z : S3) : imSq (z : ℍ[ℝ]) =
        (z : ℍ[ℝ]).imI ^ 2 + ((z : ℍ[ℝ]).imJ ^ 2 + (z : ℍ[ℝ]).imK ^ 2) := by
      unfold imSq
      ring
    simp_rw [he]
    rw [h]
    unfold transSecond
    ring
  simp_rw [hinner, mul_assoc (4 * transSecond κ)]
  rw [integral_const_mul, him]
  ring

theorem mean_centered_commutator_lower {κ η : ℝ}
    (hκ : 2 ≤ κ) (hη : 2 ≤ η)
    (hκK : 16 * Real.exp (-2) * K / c0 ≤ κ) (hηK : 16 * Real.exp (-2) * K / c0 ≤ η) :
    12 * (c0 / κ / 3) * (c0 / η / 3) ≤
      ∫ z : S3, (∫ y : S3, centeredCommutatorDefect y z * fc κ y ∂σ) * fc η z ∂σ := by
  rw [mean_centered_commutator]
  have h₁ : c0 / κ / 3 ≤ transSecond κ := Ey2_lower hκ hκK
  have h₂ : c0 / η / 3 ≤ transSecond η := Ey2_lower hη hηK
  have h₀ : 0 ≤ c0 / η / 3 := by have := c0_pos; positivity
  have h₃ : 0 ≤ transSecond κ := (by have := c0_pos; positivity : 0 ≤ c0 / κ / 3).trans h₁
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂ h₀ (mul_nonneg (by norm_num) h₃)

end

end Foundations.Substitutions.WilsonTick.Orient
