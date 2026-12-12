import Foundations.Substitutions.WilsonTick.FrontierMatch
import Foundations.Substitutions.WilsonTick.BridgeExchangeLoss
import Foundations.Substitutions.WilsonTick.Commutator

/-! Thermal density bounds and the smaller scale of ordered siblings. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (A A_lower)
open Foundations.Spectral.MatchedExchange (normalized)
open scoped Quaternion

noncomputable section

/-- The normalized conditional density is at most a constant times the
inverse volume of a thermal ball. The center and exterior are arbitrary. -/
theorem bridge_thermal_density_upper (c : ℍ[ℝ]) (hc : ‖c‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (y : S3) :
    normalized σ (fun x : S3 => κ * inner ℝ (x : ℍ[ℝ]) c) y ≤
      (Real.sqrt 2 * Real.pi * Real.exp 1 + Real.exp 2) *
        ((1 + κ) * Real.sqrt (1 + κ)) / (σ Set.univ).toReal := by
  let s := (σ Set.univ).toReal
  let Z := ∫ x : S3, Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ
  have hs : 0 < s := σ_univ_pos
  have ip (x : S3) : |inner ℝ (x : ℍ[ℝ]) c| ≤ 1 := by
    simpa only [unit_of x, hc, mul_one] using abs_real_inner_le_norm (x : ℍ[ℝ]) c
  have hnum : Real.exp (κ * inner ℝ (y : ℍ[ℝ]) c) ≤ Real.exp κ := by
    apply Real.exp_le_exp.mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp (ip y)).2 hκ
  have hcZ : Continuous fun x : S3 => Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.inner continuous_const))
  change _ / Z ≤ _
  by_cases hκ₁ : 1 ≤ κ
  · have kpos : 0 < κ := by linarith
    have rpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr kpos
    have hA := A_lower hκ₁
    have hsqrt : Real.sqrt (1 / (2 * κ)) = 1 / (Real.sqrt 2 * Real.sqrt κ) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt] at hA
    have zlow : s * Real.exp (κ - 1) / (Real.sqrt 2 * Real.pi * (κ * Real.sqrt κ)) ≤ Z := by
      unfold Z
      rw [cond_norm c hc κ]
      change _ ≤ s * (2 / Real.pi) * (Real.exp κ * A κ)
      have eq : s * Real.exp (κ - 1) / (Real.sqrt 2 * Real.pi * (κ * Real.sqrt κ)) =
          s * (2 / Real.pi) *
            (Real.exp κ * (Real.exp (-1) * (1 / (2 * κ)) * (1 / (Real.sqrt 2 * Real.sqrt κ)))) := by
        rw [show κ - 1 = κ + -1 by ring, Real.exp_add]
        field_simp
      rw [eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le) (by positivity)
    let cap := Real.sqrt 2 * Real.pi * Real.exp 1 * (κ * Real.sqrt κ) / s
    have zpos : 0 < Z := (by positivity :
      0 < s * Real.exp (κ - 1) / (Real.sqrt 2 * Real.pi * (κ * Real.sqrt κ))).trans_le zlow
    have eq : cap * (s * Real.exp (κ - 1) / (Real.sqrt 2 * Real.pi * (κ * Real.sqrt κ))) =
        Real.exp κ := by
      dsimp [cap]
      rw [show κ - 1 = κ + -1 by ring, Real.exp_add, Real.exp_neg]
      field_simp
    have hcap : Real.exp (κ * inner ℝ (y : ℍ[ℝ]) c) / Z ≤ cap := by
      apply (div_le_iff₀ zpos).mpr
      rw [← eq] at hnum
      exact hnum.trans (mul_le_mul_of_nonneg_left zlow (by dsimp [cap]; positivity))
    refine hcap.trans ?_
    dsimp [cap]
    gcongr <;> linarith [Real.exp_pos (2 : ℝ)]
  · have hcL : Real.exp (-κ) * s ≤ Z := by
      unfold Z
      have e : Real.exp (-κ) * s = ∫ _x : S3, Real.exp (-κ) ∂σ := by
        rw [integral_const, smul_eq_mul, mul_comm]
        rfl
      rw [e]
      apply integral_mono (integrable_const _) (integrable_cont hcZ)
      intro x
      change Real.exp (-κ) ≤ _
      apply Real.exp_le_exp.mpr
      simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (abs_le.mp (ip x)).1 hκ
    have zpos : 0 < Z := (mul_pos (Real.exp_pos _) hs).trans_le hcL
    have hb : Real.exp (κ * inner ℝ (y : ℍ[ℝ]) c) / Z ≤ Real.exp 2 / s := by
      apply (div_le_div_iff₀ zpos hs).mpr
      have hh : Real.exp κ ≤ Real.exp 2 * Real.exp (-κ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        _ ≤ Real.exp κ * s := mul_le_mul_of_nonneg_right hnum hs.le
        _ ≤ Real.exp 2 * Real.exp (-κ) * s := mul_le_mul_of_nonneg_right hh hs.le
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcL (Real.exp_pos _).le
    refine hb.trans ?_
    have h₁ : 1 ≤ (1 + κ) * Real.sqrt (1 + κ) := by
      calc
        1 = 1 * Real.sqrt (1 : ℝ) := by simp
        _ ≤ _ := by gcongr <;> linarith
    apply div_le_div_of_nonneg_right _ hs.le
    calc
      Real.exp 2 ≤ Real.sqrt 2 * Real.pi * Real.exp 1 + Real.exp 2 := by
        have h : 0 ≤ Real.sqrt 2 * Real.pi * Real.exp 1 := by positivity
        linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁

/-- Reversing ordered factors changes the readout by a product of the two
displacements from the identity. -/
theorem ordered_siblings_product (a b : ℍ[ℝ]) :
    ‖a * b - b * a‖ ≤ 2 * ‖a - 1‖ * ‖b - 1‖ := by
  have he : a * b - b * a = (a - 1) * (b - 1) - (b - 1) * (a - 1) := by
    noncomm_ring
  rw [he]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul]
  ring

theorem ordered_siblings_at_crossing_scale {β : ℝ} (hβ : 0 ≤ β) (a b : ℍ[ℝ])
    (ha : ‖a - 1‖ ≤ 1 / Real.sqrt (2 * (1 + β)))
    (hb : ‖b - 1‖ ≤ 1 / Real.sqrt (2 * (1 + β))) :
    ‖a * b - b * a‖ ≤ 1 / (1 + β) := by
  have hp : 0 < 2 * (1 + β) := by positivity
  calc
    _ ≤ 2 * ‖a - 1‖ * ‖b - 1‖ := ordered_siblings_product a b
    _ ≤ 2 * (1 / Real.sqrt (2 * (1 + β))) ^ 2 := by
      rw [mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by
      rw [div_pow, Real.sq_sqrt hp.le]
      field_simp

/-- One short angular edit of an existing thermal sample is bounded by
the product of its thermal displacement and the edit size. -/
theorem centered_conjugation_distance (q a : ℍ[ℝ]) (ha : ‖a‖ = 1) :
    ‖a⁻¹ * q * a - q‖ ≤ 2 * ‖a - 1‖ * ‖q - 1‖ := by
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have eq : a * (a⁻¹ * q * a - q) = q * a - a * q := by
    rw [mul_sub, ← mul_assoc a (a⁻¹ * q) (a), ← mul_assoc a (a⁻¹) q,
      mul_inv_cancel₀ ha', one_mul]
  calc
    _ = ‖a * (a⁻¹ * q * a - q)‖ := by rw [norm_mul, ha, one_mul]
    _ = ‖a * q - q * a‖ := by rw [eq, norm_sub_rev]
    _ ≤ _ := ordered_siblings_product a q

end

end Foundations.Substitutions.WilsonTick.Orient
