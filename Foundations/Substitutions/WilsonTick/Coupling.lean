import Foundations.Substitutions.WilsonTick.Paired

/-! Coupling two conditional link updates with shared radial and angular noise.

Conditional on its exterior, an SU(2) link is `x` with law `∝ e^{κ ⟪x, c⟫} dσ(x)` (center `c`,
strength `κ`). Writing `x = c y` the *centered draw* `y` has law `∝ e^{κ Re y} dσ(y)`
(`translate_law`), the same for every center. Coupling two updates by using the same `y`
(the same radial and the same angular noise) for both:

* equal strengths: `‖c y - c' y‖ = ‖c - c'‖` exactly (`shared_dist`), so only the center
  mismatch remains;
* unequal strengths: the centered radial densities `p_κ(v) = e^{-κv} √(v(2-v)) / A(κ)` differ in
  `L¹` by at most `16 K log(κ'/κ)` for `1 ≤ κ ≤ κ'` (`rad_tv`), using `p_{κ'} ≤ (A κ / A κ') p_κ` and
  `A(κ') ≥ A(κ) (1 - (κ' - κ) E_κ v)` with the radial mean bound `κ E_κ v ≤ 2K`;
* on the sphere the centered densities `f_κ = e^{κ Re y} / Z_κ` have the same `L¹` distance
  (`sphere_l1`), so the probability that the shared centered draw cannot be used for both updates
  (`1 - ∫ min(f_κ, f_κ')`) is at most `8 K log(κ'/κ)`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Quaternion
open Foundations.Substitutions.WilsonTick.Bridge (S3 σ_univ_pos)
open Foundations.Substitutions.WilsonTick.Sphere (σ onSphere mulLeftIso sphere_mul_left)
open Foundations.Substitutions.WilsonTick.Radial (rad A K mean_bound A_pos rad_nonneg rad_cont rad_int)
open scoped Real

noncomputable section

set_option autoImplicit false

/-! ### Translation of a centered draw -/

lemma re_conj (c y : ℍ[ℝ]) (hc : ‖c‖ = 1) : (c * y * star c).re = y.re := by
  have hn := SU2.norm_sq_eq c
  rw [hc] at hn
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination (-y.re) * hn

/-- Left multiplication by a unit quaternion, on the sphere. -/
def lmul (c : ℍ[ℝ]) (hc : ‖c‖ = 1) : S3 → S3 := onSphere (mulLeftIso c hc)

lemma lmul_emb (c : ℍ[ℝ]) (hc : ‖c‖ = 1) : MeasurableEmbedding (lmul c hc) := by
  have hcont : Continuous (lmul c hc) :=
    ((mulLeftIso c hc).continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective (lmul c hc) := fun x y h => by
    apply Subtype.ext
    have h' := congr_arg Subtype.val h
    exact (mulLeftIso c hc).injective h'
  exact (hcont.isClosedEmbedding hinj).measurableEmbedding

/-- **Translation**: the centered draw moved to the center `c` has the conditional law. -/
theorem translate_law (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (κ : ℝ) (f : ℍ[ℝ] → ℝ) :
    ∫ y, f (c * y) * Real.exp (κ * (y : ℍ[ℝ]).re) ∂σ =
      ∫ x, f x * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
  have h := (sphere_mul_left c hc).integral_comp (lmul_emb c hc)
    (fun x : S3 => f x * Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hi : inner ℝ ((onSphere (mulLeftIso c hc) y : S3) : ℍ[ℝ]) c = (y : ℍ[ℝ]).re :=
    (Quaternion.inner_def _ _).trans (re_conj c y hc)
  dsimp only
  rw [hi]; rfl

/-- **Shared draw, equal strengths**: only the center mismatch remains. -/
theorem shared_dist (c c' : ℍ[ℝ]) (y : S3) : ‖c * y - c' * y‖ = ‖c - c'‖ := by
  rw [← sub_mul, norm_mul]
  have : ‖(y : ℍ[ℝ])‖ = 1 := by simpa using y.2
  rw [this, mul_one]

/-! ### Radial total variation -/

lemma K_ge : 16 ≤ K := by
  unfold Radial.K
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have h2 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  nlinarith

/-- The normalized radial density. -/
def pd (κ v : ℝ) : ℝ := rad κ v / A κ

lemma rad_shift (κ δ v : ℝ) : rad (κ + δ) v = Real.exp (-(δ * v)) * rad κ v := by
  unfold Radial.rad; rw [← mul_assoc, ← Real.exp_add]; ring_nf

lemma rad_mono {κ κ' : ℝ} (h : κ ≤ κ') {v : ℝ} (hv : 0 ≤ v) : rad κ' v ≤ rad κ v := by
  unfold Radial.rad
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.sqrt_nonneg _)

lemma A_anti {κ κ' : ℝ} (h : κ ≤ κ') : A κ' ≤ A κ :=
  intervalIntegral.integral_mono_on (by norm_num) ((rad_cont _).intervalIntegrable _ _)
    ((rad_cont _).intervalIntegrable _ _) fun v hv => rad_mono h hv.1

lemma pd_int {κ : ℝ} (hκ : 1 ≤ κ) : ∫ v in (0 : ℝ)..2, pd κ v = 1 := by
  unfold pd; rw [intervalIntegral.integral_div]; exact div_self (A_pos hκ).ne'

lemma pd_nonneg {κ : ℝ} (hκ : 1 ≤ κ) (v : ℝ) : 0 ≤ pd κ v :=
  div_nonneg (rad_nonneg κ v) (A_pos hκ).le

lemma pd_cont (κ : ℝ) : Continuous (pd κ) := (rad_cont κ).div_const _

/-- `A (κ + δ) ≥ A κ (1 - 2 K δ / κ)`. -/
lemma A_lower_shift {κ : ℝ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 ≤ δ) :
    A κ * (1 - 2 * K * δ / κ) ≤ A (κ + δ) := by
  have hκ0 : 0 < κ := by linarith
  have hA := A_pos hκ
  have hm := mean_bound hκ
  rw [div_le_iff₀ hA] at hm
  have hB : ∫ v in (0 : ℝ)..2, κ * v * rad κ v = κ * ∫ v in (0 : ℝ)..2, v * rad κ v := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext v; ring
  rw [hB] at hm
  have hBb : ∫ v in (0 : ℝ)..2, v * rad κ v ≤ 2 * K * A κ / κ := by
    rw [le_div_iff₀ hκ0]; linarith
  have hlow : ∫ v in (0 : ℝ)..2, (1 - δ * v) * rad κ v ≤ A (κ + δ) :=
    intervalIntegral.integral_mono_on (by norm_num) (rad_int κ _ (by fun_prop))
      ((rad_cont _).intervalIntegrable _ _) fun v _ => by
        rw [rad_shift]
        have := Real.add_one_le_exp (-(δ * v))
        nlinarith [rad_nonneg κ v]
  have hsplit : ∫ v in (0 : ℝ)..2, (1 - δ * v) * rad κ v =
      A κ - δ * ∫ v in (0 : ℝ)..2, v * rad κ v := by
    unfold Radial.A
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((rad_cont κ).intervalIntegrable _ _) ((rad_int κ (fun v => v) continuous_id).const_mul δ)]
    congr 1; funext v; ring
  calc A κ * (1 - 2 * K * δ / κ) = A κ - δ * (2 * K * A κ / κ) := by ring
    _ ≤ A κ - δ * ∫ v in (0 : ℝ)..2, v * rad κ v := by nlinarith
    _ = _ := hsplit.symm
    _ ≤ A (κ + δ) := hlow

/-- **Radial `L¹` comparison**: `∫₀² |p_{κ'} - p_κ| ≤ 16 K log (κ'/κ)` for `1 ≤ κ ≤ κ'`. -/
theorem rad_tv {κ κ' : ℝ} (hκ : 1 ≤ κ) (hκκ : κ ≤ κ') :
    ∫ v in (0 : ℝ)..2, |pd κ' v - pd κ v| ≤ 16 * K * Real.log (κ' / κ) := by
  have hκ0 : 0 < κ := by linarith
  have hκ' : 1 ≤ κ' := hκ.trans hκκ
  have hA := A_pos hκ
  have hA' := A_pos hκ'
  have hK := K_ge
  set R := A κ / A κ'
  have hR1 : 1 ≤ R := by rw [le_div_iff₀ hA', one_mul]; exact A_anti hκκ
  have hint : IntervalIntegrable (fun v => |pd κ' v - pd κ v|) volume 0 2 :=
    (((pd_cont κ').sub (pd_cont κ)).abs).intervalIntegrable _ _
  -- always `≤ 2`
  have h2 : ∫ v in (0 : ℝ)..2, |pd κ' v - pd κ v| ≤ 2 := by
    have := intervalIntegral.integral_mono_on (g := fun v => pd κ' v + pd κ v)
      (by norm_num : (0 : ℝ) ≤ 2) hint
      ((((pd_cont κ').add (pd_cont κ) : Continuous fun v => pd κ' v + pd κ v)).intervalIntegrable 0 2) fun v _ => by
        rw [abs_le]; constructor <;> linarith [pd_nonneg hκ v, pd_nonneg hκ' v]
    rw [intervalIntegral.integral_add ((pd_cont κ').intervalIntegrable _ _) ((pd_cont κ).intervalIntegrable _ _),
      pd_int hκ', pd_int hκ] at this
    linarith
  -- `≤ 2 (R - 1)`
  have hR : ∫ v in (0 : ℝ)..2, |pd κ' v - pd κ v| ≤ 2 * (R - 1) := by
    have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 2, |pd κ' v - pd κ v| ≤
        (R * pd κ v - pd κ' v) + (R * pd κ v - pd κ v) := fun v hv => by
      have h1 : pd κ' v ≤ R * pd κ v := by
        unfold pd
        rw [show R * (rad κ v / A κ) = rad κ v / A κ' by
          simp only [R]; field_simp]
        exact div_le_div_of_nonneg_right (rad_mono hκκ hv.1) hA'.le
      have h3 : pd κ v ≤ R * pd κ v := le_mul_of_one_le_left (pd_nonneg hκ v) hR1
      rw [abs_le]; constructor <;> linarith
    have hgi : IntervalIntegrable (fun v => (R * pd κ v - pd κ' v) + (R * pd κ v - pd κ v))
        volume 0 2 :=
      (((continuous_const.mul (pd_cont κ)).sub (pd_cont κ')).add
        ((continuous_const.mul (pd_cont κ)).sub (pd_cont κ))).intervalIntegrable 0 2
    have := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2) hint hgi hpt
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, pd_int hκ, pd_int hκ'] at this
    · linarith
    all_goals first
      | exact (pd_cont _).intervalIntegrable _ _
      | exact (continuous_const.mul (pd_cont _)).intervalIntegrable _ _
      | exact ((continuous_const.mul (pd_cont _)).sub (pd_cont _)).intervalIntegrable _ _
  set x := κ' / κ with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hκ0, one_mul]; exact hκκ
  have hlog : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos (by linarith)
  have hδ : κ' - κ = κ * (x - 1) := by rw [hx]; field_simp
  by_cases hs : 2 * K * (κ' - κ) / κ ≤ 1 / 2
  · have hlow := A_lower_shift hκ (δ := κ' - κ) (by linarith)
    rw [add_sub_cancel] at hlow
    set y := 2 * K * (κ' - κ) / κ
    have hy0 : 0 ≤ y := by positivity
    have hRle : R ≤ 1 + 2 * y := by
      simp only [R]
      rw [div_le_iff₀ hA']
      nlinarith [mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ 1 + 2 * y),
        mul_nonneg (mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ 1 - 2 * y)) hA.le]
    have hy : y = 2 * K * (x - 1) := by simp only [y]; rw [hδ]; field_simp
    have hx2 : x ≤ 2 := by
      have : 2 * K * (x - 1) ≤ 1 / 2 := hy ▸ hs
      nlinarith
    have hlog2 : x - 1 ≤ 2 * Real.log x := by
      have : (x - 1) / x ≤ Real.log x := by
        rw [div_eq_mul_inv, sub_mul, mul_inv_cancel₀ (by linarith), one_mul]; exact hlog
      rw [div_le_iff₀ (by linarith)] at this
      nlinarith [Real.log_nonneg hx1]
    calc ∫ v in (0 : ℝ)..2, |pd κ' v - pd κ v| ≤ 2 * (R - 1) := hR
      _ ≤ 4 * y := by linarith
      _ = 8 * K * (x - 1) := by rw [hy]; ring
      _ ≤ 16 * K * Real.log x := by nlinarith
  · push Not at hs
    have hy : 2 * K * (x - 1) > 1 / 2 := by
      have : 2 * K * (κ' - κ) / κ = 2 * K * (x - 1) := by rw [hδ]; field_simp
      linarith
    have hxl : 1 / (4 * K + 1) ≤ Real.log x := by
      refine le_trans ?_ hlog
      rw [div_le_iff₀ (by linarith), sub_mul, inv_mul_eq_div]
      rw [show (4 * K + 1) / x = (4 * K + 1) * x⁻¹ by ring]
      have hxpos : 0 < x := by linarith
      have : x⁻¹ * (4 * K * (x - 1)) ≥ x⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hxpos.le); linarith
      have hxx : x⁻¹ * x = 1 := inv_mul_cancel₀ hxpos.ne'
      nlinarith
    have : 2 ≤ 16 * K * Real.log x := by
      have h4 : 0 < 4 * K + 1 := by linarith
      have := mul_le_mul_of_nonneg_left hxl (by linarith : (0 : ℝ) ≤ 16 * K)
      rw [mul_one_div] at this
      have h5 : 2 ≤ 16 * K / (4 * K + 1) := by rw [le_div_iff₀ h4]; linarith
      linarith
    linarith

/-! ### The centered densities on the sphere -/

/-- The centered normalizer `Z_κ = ∫ e^{κ Re y} dσ`. -/
def Zc (κ : ℝ) : ℝ := ∫ y, Real.exp (κ * (y : ℍ[ℝ]).re) ∂σ

/-- The centered density `f_κ = e^{κ Re y} / Z_κ`. -/
def fc (κ : ℝ) (y : S3) : ℝ := Real.exp (κ * (y : ℍ[ℝ]).re) / Zc κ

lemma inner_one (y : ℍ[ℝ]) : inner ℝ y (1 : ℍ[ℝ]) = y.re := by
  rw [Quaternion.inner_def, star_one, mul_one]

/-- The sphere constant. -/
def Cs : ℝ := (σ Set.univ).toReal * (2 / π)

lemma Zc_eq (κ : ℝ) : Zc κ = Cs * (Real.exp κ * A κ) := by
  have h := cond_norm 1 (by simp) κ
  simp only [inner_one] at h
  exact h

/-- **The sphere `L¹` distance of the centered densities equals the radial one**. -/
theorem sphere_l1 {κ κ' : ℝ} (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') :
    ∫ y, |fc κ' y - fc κ y| ∂σ = ∫ v in (0 : ℝ)..2, |pd κ' v - pd κ v| := by
  have hC : 0 < Cs := C_pos
  have hA := A_pos hκ
  have hA' := A_pos hκ'
  set g : ℝ → ℝ := fun v => |Real.exp (κ' * (1 - v)) / Zc κ' - Real.exp (κ * (1 - v)) / Zc κ|
  have hg : Continuous g := by fun_prop
  have h := cond_radial 1 (by simp) 0 g hg
  simp only [zero_mul, Real.exp_zero, mul_one, one_mul, inner_one] at h
  have e1 : ∀ y : S3, g (1 - (y : ℍ[ℝ]).re) = |fc κ' y - fc κ y| := fun y => by
    simp only [g, fc, sub_sub_cancel]
  simp only [e1] at h
  rw [h]
  have e2 : ∀ v, g v * rad 0 v = (1 / Cs) * |pd κ' v - pd κ v| := fun v => by
    simp only [g, pd, Radial.rad, zero_mul, neg_zero, Real.exp_zero, one_mul, Zc_eq]
    rw [← abs_of_nonneg (Real.sqrt_nonneg (v * (2 - v))), ← abs_mul, ← abs_of_pos (one_div_pos.mpr hC),
      ← abs_mul]
    congr 1
    have ex : ∀ s : ℝ, Real.exp (s * (1 - v)) = Real.exp s * Real.exp (-(s * v)) := fun s => by
      rw [← Real.exp_add]; ring_nf
    rw [ex, ex]
    field_simp
    try rw [abs_of_nonneg (Real.sqrt_nonneg (v * (2 - v)))]
  simp_rw [e2]
  rw [intervalIntegral.integral_const_mul]
  unfold Cs at hC ⊢
  have hσ := σ_univ_pos
  field_simp

end

end Foundations.Substitutions.WilsonTick.Orient
