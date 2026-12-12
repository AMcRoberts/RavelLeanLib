import Foundations.Substitutions.WilsonTick.Sweep

/-! The refinement test of the sweep comparison, and the first-moment comparison.

**Test.** `Sweep` gives a per-link stochastic injection `E[stoch²] ≤ 24 K |J|²/κ` into the gauge-invariant
curl energy, while the smooth slow mode has `Q = O(m⁻²) ‖h‖²` (`SmoothMode`): relative to `Q` the
admissible injection is `O(m²/β)`, which grows under refinement at fixed physical size (`β ∼ log m`).
The second-moment energy comparison does not survive. The degrading term is the relative-holonomy
rotation `J × Im y` (and `J_re Im y`) of the matched mismatch.

**Changed comparison: first moment.**
* `mean_stoch`: `E_y[stoch] = -E[v] J₀`: the rotation and `J_re Im y` terms vanish exactly in mean
  (`Sweep.odd_mean`), only the radial shrink survives.
* `mean_realized`: `E_y[ε_I] = ε_det - E[v] J_I`, i.e. the mean matched update of the color-`I`
  difference is `(1 - E[v]) · J_I + ε_det`, with no injection.
* `Ev_formula`: `E[v] = (∫₀² v rad κ v dv) / A κ`; `Ev_lower`: `E[v] ≥ c₀ / κ` for `κ ≥ 2`,
  `c₀ = e^{-3/2} / (2√2)`; with `Sweep.mean_v`, `c₀/κ ≤ E[v] ≤ 2K/κ`: the shrink rate is `Θ(1/β)`,
  uniform in the wavelength and in the periodic volume.
* `shrink_gauge`: the mean map `D ↦ r · center(D)` (`r = 1 - E[v]`) multiplies every pure-gauge
  difference `d₀ λ` by `r`: the `Θ(1/β)` contraction acts identically on gauge directions. It is
  heat-bath mixing along gauge orbits, not a mass in the gauge-invariant vacuum sector, and it does
  not decrease the gauge-invariant energy (`shrink_Q`: `Q(r D) = r² Q(D)` only rescales).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (K rad A A_upper A_pos rad_nonneg rad_cont rad_int)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

lemma im_fc_zero (κ : ℝ) (a : Fin 3) : ∫ y, imL a (y : ℍ[ℝ]) * fc κ y ∂σ = 0 :=
  odd_mean a (fun t => Real.exp (κ * t) / Zc κ)

lemma imI_eq (y : ℍ[ℝ]) : y.imI = imL 0 y := rfl
lemma imJ_eq (y : ℍ[ℝ]) : y.imJ = imL 1 y := rfl
lemma imK_eq (y : ℍ[ℝ]) : y.imK = imL 2 y := rfl

/-- **Mean of the stochastic part**: `E[stoch] = -E[v] J₀`. -/
theorem mean_stoch (κ : ℝ) (J0 J1 J2 R : ℝ) :
    ∫ y, stoch J0 J1 J2 R y * fc κ y ∂σ = -J0 * ∫ y, vr y * fc κ y ∂σ := by
  have hc : ∀ a : Fin 3, Continuous fun y : S3 => imL a (y : ℍ[ℝ]) * fc κ y := fun a =>
    ((imL a).continuous_of_finiteDimensional.comp continuous_subtype_val).mul (fc_cont κ)
  have e : ∀ y : S3, stoch J0 J1 J2 R y * fc κ y =
      (-J0 * (vr y * fc κ y) + R * (imL 0 (y : ℍ[ℝ]) * fc κ y)) +
        (J1 * (imL 2 (y : ℍ[ℝ]) * fc κ y) - J2 * (imL 1 (y : ℍ[ℝ]) * fc κ y)) := fun y => by
    unfold stoch vr; rw [imI_eq, imJ_eq, imK_eq]; ring
  simp_rw [e]
  have i0 : Integrable (fun y : S3 => -J0 * (vr y * fc κ y)) σ :=
    (integrable_cont (vr_cont.mul (fc_cont κ))).const_mul _
  have i1 : Integrable (fun y : S3 => R * (imL 0 (y : ℍ[ℝ]) * fc κ y)) σ :=
    (integrable_cont (hc 0)).const_mul _
  have i2 : Integrable (fun y : S3 => J1 * (imL 2 (y : ℍ[ℝ]) * fc κ y)) σ :=
    (integrable_cont (hc 2)).const_mul _
  have i3 : Integrable (fun y : S3 => J2 * (imL 1 (y : ℍ[ℝ]) * fc κ y)) σ :=
    (integrable_cont (hc 1)).const_mul _
  rw [integral_add (f := fun y : S3 => -J0 * (vr y * fc κ y) + R * (imL 0 (y : ℍ[ℝ]) * fc κ y))
      (g := fun y : S3 => J1 * (imL 2 (y : ℍ[ℝ]) * fc κ y) - J2 * (imL 1 (y : ℍ[ℝ]) * fc κ y))
      (i0.add i1) (i2.sub i3),
    integral_add (f := fun y : S3 => -J0 * (vr y * fc κ y))
      (g := fun y : S3 => R * (imL 0 (y : ℍ[ℝ]) * fc κ y)) i0 i1,
    integral_sub (f := fun y : S3 => J1 * (imL 2 (y : ℍ[ℝ]) * fc κ y))
      (g := fun y : S3 => J2 * (imL 1 (y : ℍ[ℝ]) * fc κ y)) i2 i3, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, im_fc_zero, im_fc_zero, im_fc_zero]
  ring

/-- **Mean realized deviation** of the matched update: `E_y[ε_I] = ε_det - E[v] J_I`. -/
theorem mean_realized (hn : 2 ≤ (n : ℕ)) {κ : ℝ} (hκ : 1 ≤ κ) (U U' : Config SUtwo n)
    (e : Edge (Site n)) (hs : 0 < ‖sq U e‖) :
    ∫ y, (((cq e U - cq e U') * (y : ℍ[ℝ])).imI - center (comp U 0 - comp U' 0) e) * fc κ y ∂σ =
      epsDet U U' e 0 - (∫ y, vr y * fc κ y ∂σ) * Jc U U' e 0 := by
  have e1 : ∀ y : S3, (((cq e U - cq e U') * (y : ℍ[ℝ])).imI - center (comp U 0 - comp U' 0) e) *
      fc κ y = epsDet U U' e 0 * fc κ y +
        stoch (Jc U U' e 0) (Jc U U' e 1) (Jc U U' e 2) (Jre U U' e) y * fc κ y := fun y => by
    rw [realized_eps hn U U' e hs]; unfold stoch; ring
  simp_rw [e1]
  have hs1 : Continuous fun y : S3 =>
      stoch (Jc U U' e 0) (Jc U U' e 1) (Jc U U' e 2) (Jre U U' e) y * fc κ y := by
    unfold stoch
    exact (((((Quaternion.continuous_re.comp continuous_subtype_val).sub continuous_const).mul
      continuous_const).add ((continuous_const.mul
      (Quaternion.continuous_imI.comp continuous_subtype_val)))).add
      ((continuous_const.mul (Quaternion.continuous_imK.comp continuous_subtype_val)).sub
      (continuous_const.mul (Quaternion.continuous_imJ.comp continuous_subtype_val)))).mul (fc_cont κ)
  have ia : Integrable (fun y : S3 => epsDet U U' e 0 * fc κ y) σ :=
    (integrable_cont (fc_cont κ)).const_mul _
  rw [integral_add ia (integrable_cont hs1), integral_const_mul, fc_int hκ, mean_stoch]
  ring

/-! ### Two-sided bounds on the radial shrink -/

/-- `E[v] = (∫₀² v rad κ v) / A κ`. -/
theorem Ev_formula {κ : ℝ} (hκ : 1 ≤ κ) :
    ∫ y, vr y * fc κ y ∂σ = (∫ v in (0 : ℝ)..2, v * rad κ v) / A κ := by
  have h := cond_radial 1 (by simp) κ (fun v => v) continuous_id
  simp only [inner_one] at h
  have hA := A_pos hκ
  have hC : 0 < Cs := C_pos
  have e : ∫ y, vr y * fc κ y ∂σ =
      (∫ x, (1 - (x : ℍ[ℝ]).re) * Real.exp (κ * (x : ℍ[ℝ]).re) ∂σ) / Zc κ := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [vr, fc]; ring
  rw [e, h, Zc_eq]
  have he := Real.exp_pos κ
  unfold Cs at hC ⊢
  rw [mul_div_mul_left _ _ hC.ne', mul_div_mul_left _ _ he.ne']

/-- **Lower bound**: `E[v] ≥ c₀ / κ`, `c₀ = e^{-3/2} / (2√2)`, for `κ ≥ 2`. -/
theorem Ev_lower {κ : ℝ} (hκ : 2 ≤ κ) :
    Real.exp (-(3 / 2)) / (2 * √2) / κ ≤ ∫ y, vr y * fc κ y ∂σ := by
  have hκ1 : (1 : ℝ) ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  rw [Ev_formula hκ1]
  have hA := A_pos hκ1
  have hAu := A_upper hκ0
  have hsk : 0 < √κ := Real.sqrt_pos.mpr hκ0
  have hint : IntervalIntegrable (fun v => v * rad κ v) MeasureTheory.volume 0 2 :=
    rad_int κ (fun v => v) continuous_id
  have h12 : 1 / κ ≤ 2 / κ := by rw [div_le_div_iff_of_pos_right hκ0]; norm_num
  have hsub : ∫ v in (1 / κ)..(2 / κ), v * rad κ v ≤ ∫ v in (0 : ℝ)..2, v * rad κ v :=
    intervalIntegral.integral_mono_interval (by positivity) h12
      (by rw [div_le_iff₀ hκ0]; linarith)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => mul_nonneg hv.1.le (rad_nonneg κ v))
      hint
  set cst := 1 / κ * Real.exp (-2) * (1 / √κ)
  have hpt : ∀ v ∈ Set.Icc (1 / κ) (2 / κ), cst ≤ v * rad κ v := fun v hv => by
    have hv1 : 1 / κ ≤ v := hv.1
    have hv2 : v ≤ 2 / κ := hv.2
    have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hv1
    have hκv : κ * v ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hv2 hκ0.le
      rwa [mul_div_cancel₀ _ hκ0.ne'] at this
    have hv_le1 : v ≤ 1 := hv2.trans (by rw [div_le_iff₀ hκ0]; linarith)
    have hexp : Real.exp (-2) ≤ Real.exp (-(κ * v)) := Real.exp_le_exp.mpr (by linarith)
    have hsq : 1 / √κ ≤ √(v * (2 - v)) := by
      rw [show (1 : ℝ) / √κ = √(1 / κ) by rw [Real.sqrt_div' 1 hκ0.le, Real.sqrt_one]]
      apply Real.sqrt_le_sqrt
      nlinarith
    unfold Radial.rad
    have h1 : 0 ≤ Real.exp (-2) := (Real.exp_pos _).le
    have h2 : 0 ≤ 1 / √κ := by positivity
    calc cst = 1 / κ * Real.exp (-2) * (1 / √κ) := rfl
      _ ≤ v * Real.exp (-(κ * v)) * √(v * (2 - v)) := by gcongr
      _ = _ := by ring
  have hlow : cst * (2 / κ - 1 / κ) ≤ ∫ v in (1 / κ)..(2 / κ), v * rad κ v := by
    have := intervalIntegral.integral_mono_on h12 (intervalIntegrable_const)
      ((rad_int κ (fun v => v) continuous_id).mono_set (by
        rw [Set.uIcc_of_le h12, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
        exact Set.Icc_subset_Icc (by positivity) (by rw [div_le_iff₀ hκ0]; linarith))) hpt
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have hnum : cst * (2 / κ - 1 / κ) ≤ ∫ v in (0 : ℝ)..2, v * rad κ v := hlow.trans hsub
  have hcst0 : 0 ≤ cst * (2 / κ - 1 / κ) := by
    have : 0 ≤ 2 / κ - 1 / κ := by linarith
    positivity
  calc Real.exp (-(3 / 2)) / (2 * √2) / κ
      = cst * (2 / κ - 1 / κ) / (2 * √2 * Real.exp (-(1 / 2)) / (κ * √κ)) := by
        have he : Real.exp (-(3 / 2)) = Real.exp (-2) / Real.exp (-(1 / 2)) := by
          rw [← Real.exp_sub]; norm_num
        rw [he]
        simp only [cst]
        field_simp
        ring
    _ ≤ cst * (2 / κ - 1 / κ) / A κ := div_le_div_of_nonneg_left hcst0 hA hAu
    _ ≤ _ := div_le_div_of_nonneg_right hnum hA.le

/-! ### The shrink is a gauge artifact -/

/-- The mean matched map `D ↦ r · center(D)`. -/
def shrinkMap (r : ℝ) (A : Edge (Site n) → ℝ) (e : Edge (Site n)) : ℝ := r * center A e

/-- **The `Θ(1/β)` shrink acts on pure gauge differences**: `shrinkMap r (d₀ λ) = r · d₀ λ`. -/
theorem shrink_gauge (r : ℝ) (lam : Site n → ℝ) (e : Edge (Site n)) :
    shrinkMap r (d0 lam) e = r * d0 lam e := by
  unfold shrinkMap
  rw [center_fixed _ (d1_gauge lam)]

/-- In the gauge-invariant energy a uniform shrink only rescales: `Q(r D) = r² Q(D)`. -/
theorem shrink_Q (r : ℝ) (A : Edge (Site n) → ℝ) : Q (fun l => r * A l) = r ^ 2 * Q A := Q_smul r A

end

end Foundations.Substitutions.WilsonTick.Orient
