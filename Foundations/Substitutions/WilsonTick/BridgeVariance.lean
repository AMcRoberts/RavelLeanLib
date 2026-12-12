import Foundations.Substitutions.WilsonTick.Conditional
import Foundations.Spectral.MatchedExchange

/-! Radial variation of a centered Wilson single-link draw. -/

namespace Foundations.Substitutions.WilsonTick.Radial

open MeasureTheory Real

noncomputable section

/-- Every deterministic centering leaves a radial loss of order `κ⁻²`. -/
theorem centered_radial_lower {κ : ℝ} (hκ : 1 ≤ κ) (m : ℝ) :
    exp (-1) / (2048 * κ ^ 2) ≤
      (∫ v in (0 : ℝ)..2, (v - m) ^ 2 * rad κ v) / A κ := by
  have hk : 0 < κ := by linarith
  let s := 1 / κ
  have hs : 0 < s := one_div_pos.mpr hk
  have hs₁ : s ≤ 1 := (div_le_iff₀ hk).mpr (by simpa using hκ)
  have hks : κ * s = 1 := by dsimp [s]; field_simp
  have intervals : ∃ a b : ℝ, s / 4 ≤ a ∧ b ≤ s ∧ b - a = s / 4 ∧
      ∀ v ∈ Set.Icc a b, (s / 8) ^ 2 ≤ (v - m) ^ 2 := by
    by_cases hm : m ≤ 5 * s / 8
    · refine ⟨3 * s / 4, s, by linarith, le_rfl, by ring, ?_⟩
      rintro v ⟨hv, _⟩
      have h : s / 8 ≤ v - m := by linarith
      gcongr
    · refine ⟨s / 4, s / 2, le_rfl, by linarith, by ring, ?_⟩
      rintro v ⟨_, hv⟩
      have h : s / 8 ≤ m - v := by linarith
      rw [show (v - m) ^ 2 = (m - v) ^ 2 by ring]
      gcongr
  obtain ⟨a, b, ha, hb, hlen, hsep⟩ := intervals
  have ha₀ : 0 ≤ a := by linarith
  have hab : a ≤ b := by linarith
  have hb₂ : b ≤ 2 := by linarith
  let G : ℝ → ℝ := fun v => (v - m) ^ 2 * rad κ v
  have hG : Continuous G := ((continuous_id.sub continuous_const).pow 2).mul (rad_cont κ)
  have hG₀ (v : ℝ) : 0 ≤ G v := mul_nonneg (sq_nonneg _) (rad_nonneg κ v)
  have hpt (v : ℝ) (hv : v ∈ Set.Icc a b) :
      (s / 8) ^ 2 * (exp (-1) * √(s / 4)) ≤ G v := by
    have hv₀ : 0 ≤ v := by linarith [hv.1]
    have hv₁ : v ≤ 1 := by linarith [hv.2]
    have hkv : κ * v ≤ 1 := by
      rw [← hks]
      exact mul_le_mul_of_nonneg_left (hv.2.trans hb) hk.le
    have hprod : s / 4 ≤ v * (2 - v) := by
      have : 0 ≤ v * (1 - v) := mul_nonneg hv₀ (by linarith)
      nlinarith [hv.1]
    have hr : exp (-1) * √(s / 4) ≤ rad κ v := by
      unfold rad
      exact mul_le_mul (exp_le_exp.mpr (by linarith)) (sqrt_le_sqrt hprod)
        (sqrt_nonneg _) (exp_pos _).le
    exact mul_le_mul (hsep v hv) hr (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) (sq_nonneg _)
  have hl := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
    (hG.intervalIntegrable (μ := volume) a b) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hl
  have ht := intervalIntegral.integral_mono_interval ha₀ hab hb₂
    (Filter.Eventually.of_forall hG₀) (hG.intervalIntegrable (μ := volume) 0 2)
  have hsqrt : √(s / 4) = 1 / (2 * √κ) := by
    dsimp [s]
    rw [show 1 / κ / (4 : ℝ) = (1 / κ) / 4 from rfl, sqrt_div (by positivity), sqrt_div zero_le_one,
      sqrt_one, show √(4 : ℝ) = 2 by norm_num]
    ring
  have he : s / 4 * ((s / 8) ^ 2 * (exp (-1) * √(s / 4))) =
      exp (-1) / (512 * (κ ^ 3 * √κ)) := by
    rw [hsqrt]
    dsimp [s]
    field_simp
    ring
  have hlow : exp (-1) / (512 * (κ ^ 3 * √κ)) ≤ ∫ v in (0 : ℝ)..2, G v :=
    he ▸ hl.trans ht
  have hup : A κ ≤ 4 / (κ * √κ) := by
    refine (A_upper hk).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h₁ : √(2 : ℝ) ≤ 2 := by
      exact (sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)).trans_eq (by norm_num)
    have h₂ : exp (-(1 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [mul_le_mul h₁ h₂ (by positivity : 0 ≤ exp (-(1 / 2))) (by norm_num : (0 : ℝ) ≤ 2)]
  rw [le_div_iff₀ (A_pos hκ)]
  calc
    _ ≤ exp (-1) / (2048 * κ ^ 2) * (4 / (κ * √κ)) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    _ = exp (-1) / (512 * (κ ^ 3 * √κ)) := by field_simp; ring
    _ ≤ _ := hlow

end

end Foundations.Substitutions.WilsonTick.Radial

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Real
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Quaternion

noncomputable section

private lemma sphere_cont_integrable {f : S3 → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Wilson single-link radial estimate in any conditional staple frame. -/
theorem conditional_centered_radial_lower (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {κ : ℝ} (hκ : 1 ≤ κ) (m : ℝ) :
    exp (-1) / (2048 * κ ^ 2) ≤
      (∫ x, (1 - inner ℝ (x : ℍ[ℝ]) c - m) ^ 2 *
          exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ) /
        (∫ x, exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ) := by
  rw [cond_radial c hc κ (fun v => (v - m) ^ 2) (by fun_prop), cond_norm c hc κ,
    mul_div_mul_left _ _ C_pos.ne', mul_div_mul_left _ _ (exp_pos κ).ne']
  exact Radial.centered_radial_lower hκ m

/-- The square-root affinity of two Wilson single-link laws is the midpoint
partition integral divided by the geometric mean of the normalizers. -/
theorem staple_sqrt_affinity (s t : ℍ[ℝ]) :
    (∫ q : Foundations.Substitutions.WilsonTick.Bridge.S3,
      (exp (inner ℝ (q : ℍ[ℝ]) s / 2) /
        √(∫ u : Foundations.Substitutions.WilsonTick.Bridge.S3,
          exp (inner ℝ (u : ℍ[ℝ]) s) ∂σ)) *
      (exp (inner ℝ (q : ℍ[ℝ]) t / 2) /
        √(∫ u : Foundations.Substitutions.WilsonTick.Bridge.S3,
          exp (inner ℝ (u : ℍ[ℝ]) t) ∂σ)) ∂σ) =
      (∫ q : Foundations.Substitutions.WilsonTick.Bridge.S3,
        exp ((inner ℝ (q : ℍ[ℝ]) s + inner ℝ (q : ℍ[ℝ]) t) / 2) ∂σ) /
      (√(∫ u : Foundations.Substitutions.WilsonTick.Bridge.S3,
        exp (inner ℝ (u : ℍ[ℝ]) s) ∂σ) *
        √(∫ u : Foundations.Substitutions.WilsonTick.Bridge.S3,
          exp (inner ℝ (u : ℍ[ℝ]) t) ∂σ)) := by
  simp_rw [div_mul_div_comm, ← exp_add, ← add_div]
  rw [integral_div]

/-- After removing the center's scalar contribution, the exponential
likelihood moment costs a squared shift divided by the concentration. -/
theorem centered_staple_moment (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {κ : ℝ} (hκ : 1 ≤ κ) (d : ℍ[ℝ]) :
    (∫ x : Bridge.S3, Real.exp (inner ℝ ((x : ℍ[ℝ]) - c) d) *
      Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ) ≤
      (Radial.K * Real.exp (‖d‖ ^ 2 / κ)) *
        ∫ x : Bridge.S3, Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
  have hκ0 : 0 < κ := by linarith
  have hpt (x : Bridge.S3) :
      inner ℝ ((x : ℍ[ℝ]) - c) d ≤ κ * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2 + ‖d‖ ^ 2 / κ := by
    have hd := Radial.dist_center (x : ℍ[ℝ]) c (by simp) hc
    have hcs := (le_abs_self (inner ℝ ((x : ℍ[ℝ]) - c) d)).trans
      (abs_real_inner_le_norm _ _)
    refine hcs.trans ?_
    rw [show κ * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2 + ‖d‖ ^ 2 / κ =
        (κ ^ 2 * ‖(x : ℍ[ℝ]) - c‖ ^ 2 / 4 + ‖d‖ ^ 2) / κ by
          field_simp
          rw [hd]
          ring]
    exact (le_div_iff₀ hκ0).mpr (by nlinarith only [sq_nonneg (κ * ‖(x : ℍ[ℝ]) - c‖ / 2 - ‖d‖)])
  let f := fun x : Bridge.S3 => Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c)
  let g := fun x : Bridge.S3 => Real.exp (κ * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2)
  have hf : Continuous f := Real.continuous_exp.comp (continuous_const.mul
    (continuous_subtype_val.inner continuous_const))
  have hg : Continuous g := Real.continuous_exp.comp
    ((continuous_const.mul (continuous_const.sub
      (continuous_subtype_val.inner continuous_const))).div_const _)
  have hleft : Continuous (fun x : Bridge.S3 => Real.exp (inner ℝ ((x : ℍ[ℝ]) - c) d) * f x) :=
    (Real.continuous_exp.comp
      ((continuous_subtype_val.sub continuous_const).inner continuous_const)).mul hf
  change (∫ x : Bridge.S3, Real.exp (inner ℝ ((x : ℍ[ℝ]) - c) d) * f x ∂σ) ≤ _
  calc
    _ ≤ ∫ x, Real.exp (‖d‖ ^ 2 / κ) * (g x * f x) ∂σ := by
      apply integral_mono (sphere_cont_integrable hleft)
        (sphere_cont_integrable (continuous_const.mul (hg.mul hf)))
      intro x
      change Real.exp (inner ℝ ((x : ℍ[ℝ]) - c) d) * f x ≤
        Real.exp (‖d‖ ^ 2 / κ) * (Real.exp (κ * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2) * f x)
      calc
        _ ≤ Real.exp (‖d‖ ^ 2 / κ + κ * (1 - inner ℝ (x : ℍ[ℝ]) c) / 2) * f x :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((hpt x).trans_eq (add_comm _ _)))
            (Real.exp_pos _).le
        _ = _ := by rw [Real.exp_add, mul_assoc]
    _ ≤ _ := by
      rw [integral_const_mul]
      have h := mul_le_mul_of_nonneg_left (cond_moment c hc hκ) (Real.exp_pos (‖d‖ ^ 2 / κ)).le
      simpa only [f, g, ← mul_assoc, mul_comm (Real.exp (‖d‖ ^ 2 / κ)) Radial.K] using h

/-- A Wilson single-link draw has common mass at the thermal scale.
The input score is the staple of concentration `κ`, and `d` is the
change of its score vector. -/
theorem thermal_staple_match (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {κ : ℝ} (hκ : 1 ≤ κ) (d : ℍ[ℝ]) :
    1 / (1 + (Radial.K * Real.exp (‖d‖ ^ 2 / κ)) ^ 2) ≤
      ∫ x : S3,
        min (Spectral.MatchedExchange.normalized σ (fun z : S3 => κ * inner ℝ (z : ℍ[ℝ]) c) x)
          (Spectral.MatchedExchange.normalized σ
            (fun z : S3 => κ * inner ℝ (z : ℍ[ℝ]) c + inner ℝ (z : ℍ[ℝ]) d) x) ∂σ := by
  let F := fun x : S3 => κ * inner ℝ (x : ℍ[ℝ]) c
  let f := fun x => Real.exp (F x)
  let Z := ∫ x, f x ∂σ
  have hZ : 0 < Z := by
    change 0 < ∫ x : S3, Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ
    rw [cond_norm c hc κ]
    exact mul_pos C_pos (mul_pos (Real.exp_pos _) (Radial.A_pos hκ))
  let p := fun x => f x / Z
  let r := fun x : S3 => Real.exp (inner ℝ ((x : ℍ[ℝ]) - c) d)
  let M := ∫ x, p x * r x ∂σ
  let A := Radial.K * Real.exp (‖d‖ ^ 2 / κ)
  have cp : Continuous p := ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_subtype_val.inner continuous_const)))).div_const _
  have cr : Continuous r := Real.continuous_exp.comp
    ((continuous_subtype_val.sub continuous_const).inner continuous_const)
  have rp (x : S3) : 0 < r x := Real.exp_pos _
  have pp (x : S3) : 0 < p x := div_pos (Real.exp_pos _) hZ
  have Mp : 0 < M := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (mul_pos (pp x) (rp x)).le)
      (sphere_cont_integrable (cp.mul cr))).mpr
    rw [show Function.support (fun x => p x * r x) = Set.univ from
      Set.eq_univ_of_forall fun x => (mul_pos (pp x) (rp x)).ne']
    exact ENNReal.toReal_pos_iff.mp σ_univ_pos |>.1
  have pm : ∫ x, p x ∂σ = 1 := by
    unfold p
    rw [integral_div, div_self hZ.ne']
  have nm (e : ℍ[ℝ]) :
      (∫ x : S3, p x * Real.exp (inner ℝ ((x : ℍ[ℝ]) - c) e) ∂σ) ≤
      Radial.K * Real.exp (‖e‖ ^ 2 / κ) := by
    have eq (x : S3) :
        p x * Real.exp (inner ℝ ((x : ℍ[ℝ]) - c) e) =
          (Real.exp (inner ℝ ((x : ℍ[ℝ]) - c) e) * f x) / Z := by unfold p; ring
    simp_rw [eq, integral_div]
    exact (div_le_iff₀ hZ).mpr (centered_staple_moment c hc hκ e)
  have cminus : Continuous (fun x => p x / r x) := cp.div cr (fun x => (rp x).ne')
  have hminus : (∫ x, p x / r x ∂σ) ≤ A := by
    simpa only [A, inner_neg_right, norm_neg, Real.exp_neg, div_eq_mul_inv, r] using nm (-d)
  have hplus : M ≤ A := nm d
  have hbudget : M * (∫ x, p x / r x ∂σ) ≤ A ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hplus hminus (integral_nonneg fun x => (div_pos (pp x) (rp x)).le)
      (Mp.le.trans hplus)
  have qeq (x : S3) :
      Spectral.MatchedExchange.normalized σ (fun z : S3 => F z + inner ℝ (z : ℍ[ℝ]) d) x =
        p x * r x / M := by
    let k := Real.exp (inner ℝ c d) * Z
    have hk : 0 < k := mul_pos (Real.exp_pos _) hZ
    have point (w : S3) : Real.exp (F w + inner ℝ (w : ℍ[ℝ]) d) = k * (p w * r w) := by
      have he : Real.exp (F w + inner ℝ (w : ℍ[ℝ]) d) =
          Real.exp (inner ℝ c d) * (f w * r w) := by
        unfold f r
        rw [← Real.exp_add, ← Real.exp_add, inner_sub_left]
        congr 1
        ring
      rw [he]
      unfold k p
      field_simp [hZ.ne']
    unfold Spectral.MatchedExchange.normalized
    simp_rw [point, integral_const_mul]
    exact mul_div_mul_left _ _ hk.ne'
  change 1 / (1 + A ^ 2) ≤
    ∫ x, min (p x) (Spectral.MatchedExchange.normalized σ
      (fun z : S3 => F z + inner ℝ (z : ℍ[ℝ]) d) x) ∂σ
  simp_rw [qeq]
  exact Spectral.MatchedExchange.overlap_of_likelihood_moments p r
    (sphere_cont_integrable cp) (sphere_cont_integrable (cp.mul cr)) (sphere_cont_integrable cminus)
    (fun x => (pp x).le) rp pm Mp (sq_nonneg _) hbudget

/-- A conditional draw reaches the thermal neighborhood with probability
at least three quarters. This uses the actual radial moment bound. -/
theorem staple_thermal_cap_mass (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    (3 : ℝ) / 4 ≤
      ∫ x : S3 in {x | κ * (1 - inner ℝ (x : ℍ[ℝ]) c) ≤ 8 * Radial.K},
        Spectral.MatchedExchange.normalized σ (fun z : S3 => κ * inner ℝ (z : ℍ[ℝ]) c) x ∂σ := by
  let p := Spectral.MatchedExchange.normalized σ (fun z : S3 => κ * inner ℝ (z : ℍ[ℝ]) c)
  let rad := fun x : S3 => κ * (1 - inner ℝ (x : ℍ[ℝ]) c)
  let cap := {x | rad x ≤ 8 * Radial.K}
  have pcont : Continuous p :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.inner continuous_const))).div_const _
  have rcont : Continuous rad := continuous_const.mul
    (continuous_const.sub (continuous_subtype_val.inner continuous_const))
  have hp : Integrable p σ := sphere_cont_integrable pcont
  have hi : Integrable (fun x => rad x * p x) σ := sphere_cont_integrable (rcont.mul pcont)
  have hK : 0 < Radial.K := by unfold Radial.K; positivity
  have hκ0 : 0 ≤ κ := by linarith
  have hZ : 0 < ∫ x : S3, Real.exp (κ * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
    rw [cond_norm c hc κ]
    exact mul_pos C_pos (mul_pos (Real.exp_pos _) (Radial.A_pos hκ))
  have p0 (x : S3) : 0 ≤ p x := div_nonneg (Real.exp_pos _).le hZ.le
  have pm : ∫ x, p x ∂σ = 1 := by
    unfold p Spectral.MatchedExchange.normalized
    rw [integral_div, div_self hZ.ne']
  have hr (x : S3) : 0 ≤ rad x := by
    have h := Radial.dist_center (x : ℍ[ℝ]) c (by simp) hc
    apply mul_nonneg hκ0
    nlinarith only [h, sq_nonneg ‖(x : ℍ[ℝ]) - c‖]
  have hmean : ∫ x, rad x * p x ∂σ ≤ 2 * Radial.K := by
    unfold p Spectral.MatchedExchange.normalized
    simp_rw [← mul_div_assoc, integral_div]
    exact (div_le_iff₀ hZ).mpr (cond_mean c hc hκ)
  have hcap : MeasurableSet cap := measurableSet_le rcont.measurable measurable_const
  have hbad : (8 * Radial.K) * (∫ x in capᶜ, p x ∂σ) ≤ 2 * Radial.K := by
    calc
      _ ≤ ∫ x in capᶜ, rad x * p x ∂σ := by
        rw [← integral_const_mul]
        apply setIntegral_mono_on (hp.const_mul _).integrableOn hi.integrableOn hcap.compl
        intro x hx
        exact mul_le_mul_of_nonneg_right (le_of_not_ge (show ¬ rad x ≤ 8 * Radial.K from hx)) (p0 x)
      _ ≤ _ := (setIntegral_le_integral hi
        (Filter.Eventually.of_forall fun x => mul_nonneg (hr x) (p0 x))).trans hmean
  have hb : (∫ x in capᶜ, p x ∂σ) ≤ 1 / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h (by linarith only [hK] : 0 < 2 * Radial.K)
    nlinarith only [hh, hbad]
  have h := integral_add_compl hcap hp
  rw [pm] at h
  change 3 / 4 ≤ ∫ x in cap, p x ∂σ
  linarith only [h, hb]

/-- Two independent descendants of the same conditional staple lie in
the common thermal cap with probability at least nine sixteenths. -/
theorem staple_two_thermal_draws (c : ℍ[ℝ]) (hc : ‖c‖ = 1) {κ : ℝ} (hκ : 1 ≤ κ) :
    let cap := {x : S3 | κ * (1 - inner ℝ (x : ℍ[ℝ]) c) ≤ 8 * Radial.K}
    let p := Spectral.MatchedExchange.normalized σ (fun z : S3 => κ * inner ℝ (z : ℍ[ℝ]) c)
    (9 : ℝ) / 16 ≤ ∫ x in cap, ∫ y in cap, p x * p y ∂σ ∂σ := by
  intro cap p
  have h : 3 / 4 ≤ ∫ x in cap, p x ∂σ := staple_thermal_cap_mass c hc hκ
  simp_rw [integral_const_mul]
  rw [integral_mul_const]
  nlinarith only [h, mul_nonneg (by norm_num : 0 ≤ (3 : ℝ) / 4) (sub_nonneg.mpr h),
    sq_nonneg ((∫ x in cap, p x ∂σ) - 3 / 4)]

end

end Foundations.Substitutions.WilsonTick.Orient
