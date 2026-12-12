import Foundations.Substitutions.WilsonTick.ReturnTraceThermal
import Foundations.Substitutions.WilsonTick.FieldContinuumClassAnchors
import Foundations.Substitutions.WilsonTick.FieldContinuumContactPaths
import Foundations.Substitutions.WilsonTick.FieldContinuumStapleOverlap

/-! The native conditional Wilson law refreshes the signed plaquette
at its thermal normalization. The lower bound uses transverse
fluctuations in the actual staple frame. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Bridge Sphere Orient SU2
open Foundations.Spectral.MatchedExchange (normalized normalized_match_lower)
open scoped Quaternion

noncomputable section

private theorem radial_imaginary_moment_lower {κ : ℝ} (hκ : 1 ≤ κ) :
    Real.exp (-1)/(128*κ) ≤
      (∫ v in (0:ℝ)..2, (v*(2-v))*Radial.rad κ v) / Radial.A κ := by
  have kp : 0 < κ := zero_lt_one.trans_le hκ
  let s := 1/κ
  have sp : 0 < s := one_div_pos.mpr kp
  have s1 : s ≤ 1 := (div_le_one kp).mpr hκ
  let g := fun v => v*(2-v)*Radial.rad κ v
  have gc : Continuous g := (continuous_id.mul (continuous_const.sub continuous_id)).mul
    (Radial.rad_cont κ)
  have v0 : 0 ≤ s/4 := by positivity
  have v12 : s/4 ≤ s/2 := by linarith only [sp]
  have v2 : s/2 ≤ 2 := by linarith only [s1]
  have local_lower (v : ℝ) (hv : v ∈ Set.Icc (s/4) (s/2)) :
      (s/4)*(Real.exp (-1)*(Real.sqrt s/2)) ≤ g v := by
    have a : 0 ≤ v := v0.trans hv.1
    have b : v ≤ 1 := by linarith only [hv.2,s1]
    have hh : s/4 ≤ v*(2-v) := by
      nlinarith only [hv.1, mul_nonneg a (sub_nonneg.mpr b)]
    have he : Real.exp (-1) ≤ Real.exp (-(κ*v)) := by
      apply Real.exp_le_exp.mpr
      have t : κ*v ≤ κ*(s/2) := mul_le_mul_of_nonneg_left hv.2 kp.le
      have ed : κ*(s/2) = 1/2 := by unfold s; field_simp
      linarith only [t,ed]
    have hr : Real.sqrt s/2 ≤ Real.sqrt (v*(2-v)) := by
      have t := Real.sqrt_le_sqrt hh
      rwa [Real.sqrt_div sp.le (4:ℝ),show Real.sqrt (4:ℝ) = 2 by norm_num] at t
    exact mul_le_mul hh (mul_le_mul he hr (by positivity) (Real.exp_nonneg _))
      (by positivity) (mul_nonneg a (by linarith only [b]))
  have low := intervalIntegral.integral_mono_on v12 (intervalIntegrable_const (μ := volume))
    (gc.intervalIntegrable _ _) local_lower
  rw [intervalIntegral.integral_const,smul_eq_mul] at low
  have seg := intervalIntegral.integral_mono_interval (μ := volume) v0 v12 v2
    (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) 2))]
        with v hv
      exact mul_nonneg (mul_nonneg hv.1.le (sub_nonneg.mpr hv.2)) (Radial.rad_nonneg _ _))
    (gc.intervalIntegrable _ _)
  have root : Real.sqrt s = 1/Real.sqrt κ := by
    unfold s
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1) κ,Real.sqrt_one]
  have h := low.trans seg
  rw [root] at h
  have small : (s/2-s/4)*(s/4*(Real.exp (-1)*(1/Real.sqrt κ/2))) =
      Real.exp (-1)/(32*(κ^2*Real.sqrt κ)) := by unfold s; field_simp; ring
  rw [small] at h
  have up : Radial.A κ ≤ 4/(κ*Real.sqrt κ) := by
    refine (Radial.A_upper kp).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have rt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 4)).trans_eq (by norm_num)
    have ep : Real.exp (-(1/2:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith only [mul_le_mul rt ep (by positivity : 0 ≤ Real.exp (-(1/2:ℝ))) (by norm_num : (0:ℝ) ≤ 2)]
  apply (le_div_iff₀ (Radial.A_pos hκ)).mpr
  calc
    _ ≤ (Real.exp (-1)/(128*κ)) * (4/(κ*Real.sqrt κ)) :=
      mul_le_mul_of_nonneg_left up (by positivity)
    _ = Real.exp (-1)/(32*(κ^2*Real.sqrt κ)) := by field_simp; ring
    _ ≤ _ := h

private def centeredWeight (κ : ℝ) (y : S3) : ℝ :=
  normalized σ (fun z : S3 => κ*(z : ℍ[ℝ]).re) y

private theorem sphere_integrable {f : S3 → ℝ} (cf : Continuous f) : Integrable f σ :=
  cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem centeredScore_integral_pos (κ : ℝ) :
    0 < ∫ y : S3, Real.exp (κ*(y : ℍ[ℝ]).re) ∂σ := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (sphere_integrable (Real.continuous_exp.comp
      ((Quaternion.continuous_re.comp continuous_subtype_val).const_mul _)))).mpr
  change 0 < σ (Function.support (fun y : S3 => Real.exp (κ*(y : ℍ[ℝ]).re)))
  rw [show Function.support (fun y : S3 => Real.exp (κ*(y : ℍ[ℝ]).re)) = Set.univ from
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne']
  exact (ENNReal.toReal_pos_iff.mp σ_univ_pos).1

private theorem centeredWeight_cont (κ : ℝ) : Continuous (centeredWeight κ) :=
  (Real.continuous_exp.comp ((Quaternion.continuous_re.comp continuous_subtype_val).const_mul _)).div_const _

private theorem centeredWeight_nonneg (κ : ℝ) (y : S3) : 0 ≤ centeredWeight κ y :=
  div_nonneg (Real.exp_pos _).le (centeredScore_integral_pos κ).le

private theorem centeredWeight_dominates_thermal {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ y, Real.exp (-2) * centeredWeight (max 1 κ) y ≤ centeredWeight κ y := by
  let K := max 1 κ
  let f := fun y : S3 => K*(y : ℍ[ℝ]).re
  let g := fun y : S3 => κ*(y : ℍ[ℝ]).re
  have ne (y : S3) : |f y-g y| ≤ 1 := by
    have t : 0 ≤ K-κ := sub_nonneg.mpr (le_max_right _ _)
    have t1 : K-κ ≤ 1 := sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    have u : |(y : ℍ[ℝ]).re| ≤ 1 := by
      have h := abs_real_inner_le_norm (y : ℍ[ℝ]) (1 : ℍ[ℝ])
      simpa [Quaternion.inner_def,unit_of y] using h
    change |K * _ - κ * _| ≤ _
    rw [← sub_mul,abs_mul,abs_of_nonneg t]
    exact mul_le_one₀ t1 (abs_nonneg _) u
  intro y
  have choose : Real.exp (-2) * centeredWeight K y ≤ centeredWeight κ y := by
    change Real.exp (-2) * normalized σ f y ≤ normalized σ g y
    have fc : Continuous f := (Quaternion.continuous_re.comp continuous_subtype_val).const_mul _
    have gc : Continuous g := (Quaternion.continuous_re.comp continuous_subtype_val).const_mul _
    have h := normalized_match_lower σ f g 1
      (sphere_integrable (Real.continuous_exp.comp fc))
      (sphere_integrable (Real.continuous_exp.comp gc))
      (centeredScore_integral_pos K) (centeredScore_integral_pos κ) ne y
    simpa only [mul_one] using h.trans (min_le_right _ _)
  exact choose

private theorem centeredWeight_im_moment {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.exp (-3)/(128*max 1 κ) ≤ ∫ y : S3, ‖(y : ℍ[ℝ]).im‖^2 * centeredWeight κ y ∂σ := by
  let K := max 1 κ
  let f := fun y : S3 => K*(y : ℍ[ℝ]).re
  let g := fun y : S3 => κ*(y : ℍ[ℝ]).re
  have strong : 1 ≤ K := le_max_left _ _
  have K0 : 0 < K := zero_lt_one.trans_le strong
  have norm_eq (y : S3) : ‖(y : ℍ[ℝ]).im‖^2 = (1-(y : ℍ[ℝ]).re)*(2-(1-(y : ℍ[ℝ]).re)) := by
    have h := norm_sq_eq (y : ℍ[ℝ])
    rw [unit_of y] at h
    rw [norm_sq_eq]
    simp only [Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]
    nlinarith only [h]
  have radial : Real.exp (-1)/(128*K) ≤
      ∫ y : S3, ‖(y : ℍ[ℝ]).im‖^2 * centeredWeight K y ∂σ := by
    unfold centeredWeight normalized
    have e :
        (∫ y : S3, ‖(y : ℍ[ℝ]).im‖^2 *
          (Real.exp (K*(y : ℍ[ℝ]).re)/(∫ z : S3, Real.exp (K*(z : ℍ[ℝ]).re) ∂σ)) ∂σ) =
        (∫ y : S3, ((1-(y : ℍ[ℝ]).re)*(2-(1-(y : ℍ[ℝ]).re))) *
          Real.exp (K*(y : ℍ[ℝ]).re) ∂σ)/(∫ z : S3, Real.exp (K*(z : ℍ[ℝ]).re) ∂σ) := by
      rw [← integral_div]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change ‖(y : ℍ[ℝ]).im‖^2 * (_ / _) = _ / _
        rw [norm_eq,mul_div_assoc]
    rw [e]
    have r := cond_radial (1 : ℍ[ℝ]) (by simp) K (fun v => v*(2-v)) (by fun_prop)
    have d := cond_norm (1 : ℍ[ℝ]) (by simp) K
    simp only [Quaternion.inner_def,star_one,mul_one] at r d
    rw [r,d,mul_div_mul_left _ _ C_pos.ne',mul_div_mul_left _ _ (Real.exp_pos _).ne']
    exact radial_imaginary_moment_lower strong
  let H := fun y : S3 => (1-(y : ℍ[ℝ]).re)*(2-(1-(y : ℍ[ℝ]).re))
  have Hc : Continuous H := by
    have c : Continuous (fun y : S3 => 1-(y : ℍ[ℝ]).re) := continuous_const.sub (Quaternion.continuous_re.comp
      (continuous_subtype_val : Continuous (Subtype.val : S3 → ℍ[ℝ])))
    exact c.mul (continuous_const.sub c)
  have le : (∫ y, Real.exp (-2)*(H y*centeredWeight K y) ∂σ) ≤
      ∫ y, H y*centeredWeight κ y ∂σ :=
    integral_mono (sphere_integrable ((Hc.mul (centeredWeight_cont K)).const_mul _))
      (sphere_integrable (Hc.mul (centeredWeight_cont κ))) (fun y => by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (centeredWeight_dominates_thermal hκ y)
          (by unfold H; rw [← norm_eq]; positivity))
  rw [integral_const_mul] at le
  simp_rw [show ∀ y : S3, H y = ‖(y : ℍ[ℝ]).im‖^2 from fun y => (norm_eq y).symm] at le
  refine le_trans ?_ le
  calc
    _ = Real.exp (-2) * (Real.exp (-1)/(128*K)) := by rw [← mul_div_assoc,← Real.exp_add]; norm_num; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left radial (Real.exp_pos _).le

private theorem imNormSq (v : ℍ[ℝ]) : ‖v.im‖^2 = ‖v‖^2 - v.re^2 := by
  rw [norm_sq_eq, norm_sq_eq v]
  simp only [Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]
  ring

private theorem re_mul_rotate (a b : ℍ[ℝ]) : (a*b).re = (b*a).re := by
  simp [Quaternion.re_mul]
  ring

private theorem transverse_transport_sq (c W z : ℍ[ℝ]) (hc : ‖c‖ = 1) (hW : ‖W‖ = 1) :
    (c*W).re^2 * ‖z.im‖^2 ≤ ‖(c*z.im*W).im‖^2 := by
  let A := W*c
  let v := z.im
  have re : (c*v*W).re = -(inner ℝ A.im v) := by
    rw [re_mul_rotate (c*v) W,← mul_assoc,Quaternion.inner_def]
    have vstar : star v = -v := Quaternion.star_eq_neg.mpr rfl
    rw [vstar,mul_neg,Quaternion.re_neg,neg_neg]
    simp only [Quaternion.re_mul,Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,
      Quaternion.imK_im,show v.re = 0 from rfl]
    unfold A
    ring
  have sq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm A.im v) 2
  rw [sq_abs,mul_pow,imNormSq,show ‖A‖ = 1 by unfold A; rw [norm_mul,hW,hc,mul_one]] at sq
  have hn : ‖c*v*W‖^2 = ‖v‖^2 := by rw [norm_mul,norm_mul,hc,hW,mul_one,one_mul]
  change (c*W).re^2 * ‖v‖^2 ≤ ‖(c*v*W).im‖^2
  rw [imNormSq (c*v*W),hn,re]
  have are : A.re = (c*W).re := re_mul_rotate W c
  rw [are] at sq
  change (c*W).re^2 * ‖v‖^2 ≤ _
  nlinarith only [sq]

private def starIso : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' := fun r x => by simp
  norm_map' := norm_star

private theorem sphere_integral_isometry (A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) {f : S3 → ℝ}
    (cf : Continuous f) :
    (∫ y, f (onSphere A y) ∂σ) = ∫ y, f y ∂σ := by
  have h := sphere_isometry A
  calc
    _ = ∫ y, f y ∂σ.map (onSphere A) :=
      (integral_map_of_stronglyMeasurable h.measurable cf.stronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

/-- The conditional law pays transverse curvature fluctuations against
every fixed prediction. Only the exactly computable centre projection
enters the lower bound. -/
theorem centered_signed_plaquette_variance {κ : ℝ} (hκ : 0 ≤ κ)
    (c W : ℍ[ℝ]) (hc : ‖c‖ = 1) (hW : ‖W‖ = 1) (r : ℝ) (m : ℍ[ℝ]) :
    ((c*W).re^2 * r^2) * (Real.exp (-3)/(128*max 1 κ)) ≤
      ∫ y : S3, ‖r • (c*(y : ℍ[ℝ])*W).im-m‖^2 * centeredWeight κ y ∂σ := by
  let a := fun y : S3 => ‖r • (c*(y : ℍ[ℝ])*W).im-m‖^2 * centeredWeight κ y
  let b := fun y : S3 => ‖r • ((c*(y : ℍ[ℝ]).im)*W).im‖^2 * centeredWeight κ y
  let c₀ : ℝ := (c*W).re^2 * r^2
  have ac : Continuous a :=
    (((Quaternion.continuous_im.comp ((continuous_subtype_val.const_mul c).mul_const W)).const_smul r
      |>.sub continuous_const).norm.pow 2).mul (centeredWeight_cont κ)
  have bc : Continuous b := by
    have h : Continuous (fun y : S3 => r • (c*(y : ℍ[ℝ]).im*W).im) :=
      (Quaternion.continuous_im.comp
        (((Quaternion.continuous_im.comp continuous_subtype_val).const_mul c).mul_const W)).const_smul r
    exact (h.norm.pow 2).mul (centeredWeight_cont κ)
  have half (y : S3) : 2*b y ≤ a y + a (onSphere starIso y) := by
    let v := r • ((c*(y : ℍ[ℝ]).im)*W).im
    let z := r • ((y : ℍ[ℝ]).re • (c*W)).im - m
    let w := centeredWeight κ y
    have wref : centeredWeight κ (onSphere starIso y) = w := by
      have re : ((onSphere starIso y : S3) : ℍ[ℝ]).re = (y : ℍ[ℝ]).re := Quaternion.re_star _
      let Z := ∫ v : S3, Real.exp (κ*(v : ℍ[ℝ]).re) ∂σ
      change Real.exp (κ*((onSphere starIso y : S3) : ℍ[ℝ]).re)/Z =
        Real.exp (κ*(y : ℍ[ℝ]).re)/Z
      rw [re]
    have re_split : (c*(y : ℍ[ℝ])*W).im =
        ((y : ℍ[ℝ]).re • (c*W)).im + (c*(y : ℍ[ℝ]).im*W).im := by
      conv_lhs =>
        rw [show (y : ℍ[ℝ]) = (y : ℍ[ℝ]).re • (1 : ℍ[ℝ]) + (y : ℍ[ℝ]).im from by
          ext <;> simp [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul]]
      simp only [mul_add,add_mul,Quaternion.im_add,mul_smul_comm,mul_one,smul_mul_assoc]
    have ref_split : (c*star (y : ℍ[ℝ])*W).im =
        ((y : ℍ[ℝ]).re • (c*W)).im - (c*(y : ℍ[ℝ]).im*W).im := by
      rw [show star (y : ℍ[ℝ]) = (y : ℍ[ℝ]).re • (1 : ℍ[ℝ]) - (y : ℍ[ℝ]).im from by
        ext <;> simp [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul]]
      simp only [mul_sub,sub_mul,Quaternion.im_sub,mul_smul_comm,mul_one,smul_mul_assoc]
    have ay : a y = ‖z+v‖^2*w := by
      unfold a
      rw [re_split,smul_add]
      have e : r • ((y : ℍ[ℝ]).re • (c*W)).im+v-m = z+v := by unfold z; abel
      change ‖r • ((y : ℍ[ℝ]).re • (c*W)).im+v-m‖^2*w = _
      rw [e]
    have ar : a (onSphere starIso y) = ‖z-v‖^2*w := by
      unfold a
      rw [wref]
      change ‖r • (c*star (y : ℍ[ℝ])*W).im-m‖^2*w = _
      rw [ref_split,smul_sub]
      have e : r • ((y : ℍ[ℝ]).re • (c*W)).im-v-m = z-v := by unfold z; abel
      change ‖r • ((y : ℍ[ℝ]).re • (c*W)).im-v-m‖^2*w = _
      rw [e]
    rw [ay,ar,← add_mul,parallelogram_law_with_norm ℝ]
    change 2*(‖v‖^2*w) ≤ (2*(‖z‖^2+‖v‖^2))*w
    nlinarith only [mul_nonneg (sq_nonneg ‖z‖) (centeredWeight_nonneg κ y)]
  have refC : Continuous (onSphere starIso) :=
    (starIso.continuous.comp continuous_subtype_val).subtype_mk _
  have two := integral_mono (sphere_integrable (bc.const_mul 2))
    (sphere_integrable (ac.add (ac.comp refC))) half
  have reflected : (∫ y, a (onSphere starIso y) ∂σ) = ∫ y, a y ∂σ :=
    sphere_integral_isometry starIso ac
  change (∫ y, 2*b y ∂σ) ≤ ∫ y, a y + a (onSphere starIso y) ∂σ at two
  rw [integral_const_mul, integral_add (f := a) (g := fun y => a (onSphere starIso y))
    (sphere_integrable ac) (sphere_integrable (ac.comp refC)),reflected] at two
  have moment := centeredWeight_im_moment hκ
  have obs (y : S3) : c₀*(‖(y : ℍ[ℝ]).im‖^2 * centeredWeight κ y) ≤ b y := by
    unfold c₀ b
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (centeredWeight_nonneg κ y)
    have hh := mul_le_mul_of_nonneg_left (transverse_transport_sq c W y hc hW) (sq_nonneg r)
    linarith only [hh]
  have hC : Continuous (fun y : S3 => c₀*(‖(y : ℍ[ℝ]).im‖^2 * centeredWeight κ y)) :=
    (((Quaternion.continuous_im.comp continuous_subtype_val).norm.pow 2).mul (centeredWeight_cont κ)).const_mul _
  have lb := integral_mono (sphere_integrable hC) (sphere_integrable bc) obs
  rw [integral_const_mul] at lb
  exact (mul_le_mul_of_nonneg_left moment (by positivity)).trans
    (lb.trans (by linarith only [two]))


private theorem sphere_left_center (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (y : S3) :
    inner ℝ (c*(y : ℍ[ℝ])) c = (y : ℍ[ℝ]).re := by
  rw [Quaternion.inner_def,re_mul_rotate (c*(y : ℍ[ℝ])) (star c),← mul_assoc,
    star_mul_unit hc,one_mul]

/-- The vector lower bound in the original conditional sphere
coordinates. The mean, or any other exterior prediction, may appear
as the deterministic centre of the loss. -/
theorem signed_plaquette_variance_in_staple_frame {κ : ℝ} (hκ : 0 ≤ κ)
    (c W : ℍ[ℝ]) (hc : ‖c‖ = 1) (hW : ‖W‖ = 1) (r : ℝ) (m : ℍ[ℝ]) :
    ((c*W).re^2 * r^2) * (Real.exp (-3)/(128*max 1 κ)) ≤
      ∫ x : S3, ‖r • ((x : ℍ[ℝ])*W).im-m‖^2 *
        normalized σ (fun y : S3 => κ*inner ℝ (y : ℍ[ℝ]) c) x ∂σ := by
  let A := mulLeftIso c hc
  let C := fun y : S3 => κ*inner ℝ (y : ℍ[ℝ]) c
  have ce (y : S3) : C (onSphere A y) = κ*(y : ℍ[ℝ]).re := by
    change κ * inner ℝ (c*(y : ℍ[ℝ])) c = _
    rw [sphere_left_center c hc y]
  have cc : Continuous C := (continuous_subtype_val.inner continuous_const).const_mul _
  have hZ : (∫ y : S3, Real.exp (C y) ∂σ) =
      ∫ y : S3, Real.exp (κ*(y : ℍ[ℝ]).re) ∂σ := by
    calc
      _ = ∫ y, Real.exp (C (onSphere A y)) ∂σ :=
        (sphere_integral_isometry A (Real.continuous_exp.comp cc)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
        change Real.exp (C (onSphere A y)) = Real.exp (κ*(y : ℍ[ℝ]).re)
        rw [ce])
  let f := fun x : S3 => ‖r • ((x : ℍ[ℝ])*W).im-m‖^2 * normalized σ C x
  have nc : Continuous (normalized σ C) := (Real.continuous_exp.comp cc).div_const _
  have fc : Continuous f :=
    ((((Quaternion.continuous_im.comp (continuous_subtype_val.mul_const W)).const_smul r).sub
      continuous_const).norm.pow 2).mul nc
  change _ ≤ ∫ x, f x ∂σ
  rw [← sphere_integral_isometry A fc]
  have eq (y : S3) : f (onSphere A y) = ‖r • (c*(y : ℍ[ℝ])*W).im-m‖^2 * centeredWeight κ y := by
    unfold f centeredWeight normalized
    rw [ce,hZ]
    rfl
  simp_rw [eq]
  exact centered_signed_plaquette_variance hκ c W hc hW r m

variable {a : Axis} {n : Side}

/-- At a real Wilson bridge cut, editing one of the three-dimensional
links refreshes the signed plaquette at scale `√β`. This lower bound
uses the native marginal and is independent of the period. -/
theorem wilson_bridge_scaled_plaquette_cut_loss (hn : 2 ≤ n.val)
    (F : Circle SUtwo a n) (t : Per n) {β : ℝ} (hβ : 1 ≤ β)
    (cls : Flat a × (Flat a → Fin 3)) (e : Tile a n) (he : bridgeCellClass e = cls)
    (p : Face (Per n)) (m : ℍ[ℝ]) :
    let U := chain a F
    let l : Edge (Site n) := (plane a (t+1) e.1,e.2.val)
    let W := squat U p (pos l p)
    let c := (cS3 l U : ℍ[ℝ])
    let s := endSignal (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2
    let law := bridgeClassCoordinateLaw β s cls (F (t+1)).1 e
    (Real.exp (-3)/768)*(c*W).re^2 ≤
      ∫ u, ‖Real.sqrt β • ((lift u : ℍ[ℝ])*W).im-m‖^2 ∂law := by
  intro U l W c s law
  let κ := β*‖sq U l‖
  let ρ := bridgeClassLinkDensity β s cls (F (t+1)).1 e
  let H := (σ Set.univ).toReal
  let g := fun x : S3 => κ * inner ℝ (x : ℍ[ℝ]) c
  let q := fun u : SUtwo.El => ‖Real.sqrt β • ((lift u : ℍ[ℝ])*W).im-m‖^2
  have b0 : 0 < β := zero_lt_one.trans_le hβ
  have r (v : S3) : ρ (Φ v) = H * normalized σ g v := by
    have heq : frontierScore β U l = g := funext (frontier_score_center β U l)
    have h := bridge_class_link_sphere hn F t β cls e he v
    change ρ (Φ v) = H * normalized σ (frontierScore β U l) v at h
    rwa [heq] at h
  have pc : Continuous ρ := by
    have eq : ρ = fun u => middleCellLaw β s {e} (F (t+1)).1 (Function.update (F (t+1)).1 e u) := by
      funext u
      simp [ρ,bridgeClassLinkDensity,he]
    rw [eq]
    exact (middle_cell_law_continuous β s {e} (F (t+1)).1).comp
      (continuous_const.update e continuous_id)
  have pn (u : SUtwo.El) : 0 ≤ ρ u := by
    simpa [ρ,bridgeClassLinkDensity,he] using middle_cell_law_nonneg β s {e}
      (F (t+1)).1 (Function.update (F (t+1)).1 e u)
  have transport : (∫ u, q u ∂law) =
      ∫ v : S3, ‖Real.sqrt β • ((v : ℍ[ℝ])*W).im-m‖^2 * normalized σ g v ∂σ := by
    change (∫ u, q u ∂SUtwo.probHaar.withDensity (fun u => ENNReal.ofReal (ρ u))) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      pc.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (pn _),smul_eq_mul]
    rw [haar_integral]
    have e' (v : S3) : ρ (Φ v) * q (Φ v) =
        H * (‖Real.sqrt β • ((v : ℍ[ℝ])*W).im-m‖^2 * normalized σ g v) := by
      rw [r]
      unfold q
      rw [lift_Φ]
      ring
    simp_rw [e',integral_const_mul]
    change H⁻¹ * _ = _
    rw [← mul_assoc,inv_mul_cancel₀ σ_univ_pos.ne',one_mul]
  change _ ≤ ∫ u, q u ∂law
  rw [transport]
  have κ0 : 0 ≤ κ := mul_nonneg b0.le (norm_nonneg _)
  have core := signed_plaquette_variance_in_staple_frame κ0 c W (unit_of (cS3 l U))
    (squat_norm U p _) (Real.sqrt β) m
  rw [Real.sq_sqrt b0.le] at core
  have scale : max 1 κ ≤ 6*β := by
    apply max_le
    · linarith only [hβ]
    · unfold κ
      have e := sq_norm_le U l
      have k : ((through l).card : ℝ) ≤ 6 := by exact_mod_cast wilson_through_card_six l
      nlinarith only [mul_le_mul_of_nonneg_left (e.trans k) b0.le]
  have h : Real.exp (-3)/768 ≤ β*(Real.exp (-3)/(128*max 1 κ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have e := mul_le_mul_of_nonneg_left scale (Real.exp_pos (-3)).le
    linarith only [e]
  calc
    _ = (c*W).re^2 * (Real.exp (-3)/768) := mul_comm _ _
    _ ≤ (c*W).re^2 * (β*(Real.exp (-3)/(128*max 1 κ))) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg (c*W).re)
    _ = (c*W).re^2*β*(Real.exp (-3)/(128*max 1 κ)) := by ring
    _ ≤ _ := core

set_option maxHeartbeats 1000000 in
/-- The true staple barycentre has a strictly smaller norm than a
Wilson link. Its transverse variance pays the contraction at order
one over the staple strength, including weak and zero staples. -/
theorem wilson_staple_barycentre_norm_le (s : ℍ[ℝ]) :
    let p := normalized σ (fun z : S3 => inner ℝ (z : ℍ[ℝ]) s)
    ‖∫ z : S3,p z • (z : ℍ[ℝ]) ∂σ‖ ≤
      1-Real.exp (-3)/(256*max 1 ‖s‖) := by
  intro p
  let κ := ‖s‖
  obtain ⟨c,hc,score⟩ : ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ κ • c = s := by
    by_cases h : s = 0
    · exact ⟨1,norm_one,by simp [κ,h]⟩
    · have h0 : κ ≠ 0 := norm_ne_zero_iff.mpr h
      refine ⟨κ⁻¹ • s,?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg s)),inv_mul_cancel₀ h0]
      · rw [smul_smul,mul_inv_cancel₀ h0,one_smul]
  let F (z : S3) := p z • (z : ℍ[ℝ])
  let u := ∫ z,F z ∂σ
  let δ := Real.exp (-3)/(128*max 1 κ)
  have expo : Continuous (fun z : S3 => Real.exp (inner ℝ (z : ℍ[ℝ]) s)) :=
    Real.continuous_exp.comp (continuous_subtype_val.inner continuous_const)
  have normalizer : 0 < ∫ z : S3,Real.exp (inner ℝ (z : ℍ[ℝ]) s) ∂σ := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (sphere_integrable expo)).mpr
    rw [show Function.support (fun z : S3 => Real.exp (inner ℝ (z : ℍ[ℝ]) s)) = Set.univ from
      Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne')]
    exact (ENNReal.toReal_pos_iff.mp σ_univ_pos).1
  have pc : Continuous p := expo.div_const _
  have p0 (z : S3) : 0 ≤ p z := div_nonneg (Real.exp_nonneg _) normalizer.le
  have one : ∫ z,p z ∂σ = 1 := by unfold p normalized; rw [integral_div,div_self normalizer.ne']
  have fi : Integrable F σ := (pc.smul continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have cross : (∫ z : S3,p z * inner ℝ (z : ℍ[ℝ]) u ∂σ) = ‖u‖^2 := by
    have h := integral_inner (𝕜 := ℝ) fi u
    change (∫ z,inner ℝ u (p z • (z : ℍ[ℝ])) ∂σ) = inner ℝ u u at h
    simp_rw [real_inner_smul_right,real_inner_comm _ u] at h
    simpa only [real_inner_self_eq_norm_sq] using h
  have variance : (∫ z : S3,‖(z : ℍ[ℝ])-u‖^2*p z ∂σ) = 1-‖u‖^2 := by
    have eq (z : S3) : ‖(z : ℍ[ℝ])-u‖^2*p z =
        (p z-2*(p z*inner ℝ (z : ℍ[ℝ]) u))+‖u‖^2*p z := by
      rw [norm_sub_sq_real,unit_of z]
      ring
    simp_rw [eq]
    have ci : Integrable (fun z : S3 => p z*inner ℝ (z : ℍ[ℝ]) u) σ :=
      sphere_integrable (pc.mul (continuous_subtype_val.inner continuous_const))
    rw [integral_add (f := fun z => p z-2*(p z*inner ℝ (z : ℍ[ℝ]) u))
        ((sphere_integrable pc).sub (ci.const_mul 2)) ((sphere_integrable pc).const_mul _),
      integral_sub (f := p) (g := fun z => 2*(p z*inner ℝ (z : ℍ[ℝ]) u))
        (sphere_integrable pc) (ci.const_mul 2), integral_const_mul,integral_const_mul,cross,one]
    ring
  have lower := signed_plaquette_variance_in_staple_frame (norm_nonneg s) c (star c) hc
    (by rw [norm_star,hc]) 1 (u*star c).im
  have wunit : c*star c = 1 := mul_star_unit hc
  simp only [wunit,Quaternion.re_one,one_pow,mul_one,one_mul,one_smul] at lower
  have scoreEq (z : S3) : κ * inner ℝ (z : ℍ[ℝ]) c = inner ℝ (z : ℍ[ℝ]) s := by
    rw [← score,real_inner_smul_right]
  rw [show (fun z : S3 => κ*inner ℝ (z : ℍ[ℝ]) c) = (fun z : S3 => inner ℝ (z : ℍ[ℝ]) s) from
    funext scoreEq] at lower
  have point (z : S3) : ‖((z : ℍ[ℝ])*star c).im-(u*star c).im‖^2*p z ≤
      ‖(z : ℍ[ℝ])-u‖^2*p z := by
    have eq : ((z : ℍ[ℝ])*star c).im-(u*star c).im = (((z : ℍ[ℝ])-u)*star c).im := by
      rw [sub_mul,Quaternion.im_sub]
    rw [eq,imNormSq,norm_mul,norm_star,hc,mul_one]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (p0 z)
  have lc : Continuous (fun z : S3 => ‖((z : ℍ[ℝ])*star c).im-(u*star c).im‖^2*p z) :=
    ((((Quaternion.continuous_im.comp (continuous_subtype_val.mul_const (star c))).sub continuous_const).norm).pow 2).mul pc
  have rc : Continuous (fun z : S3 => ‖(z : ℍ[ℝ])-u‖^2*p z) :=
    ((continuous_subtype_val.sub continuous_const).norm.pow 2).mul pc
  have bound := lower.trans (integral_mono (sphere_integrable lc) (sphere_integrable rc) point)
  rw [variance] at bound
  change ‖u‖ ≤ 1-Real.exp (-3)/(256*max 1 κ)
  change δ ≤ 1-‖u‖^2 at bound
  rw [show Real.exp (-3)/(256*max 1 κ) = δ/2 by dsimp [δ]; ring]
  nlinarith only [bound,sq_nonneg (1-‖u‖)]

/-- The actual native conditional law contracts every linear read
of a whole ordered return at a pivot that it visits once. The
contraction is uniform in the exterior, path length and period. -/
theorem wilson_ordered_return_pivot_conditional_contraction {N : ℕ} (hn : 3 ≤ n.val)
    {β : ℝ} (hβ : 1 ≤ β) (p : Leaf SUtwo a n) (q : Fin N → Leaf SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (inside : j.val+1 < n.val) (e : Tile a n)
    (r : OrderedReturnOccurrence n)
    (pivot : r.pivot = (plane a ((j.val+1:ℕ):Per n) e.1,e.2.val)) (positive : r.step.neg = false)
    (lead_free : r.pivot ∉ returnReadLinks r.base r.lead)
    (trail_free : r.pivot ∉ returnReadLinks (stop r.base r.lead+r.step.vec) r.trail)
    (v : ℍ[ℝ]) :
    let g (x : SUtwo.El) := inner ℝ v (lift x : ℍ[ℝ])
    let Q (u : SUtwo.El) := Function.update q j (Function.update (q j) e u)
    let D (u : SUtwo.El) := wilsonHistoryDensity (temporalRow β) p (Q u)
    |(∫ u,g (travel (stationaryHistoryTorusField p (Q u)) r.base r.word)*D u ∂SUtwo.probHaar)/
      (∫ u,D u ∂SUtwo.probHaar)| ≤ (1-Real.exp (-3)/(1536*β))*‖v‖ := by
  intro g Q D
  let U := stationaryHistoryTorusField p q
  let A := r.before U
  let B := (r.after U)⁻¹
  let X := Fin.cons (α := fun _ => Leaf SUtwo a n) p q j.castSucc
  let Z := q (nextHistoryRow j room)
  let W := wilsonMiddleWindow X (q j) Z
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let s := middleLinkTransportedStaple β W l A B
  let w := normalized σ (fun z : S3 => inner ℝ (z : ℍ[ℝ]) s)
  let m := ∫ z : S3,w z • (z : ℍ[ℝ]) ∂σ
  have read := wilson_stationary_return_pivot_conditional (β := β) p q j inside e r pivot positive
    lead_free trail_free g
  change _ = ∫ z,g z*middleLinkFrameDensity β p q j e A B z ∂SUtwo.probHaar at read
  rw [read,haar_integral]
  let mass := (σ Set.univ).toReal
  have term (z : S3) : g (Φ z)*middleLinkFrameDensity β p q j e A B (Φ z) =
      mass*(inner ℝ v (w z • (z : ℍ[ℝ]))) := by
    rw [wilson_middle_link_frame_density_eq hn (zero_le_one.trans hβ) p q j room e A B z]
    change inner ℝ v (lift (Φ z) : ℍ[ℝ])*(mass*w z) = _
    rw [lift_Φ,real_inner_smul_right]
    ring
  simp_rw [term,integral_const_mul]
  have wi : Integrable (fun z : S3 => w z • (z : ℍ[ℝ])) σ := by
    have wc : Continuous w := (Real.continuous_exp.comp (continuous_subtype_val.inner continuous_const)).div_const _
    exact (wc.smul continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change |mass⁻¹*(mass*∫ z : S3,inner ℝ v (w z • (z : ℍ[ℝ])) ∂σ)| ≤ _
  rw [← mul_assoc,inv_mul_cancel₀ σ_univ_pos.ne',one_mul,integral_inner wi]
  have scale : max 1 ‖s‖ ≤ 6*β := by
    apply max_le
    · linarith only [hβ]
    · have n₀ : 0 ≤ β := zero_le_one.trans hβ
      have staple := (sq_norm_le W l).trans (show ((Orient.through l).card:ℝ) ≤ 6 by
        exact_mod_cast Orient.wilson_through_card_six l)
      unfold s middleLinkTransportedStaple
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg n₀,norm_mul,norm_mul,norm_star,norm_star,
        lift_norm,lift_norm,one_mul,mul_one]
      simpa only [mul_comm β 6] using mul_le_mul_of_nonneg_left staple n₀
  have decay : ‖m‖ ≤ 1-Real.exp (-3)/(1536*β) := by
    have raw := wilson_staple_barycentre_norm_le s
    change ‖m‖ ≤ 1-Real.exp (-3)/(256*max 1 ‖s‖) at raw
    refine raw.trans (sub_le_sub_left ?_ 1)
    exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
      (show 256*max 1 ‖s‖ ≤ 1536*β by linarith only [scale]))
  exact (abs_real_inner_le_norm v m).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right decay (norm_nonneg _))

/-- Replace one recorded coordinate at each selected time. Row
coordinates and their chronological positions are retained. -/
noncomputable def scheduledHistoryUpdate {Y V : Type*} {M N : ℕ}
    (q : Fin N → Y) (date : Fin M → Fin N) (edit : Fin M → Y → V → Y)
    (u : Fin M → V) (i : Fin N) : Y := by
  classical
  exact if h : ∃ k, date k = i then edit h.choose (q i) (u h.choose) else q i

set_option maxHeartbeats 1000000 in
/-- Interior pivots separated by a full tick have an exact product
likelihood on the original open history. Each altered Wilson row
is assigned to its unique pivot, including both of its neighbours. -/
theorem scheduled_history_relative_density {Y V : Type*} {M N : ℕ}
    (K : Y → Y → ℝ) (K0 : ∀ x y, 0 < K x y) (p : Y) (q : Fin N → Y)
    (date : Fin M → Fin N) (edit : Fin M → Y → V → Y) (u : Fin M → V)
    (spaced : ∀ k l, k ≠ l → (date k).val+1 < (date l).val ∨ (date l).val+1 < (date k).val) :
    let d := wilsonHistoryDensity K p
    let Q := scheduledHistoryUpdate q date edit u
    let single (k : Fin M) := Function.update q (date k) (edit k (q (date k)) (u k))
    d Q / d q = ∏ k, d (single k) / d q := by
  classical
  intro d Q single
  let edge (b : Fin N → Y) (i : Fin N) :=
    K (Fin.cons (α := fun _ => Y) p b i.castSucc) (b i)
  let charge (i : Fin N) (k : Fin M) := i = date k ∨ i.val = (date k).val+1
  let ratio (i : Fin N) (k : Fin M) := edge (single k) i / edge q i
  have injective : Function.Injective date := by
    intro j k eq
    by_contra ne
    rcases spaced j k ne with h|h <;> rw [eq] at h <;> omega
  have dates (i : Fin N) (k : Fin M) (atDate : date k = i) :
      Q i = edit k (q i) (u k) := by
    change scheduledHistoryUpdate q date edit u i = _
    unfold scheduledHistoryUpdate
    rw [dif_pos (show ∃ l, date l = i from ⟨k,atDate⟩)]
    have e : (Exists.choose (show ∃ l, date l = i from ⟨k,atDate⟩)) = k :=
      injective ((Exists.choose_spec (show ∃ l, date l = i from ⟨k,atDate⟩)).trans atDate.symm)
    rw [e]
  have unchanged (i : Fin N) (off : ∀ k, date k ≠ i) : Q i = q i := by
    unfold Q scheduledHistoryUpdate
    exact dif_neg (not_exists.mpr off)
  have singleAt (k : Fin M) : Q (date k) = single k (date k) := by
    rw [dates _ k rfl]
    simp only [single,Function.update_self]
  have source (b b' : Fin N → Y) (i : Fin N)
      (same : ∀ t : Fin N, t.val+1 = i.val → b t = b' t) :
      Fin.cons (α := fun _ => Y) p b i.castSucc = Fin.cons (α := fun _ => Y) p b' i.castSucc := by
    by_cases h : i.val = 0
    · have iz : i.castSucc = 0 := Fin.ext h
      rw [iz,Fin.cons_zero,Fin.cons_zero]
    · let t : Fin N := ⟨i.val-1,by have := i.isLt; omega⟩
      have ht : t.val+1 = i.val := by dsimp [t]; omega
      rw [show i.castSucc = t.succ from Fin.ext ht.symm,Fin.cons_succ,Fin.cons_succ,same t ht]
  have agree (b b' : Fin N → Y) (i : Fin N)
      (last : b i = b' i) (before : ∀ t : Fin N, t.val+1 = i.val → b t = b' t) :
      edge b i = edge b' i := by unfold edge; rw [last,source b b' i before]
  have sameOne (i : Fin N) (k : Fin M) (pay : charge i k) : edge Q i = edge (single k) i := by
    have only (l : Fin M) (on : charge i l) : k = l := by
      by_contra ne
      have h := spaced k l ne
      have a : i.val = (date k).val ∨ i.val = (date k).val+1 := pay.elim (fun e => Or.inl (congrArg Fin.val e)) Or.inr
      have b : i.val = (date l).val ∨ i.val = (date l).val+1 := on.elim (fun e => Or.inl (congrArg Fin.val e)) Or.inr
      omega
    have same (t : Fin N) (touch : t = i ∨ t.val+1 = i.val) : Q t = single k t := by
      by_cases on : t = date k
      · rw [on]
        exact singleAt k
      · have off (l : Fin M) : date l ≠ t := by
          intro e
          have hit : charge i l := touch.elim (fun h => Or.inl (h.symm.trans e.symm))
            (fun h => Or.inr (by rw [e,h]))
          exact on (e.symm.trans (congrArg date (only l hit)).symm)
        rw [unchanged t off]
        simp only [single,Function.update_of_ne on]
    exact agree Q (single k) i (same i (Or.inl rfl)) (fun t h => same t (Or.inr h))
  have oneInactive (i : Fin N) (k : Fin M) (off : ¬ charge i k) : ratio i k = 1 := by
    have hit : i ≠ date k := fun e => off (Or.inl e)
    have prev (t : Fin N) (h : t.val+1 = i.val) : t ≠ date k := fun e =>
      off (Or.inr (h.symm.trans (congrArg (fun x : Fin N => x.val+1) e)))
    unfold ratio
    rw [agree (single k) q i (Function.update_of_ne hit _ _) (fun t h => Function.update_of_ne (prev t h) _ _)]
    exact div_self (K0 _ _).ne'
  have row (i : Fin N) : edge Q i / edge q i = ∏ k,ratio i k := by
    by_cases found : ∃ k, charge i k
    · obtain ⟨k,ok⟩ := found
      have other (l : Fin M) (ne : l ≠ k) : ¬ charge i l := by
        intro hit
        have a : i.val = (date l).val ∨ i.val = (date l).val+1 := hit.elim (fun e => Or.inl (congrArg Fin.val e)) Or.inr
        have b : i.val = (date k).val ∨ i.val = (date k).val+1 := ok.elim (fun e => Or.inl (congrArg Fin.val e)) Or.inr
        have h := spaced l k ne
        omega
      rw [sameOne i k ok,Finset.prod_eq_single k (fun l _ ne => oneInactive i l (other l ne))
        (fun h => (h (Finset.mem_univ _)).elim)]
    · have fixed (t : Fin N) (h : t = i ∨ t.val+1 = i.val) : Q t = q t := by
        apply unchanged
        intro l eq
        exact found ⟨l,h.elim (fun e => Or.inl (e.symm.trans eq.symm))
          (fun e => Or.inr (by rw [eq,e]))⟩
      rw [agree Q q i (fixed i (Or.inl rfl)) (fun t e => fixed t (Or.inr e)),div_self (K0 _ _).ne']
      exact (Finset.prod_eq_one (fun k _ => oneInactive i k (fun h => found ⟨k,h⟩))).symm
  have product (b : Fin N → Y) : d b = ∏ i,edge b i := rfl
  simp_rw [product,← Finset.prod_div_distrib]
  change (∏ i : Fin N,edge Q i / edge q i) = ∏ k : Fin M, ∏ i : Fin N,ratio i k
  simp_rw [row]
  exact Finset.prod_comm

end
end Foundations.Substitutions.WilsonTick
