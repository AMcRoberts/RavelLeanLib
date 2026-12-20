import Foundations.Substitutions.WilsonTick.RavelPeakAlternatives

/-! # Moment constraints at an attained ultraviolet maximum -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Set Topology
noncomputable section

structure TraceTouch (ρ : Measure ℝ) : Prop where
  supported : ρ (Iio 0) = 0
  cut : HasEnergyCutoffs ρ
  contact : energyRead ρ 1 = 1
  cap : ∀ t : ℝ, 0 < t → t^8 * energyRead ρ t ≤ 1

namespace TraceTouch
variable {ρ : Measure ℝ} (h : TraceTouch ρ)
include h

theorem ae_positive : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
  apply ae_iff.mpr
  rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
  exact h.supported

theorem unit_mass : (∫ E, Real.exp (-E) ∂ρ) = 1 := by
  simpa [energyRead] using h.contact

theorem integrable_one : Integrable (fun E => Real.exp (-E)) ρ := by
  simpa using energyRead_integrable h.cut zero_lt_one

theorem moment_one_integrable : Integrable (fun E => E * Real.exp (-E)) ρ := by
  apply ((energyRead_integrable h.cut (by norm_num : (0:ℝ)<1/2)).const_mul 2).mono'
    (by fun_prop : Continuous (fun E : ℝ => E * Real.exp (-E))).aestronglyMeasurable
  filter_upwards [h.ae_positive] with E he
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ E * Real.exp (-E))]
  have b := (Real.mul_exp_neg_le_exp_neg_one (E/2)).trans (Real.exp_le_one_iff.mpr (by norm_num))
  change E * Real.exp (-E) ≤ 2 * Real.exp (-(1/2)*E)
  rw [show -E = -(E/2) + -(1/2)*E by ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem tangent_line (t : ℝ) (ht : 0 < t) :
    1 + (1-t)*(∫ E, E * Real.exp (-E) ∂ρ) ≤ energyRead ρ t := by
  have a := h.integrable_one
  have b := h.moment_one_integrable.const_mul (1-t)
  have step (E : ℝ) : Real.exp (-E) + (1-t)*(E*Real.exp (-E)) ≤ Real.exp (-t*E) := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((1-t)*E)) (Real.exp_pos (-E)).le
    rw [← Real.exp_add,show (1-t)*E + -E = -t*E by ring] at e
    linarith
  have e := integral_mono (a.add b) (energyRead_integrable h.cut ht) step
  simp only [Pi.add_apply] at e
  rw [integral_add a b,h.unit_mass,integral_const_mul] at e
  exact e

theorem mean_eight : (∫ E, E * Real.exp (-E) ∂ρ) = 8 := by
  let m := ∫ E, E * Real.exp (-E) ∂ρ
  let f (t : ℝ) := t^8 * (1 + (1-t)*m)
  have peak : IsLocalMax f 1 := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht
    have b := (mul_le_mul_of_nonneg_left (h.tangent_line t ht) (pow_nonneg ht.le 8)).trans (h.cap t ht)
    change f t ≤ f 1
    rw [show f 1 = 1 by simp [f]]
    exact b
  have diff : HasDerivAt f (8-m) 1 := by
    have a := hasDerivAt_id' (1:ℝ)
    convert (a.pow 8).mul (((a.const_sub 1).mul_const m).const_add 1) using 1
    <;> norm_num [f]
    all_goals try rfl
  exact (sub_eq_zero.mp (peak.hasDerivAt_eq_zero diff)).symm

omit h in
private theorem exp_pair {x : ℝ} (hx : 0 ≤ x) :
    2 + x^2 ≤ Real.exp x + Real.exp (-x) := by
  have b := pow_le_pow_left₀ (div_nonneg hx (by norm_num : (0:ℝ) ≤ 2)) (Real.self_le_sinh_iff.mpr (by positivity)) 2
  rw [Real.sinh_eq] at b
  have a : Real.exp (x/2)^2 = Real.exp x := by rw [sq,← Real.exp_add]; congr 1; ring
  have c : Real.exp (-(x/2))^2 = Real.exp (-x) := by rw [sq,← Real.exp_add]; congr 1; ring
  have d : Real.exp (x/2)*Real.exp (-(x/2)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith

omit h in
theorem quadratic_domination {s E : ℝ} (hs : 0 ≤ s) (he : 0 ≤ E) :
    2 * Real.exp (-E) + s^2 * (E^2 * Real.exp (-E)) ≤
      Real.exp (-(1-s)*E) + Real.exp (-(1+s)*E) := by
  have a := mul_le_mul_of_nonneg_right (exp_pair (mul_nonneg hs he)) (Real.exp_pos (-E)).le
  rw [add_mul (Real.exp _),← Real.exp_add,← Real.exp_add,
    show s*E + -E = -(1-s)*E by ring,show -(s*E) + -E = -(1+s)*E by ring] at a
  linarith


theorem second_integrable : Integrable (fun E => E^2 * Real.exp (-E)) ρ := by
  have a := energyRead_integrable h.cut (by norm_num : (0:ℝ)<1-1/2)
  have b := energyRead_integrable h.cut (by norm_num : (0:ℝ)<1+1/2)
  apply ((a.add b).const_mul 4).mono'
    (by fun_prop : Continuous (fun E : ℝ => E^2 * Real.exp (-E))).aestronglyMeasurable
  filter_upwards [h.ae_positive] with E he
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ E^2 * Real.exp (-E))]
  linarith [quadratic_domination (by norm_num : (0:ℝ) ≤ 1/2) he,Real.exp_pos (-E)]

theorem second_bound : (∫ E, E^2 * Real.exp (-E) ∂ρ) ≤ 72 := by
  let M := ∫ E, E^2 * Real.exp (-E) ∂ρ
  let P (s : ℝ) := 72 + 84*s^2 + 168*s^4 - 138*s^6 + 112*s^8 - 56*s^10 + 16*s^12 - 2*s^14
  let D (s : ℝ) := (1-s)^8 * (1+s)^8
  have aux (s : ℝ) (hs : 0 < s) (hs' : s < 1) : M * D s ≤ P s := by
    have lo := sub_pos.mpr hs'
    have hi : 0 < 1+s := by linarith
    have a := h.integrable_one.const_mul 2
    have b := h.second_integrable.const_mul (s^2)
    have c := energyRead_integrable h.cut lo
    have d := energyRead_integrable h.cut hi
    have e := integral_mono_ae (a.add b) (c.add d)
      (h.ae_positive.mono fun _ he => quadratic_domination hs.le he)
    simp only [Pi.add_apply] at e
    rw [integral_add a b,integral_add c d,integral_const_mul,integral_const_mul,h.unit_mass] at e
    change 2*1 + s^2 * M ≤ energyRead ρ (1-s) + energyRead ρ (1+s) at e
    have lhs := mul_le_mul_of_nonneg_left e (by unfold D; positivity : 0 ≤ D s)
    have u := mul_le_mul_of_nonneg_left (h.cap _ lo) (by positivity : 0 ≤ (1+s)^8)
    have v := mul_le_mul_of_nonneg_left (h.cap _ hi) (by positivity : 0 ≤ (1-s)^8)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    unfold D P at *
    linear_combination lhs + u + v
  have ca : Continuous (fun s => M * D s) := by unfold D; fun_prop
  have cb : Continuous P := by unfold P; fun_prop
  have m := le_of_tendsto_of_tendsto ((ca.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    ((cb.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (show ∀ᶠ s : ℝ in 𝓝[>] 0, M * D s ≤ P s by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s h1 h2
      exact aux s h1 h2)
  simpa [D,P,M] using m

theorem variance_bound : (∫ E, (E-8)^2 * Real.exp (-E) ∂ρ) ≤ 8 := by
  have a := h.second_integrable
  have b := h.moment_one_integrable.const_mul 16
  have c := h.integrable_one.const_mul 64
  have ab : Integrable (fun E => E^2 * Real.exp (-E) - 16 * (E * Real.exp (-E))) ρ :=
    a.sub b
  have e (E : ℝ) : (E-8)^2 * Real.exp (-E) =
      E^2 * Real.exp (-E) - 16 * (E * Real.exp (-E)) + 64 * Real.exp (-E) := by ring
  simp_rw [e]
  rw [integral_add ab c,integral_sub a b,integral_const_mul,integral_const_mul,
    h.unit_mass,h.mean_eight]
  linarith [h.second_bound]


theorem middle_mass :
    1/2 ≤ ∫ E in Icc (4:ℝ) 12, Real.exp (-E) ∂ρ := by
  let I := Icc (4:ℝ) 12
  let f (E : ℝ) := Real.exp (-E)
  let v (E : ℝ) := (E-8)^2 * f E
  have hi : Integrable f ρ := h.integrable_one
  have vi : Integrable v ρ := by
    have e : v = fun E => E^2 * f E - 16 * (E*f E) + 64*f E := by
      funext E
      unfold v
      ring
    rw [e]
    exact (h.second_integrable.sub (h.moment_one_integrable.const_mul 16)).add (hi.const_mul 64)
  have ci := hi.indicator (show MeasurableSet I from measurableSet_Icc)
  have pt (E : ℝ) : 16 * f E ≤ v E + 16 * I.indicator f E := by
    by_cases he : E ∈ I
    · rw [Set.indicator_of_mem he]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    rw [Set.indicator_of_notMem he,mul_zero,add_zero]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simp only [I,mem_Icc,not_and_or,not_le] at he
    rcases he with a|b <;> nlinarith
  have b := integral_mono (hi.const_mul 16) (vi.add (ci.const_mul 16)) pt
  simp only [Pi.add_apply] at b
  rw [integral_const_mul,integral_add vi (ci.const_mul _),integral_const_mul,
    integral_indicator (show MeasurableSet I from measurableSet_Icc)] at b
  unfold I v f at b
  linarith [h.variance_bound,h.unit_mass]

theorem positive_all {t : ℝ} (ht : 0 < t) :
    Real.exp (-12*t)/2 ≤ energyRead ρ t := by
  have a : Real.exp (-12*t) * (∫ E in Icc (4:ℝ) 12, Real.exp (-E) ∂ρ) ≤ energyRead ρ t := by
    rw [← integral_const_mul]
    have hi := energyRead_integrable h.cut ht
    apply le_trans _ (setIntegral_le_integral (s := Icc (4:ℝ) 12) hi (Eventually.of_forall fun _ => (Real.exp_pos _).le))
    apply setIntegral_mono_on (h.integrable_one.integrableOn.const_mul _) hi.integrableOn measurableSet_Icc
    intro E he
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [he.1,he.2])
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left h.middle_mass (Real.exp_pos _).le).trans a

end TraceTouch
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.TraceTouch.mean_eight

#print axioms Foundations.Substitutions.WilsonTick.TraceTouch.variance_bound

#print axioms Foundations.Substitutions.WilsonTick.TraceTouch.positive_all
