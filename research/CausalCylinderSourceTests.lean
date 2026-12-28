import research.CausalCylinderSourceOrbit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills FourierTransform SchwartzMap
open Foundations.Substitutions.YangMills.Spectral (testMove test_formula slide wave translation move_ae)
open scoped Classical InnerProductSpace ENNReal ContDiff
noncomputable section

def frequencyScale : Spacetime ≃L[ℝ] Spacetime :=
  (LinearEquiv.smulOfNeZero ℝ Spacetime (-(2*Real.pi)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))).toContinuousLinearEquiv

def transform : TestFunction →L[ℂ] TestFunction :=
  (compCLMOfContinuousLinearEquiv ℂ frequencyScale).comp (fourierCLM ℂ TestFunction)

theorem transformed (f : TestFunction) (p : Spacetime) : transform f p =
    𝓕 f (frequencyScale p) := rfl

theorem onto : Function.Surjective transform := by
  intro f
  refine ⟨𝓕⁻ (compCLMOfContinuousLinearEquiv ℂ frequencyScale.symm f),?_⟩
  ext p
  rw [transformed,fourier_fourierInv_eq,compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem translate_test (f : TestFunction) (a p : Spacetime) :
    transform (testMove (slide a) f) p = wave a p * transform f p := by
  have move : ⇑(testMove (slide a) f) = (⇑f ∘ fun x => x + -a) := by
    funext x
    rw [test_formula]
    change f (((1 : Foundations.Substitutions.YangMills.Spectral.Frameˣ)⁻¹).val (x-a)) = _
    rw [inv_one,sub_eq_add_neg]
    rfl
  rw [transformed,transformed,SchwartzMap.fourier_coe,move]
  have shift := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ Spacetime) (⇑f) (-a)) (frequencyScale p)
  refine shift.trans ?_
  rw [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,wave]
  have eq : 2*Real.pi*⟪-a,frequencyScale p⟫_ℝ = ⟪p,a⟫_ℝ := by
    change 2*Real.pi*⟪-a, (-(2*Real.pi)⁻¹) • p⟫_ℝ = _
    rw [real_inner_smul_right,inner_neg_left,neg_mul_neg,← mul_assoc,
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero),one_mul,real_inner_comm]
  rw [show innerₗ Spacetime (-a) (frequencyScale p) = ⟪-a,frequencyScale p⟫_ℝ from rfl,eq]
  rfl

def weight (p : Spacetime) : ℂ := ((1:ℂ) + (time p : ℂ))^4

theorem weight_growth : weight.HasTemperateGrowth := by
  let clock : Spacetime →L[ℝ] ℝ := innerSL ℝ (Energy.axisTime 1)
  have eq : weight = fun p => ((1:ℂ)+(clock p:ℂ))^4 := by
    funext p
    simp [weight,clock,Energy.axisTime,EuclideanSpace.inner_single_left,time]
  rw [eq]
  fun_prop

def packet (μ : Measure Spacetime) [IsFiniteMeasure μ] :
    TestFunction →L[ℂ] Frequency.S.Model μ :=
  (toLpCLM ℂ ℂ 2 μ).comp ((smulLeftCLM ℂ weight).comp transform)

variable (μ : Measure Spacetime) [IsFiniteMeasure μ]

theorem packet_ae (f : TestFunction) :
    ∀ᵐ p ∂μ, packet μ f p = weight p * transform f p := by
  filter_upwards [(smulLeftCLM ℂ weight (transform f)).coeFn_toLp 2 μ] with p hp
  exact hp.trans (smulLeftCLM_apply_apply weight_growth _ _)

theorem packet_shift (f : TestFunction) (a : Spacetime) :
    packet μ (testMove (slide a) f) = translation μ a (packet μ f) := by
  apply Lp.ext
  filter_upwards [packet_ae μ f,packet_ae μ (testMove (slide a) f),
    move_ae μ a (packet μ f)] with p h k m
  change _ = Foundations.Substitutions.YangMills.Spectral.move μ a (packet μ f) p
  rw [k,m,h,translate_test,mul_left_comm]


theorem test_total (positive : μ (time ⁻¹' Set.Iio 0) = 0)
    (x : Frequency.S.Model μ) (h : ∀ f, ⟪x,packet μ f⟫_ℂ = 0) : x = 0 := by
  let F : Spacetime → ℂ := fun p => x p * star (weight p)
  have loc : LocallyIntegrable F μ := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have cont : Continuous fun p => star (weight p) := by unfold weight time; fun_prop
    exact ((Lp.memLp x).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
      |>.mul_continuousOn cont.continuousOn hK
  have zero : ∀ᵐ p ∂μ, F p = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero loc
    intro g smooth compact
    have hg : HasCompactSupport (Complex.ofRealCLM ∘ g) := compact.comp_left rfl
    have cg : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    obtain ⟨f,eq⟩ := onto (hg.toSchwartzMap cg)
    have e : ⟪packet μ f,x⟫_ℂ = 0 := by rw [← inner_conj_symm, h,map_zero]
    rw [L2.inner_def] at e
    refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards [packet_ae μ f] with p hp
    rw [hp,eq,RCLike.inner_apply]
    change g p • (x p * star (weight p)) = x p * star (weight p * (g p:ℂ))
    rw [Complex.real_smul,star_mul,show star (g p:ℂ) = (g p:ℂ) from Complex.conj_ofReal _]
    ring
  have good : ∀ᵐ p ∂μ, 0 ≤ time p := by
    rw [ae_iff]
    simp only [not_le]
    exact positive
  apply Lp.ext
  filter_upwards [zero,good,Lp.coeFn_zero ℂ 2 μ] with p z hp hx
  have ne : weight p ≠ 0 := by
    unfold weight
    rw [← Complex.ofReal_one,← Complex.ofReal_add]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [hx]
  exact (mul_eq_zero.mp z).resolve_right (star_ne_zero.mpr ne)

#print axioms test_total
#print axioms packet_shift

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source

