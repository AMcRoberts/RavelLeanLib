import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVInverse

/-! # The direct interval limit and its exact coefficient -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}


theorem forward {A a : ℝ} (shape : Shape G) (h : UVRead G A) (ha : 0 < a) :
    UVRead (window G a) ((A/8)*(1-Real.exp (-(8*a)))) := by
  have eq : (∫ u in (0:ℝ)..a, A * Real.exp ((-8)*u)) = (A/8)*(1-Real.exp (-(8*a))) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left Real.exp
      (by norm_num : (-8:ℝ) ≠ 0),integral_exp,smul_eq_mul,mul_zero,Real.exp_zero,neg_mul]
    ring
  unfold UVRead window
  simp_rw [← intervalIntegral.integral_const_mul,← eq,intervalIntegral.integral_of_le ha.le]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (continuous_const.mul (shape.1.comp_continuous
      (Real.continuous_exp.mul continuous_const) (fun u => mul_pos (Real.exp_pos u) ht))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds radius_pos)] with t ht hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have w := zoomWeight_pos (show 0 < t from ht) ((show t < traceRadius from hi).trans radius_lt)
    have p := mul_pos (Real.exp_pos u) (show 0 < t from ht)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg w.le (shape.2.2.1 _ p))]
    exact (mul_le_mul_of_nonneg_left (shape.2.1 ht p
      (le_mul_of_one_le_left (show 0 < t from ht).le (Real.one_le_exp hu.1.le))) w.le).trans
        (shape.2.2.2 t ht hi.le)
  · exact integrable_const _
  filter_upwards with u
  have b := uv_dilate h (Real.exp_pos u)
  have val : A / Real.exp u ^ 8 = A * Real.exp (-8*u) := by
    rw [neg_mul,Real.exp_neg,show 8*u=(↑(8:ℕ):ℝ)*u by norm_num,Real.exp_nat_mul,div_eq_mul_inv]
  unfold UVRead at b
  rw [val] at b
  exact b

theorem direct {A : ℝ} (shape : Shape G) (h : UVRead G A) :
    UVRead (charge G) (squareFraction * (A/8)) := by
  have a := forward shape h (Real.log_pos (by norm_num : (1:ℝ) < 2))
  have b := forward shape h (Real.log_pos (by norm_num : (1:ℝ) < 3))
  unfold UVRead at *
  have lim := (a.const_mul 2).sub b
  rw [Real.exp_neg,Real.exp_neg,
      show 8*Real.log 2=(↑(8:ℕ):ℝ)*Real.log 2 by norm_num,
      show 8*Real.log 3=(↑(8:ℕ):ℝ)*Real.log 3 by norm_num,
      Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),
      Real.exp_log (by norm_num : (0:ℝ)<3)] at lim
  have val : 2 * (A/8*(1-((2:ℝ)^8)⁻¹)) - A/8*(1-((3:ℝ)^8)⁻¹) =
      squareFraction * (A/8) := by unfold squareFraction; ring
  rw [val] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [charge_window shape.1 (show 0 < t from ht)]
  ring

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
