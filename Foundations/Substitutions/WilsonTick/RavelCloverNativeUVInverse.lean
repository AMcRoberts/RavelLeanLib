import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVAnnulus

/-! # Return contraction for logarithmic intervals of every positive width -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}


def Shape (G : ℝ → ℝ) :=
  ContinuousOn G (Ioi 0) ∧ AntitoneOn G (Ioi 0) ∧
    (∀ t, 0 < t → 0 ≤ G t) ∧ (∀ t, 0 < t → t ≤ traceRadius → zoomWeight t * G t ≤ 1)

theorem inverse {A : ℝ} (shape : Shape G)
    (signal : UVRead (charge G) (squareFraction * (A/8))) {a : ℝ} (ha : 0 < a) :
    UVRead (window G a) ((A/8)*(1-Real.exp (-(8*a)))) := by
  have cap (t) (ht : 0 < t) (fit : t ≤ endRadius) :
      |zoomWeight t * window G a t| ≤ a := by
    have w := zoomWeight_pos ht ((fit.trans end_small).trans_lt radius_lt)
    have e := sandwich shape.1 shape.2.1 ha ht
    have pos := shape.2.2.1 _ (mul_pos (Real.exp_pos a) ht)
    rw [abs_of_nonneg (mul_nonneg w.le ((mul_nonneg ha.le pos).trans e.1))]
    refine (mul_le_mul_of_nonneg_left e.2 w.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right ha.le (shape.2.2.2 t ht (fit.trans end_small))
  apply (cut_reconstruct cap).mpr
  have shifted := uv_dilate signal (Real.exp_pos a)
  have eq : squareFraction * ((A/8)*(1-Real.exp (-(8*a)))) =
      squareFraction * (A/8) - squareFraction * (A/8) / (Real.exp a)^8 := by
    rw [Real.exp_neg,show 8*a=(↑(8:ℕ):ℝ)*a by norm_num,Real.exp_nat_mul,div_eq_mul_inv]
    ring
  rw [eq]
  unfold UVRead at *
  refine (signal.sub shifted).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [recut shape.1 a (show 0 < t from ht),mul_sub]

theorem slope_limits (A : ℝ) :
    Tendsto (fun a : ℝ => (A/8)*(1-Real.exp (-(8*a)))/a) (𝓝[>] 0) (𝓝 A) ∧
    Tendsto (fun a : ℝ => (A/8)*(Real.exp (8*a)-1)/a) (𝓝[>] 0) (𝓝 A) := by
  have e : HasDerivAt (fun a : ℝ => 8*a) 8 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (8:ℝ)
  have l := ((e.neg.exp.const_sub 1).const_mul (A/8)).tendsto_slope_zero_right
  have r := ((e.exp.sub_const 1).const_mul (A/8)).tendsto_slope_zero_right
  norm_num [smul_eq_mul] at l r
  constructor
  · convert l using 1
    · funext a; ring
  · convert r using 1
    · funext a; ring

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
