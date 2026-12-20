import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVInverse

/-! # Pointwise ultraviolet recovery from one fixed compact crossing -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}


theorem recover {A : ℝ} (shape : Shape G)
    (signal : UVRead (charge G) (squareFraction * (A/8))) : UVRead G A := by
  obtain ⟨lo,hi⟩ := slope_limits A
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,ha,below⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and (lo.eventually (lt_mem_nhds hb))).exists
    change 0 < a at ha
    have lim := (inverse shape signal ha).div_const a
    filter_upwards [lim.eventually (lt_mem_nhds below),self_mem_nhdsWithin] with t h ht
    have w : 0 ≤ zoomWeight t := by unfold zoomWeight; positivity
    have q := (sandwich shape.1 shape.2.1 ha (show 0 < t from ht)).2
    refine h.trans_le ((div_le_iff₀ ha).mpr ?_)
    exact (mul_le_mul_of_nonneg_left q w).trans_eq (by ring)
  intro b hb
  obtain ⟨a,ha,above⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and (hi.eventually (gt_mem_nhds hb))).exists
  change 0 < a at ha
  have lim := (uv_dilate (inverse shape signal ha) (Real.exp_pos (-a))).div_const a
  have eq : A/8*(1-Real.exp (-(8*a)))/(Real.exp (-a))^8/a = A/8*(Real.exp (8*a)-1)/a := by
    rw [Real.exp_neg,Real.exp_neg,inv_pow,show 8*a=(↑(8:ℕ):ℝ)*a by norm_num,
      Real.exp_nat_mul]
    field_simp
  rw [eq] at lim
  filter_upwards [lim.eventually (gt_mem_nhds above),self_mem_nhdsWithin] with t h ht
  have w : 0 ≤ zoomWeight t := by unfold zoomWeight; positivity
  have q := (sandwich shape.1 shape.2.1 ha (mul_pos (Real.exp_pos (-a)) (show 0 < t from ht))).1
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at q
  refine lt_of_le_of_lt ((le_div_iff₀ ha).mpr ?_) h
  exact le_trans (by ring : zoomWeight t * G t * a = zoomWeight t * (a * G t)).le
    (mul_le_mul_of_nonneg_left q w)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
