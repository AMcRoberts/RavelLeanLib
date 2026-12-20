import Foundations.Substitutions.WilsonTick.RavelCutReturn

/-! # Recovering the normalized ultraviolet trace from the local square -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology
noncomputable section

def UVRead (F : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun r => zoomWeight r * F r) (𝓝[>] 0) (𝓝 a)

theorem uv_dilate {F : ℝ → ℝ} {a t : ℝ} (h : UVRead F a) (ht : 0 < t) :
    UVRead (fun r => F (t*r)) (a/t^8) := by
  have z : Tendsto (fun r : ℝ => t*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,by filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ht hr⟩
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).const_mul t
  have lg := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have lim : Tendsto (fun r : ℝ => Real.log t / Real.log r⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop lg
  have ratio := ((lim.const_sub 1).pow 2).const_mul (t^8)
  rw [sub_zero,one_pow,mul_one] at ratio
  unfold UVRead at *
  refine ((h.comp z).div ratio (by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds one_pos),
    z.eventually (nhdsWithin_le_nhds (gt_mem_nhds one_pos))] with r hr small fit
  change 0 < r at hr
  have l := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr,small⟩)
  have l' := Real.log_pos (one_lt_inv_iff₀.mpr ⟨mul_pos ht hr,fit⟩)
  rw [mul_inv,Real.log_mul (by positivity) (by positivity),Real.log_inv t] at l'
  simp only [Pi.div_apply,Function.comp_apply,zoomWeight,mul_inv,Real.log_mul (by positivity : t⁻¹ ≠ 0)
    (by positivity : r⁻¹ ≠ 0),Real.log_inv t]
  have nz : Real.log r⁻¹ - Real.log t ≠ 0 := by linarith
  generalize Real.log r⁻¹ = y at l l' nz ⊢
  rw [show 1 - Real.log t / y = (y - Real.log t)/y by field_simp, neg_add_eq_sub]
  field_simp

theorem uv_return {F : ℝ → ℝ} {a : ℝ} (h : UVRead F a) :
    UVRead (cutReturn F) (2*(a/2^8)-a/3^8) := by
  have b := uv_dilate h (by norm_num : (0:ℝ)<2)
  have c := uv_dilate h (by norm_num : (0:ℝ)<3)
  unfold UVRead at *
  refine ((b.const_mul 2).sub c).congr fun r => ?_
  unfold cutReturn
  ring

theorem uv_square {F : ℝ → ℝ} {a : ℝ} (h : UVRead F a) :
    UVRead (localSquare F) (a-(2*(a/2^8)-a/3^8)) := by
  have b := uv_return h
  unfold UVRead at *
  exact (h.sub b).congr fun r => (mul_sub _ _ _).symm

theorem uv_rebuild_zero {D : ℝ → ℝ} (h : UVRead D 0) (k : ℕ) :
    UVRead (cutRebuild D k) 0 := by
  induction k with
  | zero => simp [UVRead,cutRebuild]
  | succ k ih =>
    have b := uv_return ih
    unfold UVRead at *
    norm_num at b
    have a := h.add b
    rw [add_zero] at a
    exact a.congr fun r => (mul_add _ _ _).symm

end
end Foundations.Substitutions.WilsonTick
