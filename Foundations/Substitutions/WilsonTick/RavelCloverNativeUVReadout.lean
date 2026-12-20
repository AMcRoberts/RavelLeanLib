import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVEightSteps

/-! # Uniform trace extraction from nine bounded source correlations -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

theorem physical_shift (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (sp : 0 < s) (fit : s+s^2 ≤ traceRadius) :
    zoomWeight s * (G s - G (s+s^2)) ≤ 1024*s := by
  have le := le_add_of_nonneg_right (a := s) (sq_nonneg s)
  have sm := le.trans fit
  have a := ((fixed L sp (sm.trans_lt radius_lt)).sub
    (fixed L (sp.trans_le le) (fit.trans_lt radius_lt))).const_mul (zoomWeight s)
  have fine := L.meshMono.tendsto_atTop.comp nested_mesh
  have w : Tendsto (fun z : ℕ × ℕ => s*((m z.2:ℝ)+2)) nested atTop :=
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp fine)).const_mul_atTop sp
  have b := (w.inv_tendsto_atTop.const_mul 2048).const_add (1024*s)
  rw [mul_zero,add_zero] at b
  apply le_of_tendsto_of_tendsto a b
  filter_upwards [fine.eventually (regular_grid hg hs),w.eventually_ge_atTop 8] with z h wide
  refine (shift_cost hs (h (o z.1)) ⟨sp,sm⟩ le fit wide).2.trans_eq ?_
  change driftPrice (m z.2) s (s+s^2) = 1024*s + 2048*(s*((m z.2:ℝ)+2))⁻¹
  unfold driftPrice
  field_simp
  ring

def extract (ρ : Measure ℝ) (s : ℝ) :=
  zoomWeight s * (difference (sourceRead ρ) (s^2/8) 8 s / (s^2/8)^8)

theorem extraction_bound (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (sp : 0 < s) (fit : s+s^2 ≤ traceRadius) :
    0 ≤ zoomWeight s * G s - extract ρ s ∧
    zoomWeight s * G s - extract ρ s ≤ 1026*s := by
  have le := le_add_of_nonneg_right (a := s) (sq_nonneg s)
  have sm := le.trans fit
  have small := sm.trans_lt radius_lt
  have wp := zoomWeight_pos sp small
  have dp : 0 < s^2/8 := by positivity
  obtain ⟨lo,hi⟩ := eight_steps hg hs L R sp dp.le
  rw [show 8*(s^2/8) = s^2 by ring] at lo
  obtain ⟨yn,cmp⟩ := limit_order L hs sp le
  have xn := yn.trans cmp
  constructor
  · apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ wp.le
    exact ((div_le_iff₀' (pow_pos dp 8)).mpr hi).trans
      (mul_le_of_le_one_left xn (Real.exp_le_one_iff.mpr (neg_nonpos.mpr sp.le)))
  have j := mul_le_mul_of_nonneg_left ((le_div_iff₀' (pow_pos dp 8)).mpr lo) wp.le
  have cap : zoomWeight s * G (s+s^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left cmp wp.le).trans (limit_cap L sp sm hg hs)
  have b : 1-Real.exp (-(s+s^2)) ≤ 2*s := by
    nlinarith only [Real.add_one_le_exp (-(s+s^2)),mul_le_mul_of_nonneg_left small.le sp.le]
  have k := (mul_le_mul_of_nonneg_right b (mul_nonneg wp.le yn)).trans
    (mul_le_of_le_one_right (by positivity) cap)
  unfold extract
  linarith only [j,k,physical_shift hg hs L sp fit]

theorem extraction_limit (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    Tendsto (fun s => zoomWeight s * G s - extract ρ s) (𝓝[>] 0) (𝓝 0) := by
  have s : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have a := s.add (s.pow 2)
  have b := s.const_mul 1026
  rw [zero_pow (by decide : 2 ≠ 0),zero_add] at a
  rw [mul_zero] at b
  have e := (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ zoomWeight t*G t-extract ρ t ∧
      zoomWeight t*G t-extract ρ t ≤ 1026*t := by
    filter_upwards [e,a.eventually (gt_mem_nhds radius_pos)] with t tp fit
    exact extraction_bound hg hs L R tp fit.le
  exact squeeze_zero' (h.mono fun _ v => v.1) (h.mono fun _ v => v.2) b

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.extraction_limit
