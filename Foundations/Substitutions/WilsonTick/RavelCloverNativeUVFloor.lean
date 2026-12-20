import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVResult

/-! # A uniformly positive lattice reading with room for a complete logarithmic interval -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}


def upperRadius : ℝ := 9/5*traceRadius

theorem room : upperRadius < 1 := by
  have h : traceRadius ≤ 1/2 := by
    rw [traceRadius,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  unfold upperRadius
  linarith

theorem floor_peak (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, ∀ p, ∃ r : ℝ,
      0 < r ∧ r ≤ traceRadius ∧ 7/2 ≤ r*((N:ℝ)+2) ∧
      1/2 < zoomWeight r * atTime g slope N p r := by
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have shrink : Tendsto (fun N : ℕ => (7/2:ℝ)/((N:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop far
  filter_upwards [scale_exact hg hs,shrink.eventually (gt_mem_nhds radius_pos)] with N h fit p
  obtain ⟨r,rp,small,j,peak⟩ := (h p).2 (1/2) (by norm_num)
  change 1/2 < zoomWeight r * atTime g slope N p r at peak
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  by_cases wide : 7/2 ≤ r*D
  · exact ⟨r,rp,small,wide,peak⟩
  let s := 7/2/D
  have eq : s*D=7/2 := div_mul_cancel₀ _ dp.ne'
  have le : r ≤ s := le_of_mul_le_mul_right (by linarith) dp
  have idx : oddScale s N = 1 := by
    change ⌊s*D/2⌋₊ = 1
    rw [eq]
    norm_num
  have same : oddScale r N = oddScale s N := by
    have u : oddScale r N ≤ oddScale s N := Nat.floor_le_floor (by gcongr)
    omega
  have value : atTime g slope N p r = atTime g slope N p s := by
    rw [atTime,atTime,oddAddress,oddAddress,same]
  have pos : 0 < atTime g slope N p r :=
    pos_of_mul_pos_right (lt_trans (by norm_num) peak) (by unfold zoomWeight; positivity)
  refine ⟨s,by unfold s; positivity,fit.le,eq.ge,?_⟩
  rw [← value]
  exact peak.trans_le (mul_le_mul_of_nonneg_right (zoomWeight_mono rp le fit.le) pos.le)

theorem lattice_order (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, ∀ p, ∀ t : ℝ, 2 ≤ t*((N:ℝ)+2) →
      ∀ u v, t ≤ u → u ≤ v → v ≤ upperRadius →
      0 ≤ atTime g slope N p v ∧ atTime g slope N p v ≤ atTime g slope N p u := by
  have hp : 0 < upperRadius := by unfold upperRadius; have := radius_pos; positivity
  filter_upwards [oddScale_eventually hp (p := 0) (by simpa using room)]
    with N far p t wide u v tu uv fit
  have mono {x y : ℝ} (e : x ≤ y) : oddScale x N ≤ oddScale y N :=
    Nat.floor_le_floor (by gcongr)
  have lo : 1 ≤ oddScale t N := Nat.le_floor (by push_cast; linarith)
  have b := far.2
  have h := mono fit
  have k := Nat.le_mul_of_pos_left (N+2) (show 0 < p+1 by omega)
  exact read_order hs.le N p (lo.trans (mono tu)) (mono uv) (by omega)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
