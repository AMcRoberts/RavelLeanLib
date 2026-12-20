import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSurvival

/-! # Moving observation radii in the same ordered Wilson limit -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

def sample (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (a : ℕ × ℕ) (s : ℝ) :=
  atTime g slope (m a.2) (o a.1) s

theorem fixed (L : Joint g slope m o F G) {x : ℝ} (xp : 0 < x) (small : x < 1) :
    Tendsto (fun a => sample g slope m o a x) nested (𝓝 (G x)) := by
  apply nested_limit (X := fun i j => atTime g slope (m j) (o i) x)
    (Y := fun i => F (o i) x) _ (L.volume x xp)
  exact Eventually.of_forall fun i => L.mesh (o i) x
    ⟨xp,by linarith [Nat.cast_nonneg (α := ℝ) (o i)]⟩ _
    ((oddScale_tendsto xp.le).comp L.meshMono.tendsto_atTop)

theorem moving_read (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    Tendsto (fun z : (ℕ × ℕ) × ℝ => sample g slope m o z.1 z.2)
      (nested ×ˢ 𝓝 r) (𝓝 (G r)) := by
  have c : ContinuousAt G r :=
    (trace_shape hg hs L R).1.continuousAt (Ioi_mem_nhds rp)
  have wide : r < upperRadius := by unfold upperRadius; linarith [radius_pos]
  have fine := L.meshMono.tendsto_atTop.comp nested_mesh
  have top : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp fine)
  have order := fine.eventually (lattice_order (g := g) hs)
  apply tendsto_order.mpr
  constructor
  · intro b low
    obtain ⟨y,⟨ry,yu⟩,by'⟩ := ((show ∀ᶠ y in 𝓝[>] r, y ∈ Ioo r upperRadius from
      Ioo_mem_nhdsGT wide).and ((c.eventually (lt_mem_nhds low)).filter_mono
        nhdsWithin_le_nhds)).exists
    have lim := fixed L (rp.trans ry) (yu.trans room)
    have ticks := (top.const_mul_atTop (half_pos rp)).eventually_ge_atTop 2
    have ne : Ioo (r/2) y ∈ 𝓝 r := Ioo_mem_nhds (half_lt_self rp) ry
    filter_upwards [prod_mem_prod (order.and (ticks.and (lim.eventually (lt_mem_nhds by')))) ne]
      with z h
    obtain ⟨⟨ord,tick,high⟩,left,right⟩ := h
    exact high.trans_le (ord (o z.1.1) _ tick z.2 y left.le right.le yu.le).2
  · intro b high
    obtain ⟨x,⟨xp,xr⟩,xb⟩ := ((show ∀ᶠ x in 𝓝[<] r, x ∈ Ioo 0 r from
      Ioo_mem_nhdsLT rp).and ((c.eventually (gt_mem_nhds high)).filter_mono
        nhdsWithin_le_nhds)).exists
    have lim := fixed L xp (xr.trans (wide.trans room))
    have ticks := (top.const_mul_atTop xp).eventually_ge_atTop 2
    have ne : Ioo x upperRadius ∈ 𝓝 r := Ioo_mem_nhds xr wide
    filter_upwards [prod_mem_prod (order.and (ticks.and (lim.eventually (gt_mem_nhds xb)))) ne]
      with z h
    obtain ⟨⟨ord,tick,small⟩,left,right⟩ := h
    exact (ord (o z.1.1) _ tick x z.2 le_rfl left.le right.le).2.trans_lt small

theorem moving_signal (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    Tendsto (fun z : (ℕ × ℕ) × ℝ => zoomWeight z.2 * sample g slope m o z.1 z.2)
      (nested ×ˢ 𝓝 r) (𝓝 (zoomWeight r * G r)) := by
  have c : ContinuousAt zoomWeight r := by
    unfold zoomWeight
    fun_prop (disch := positivity)
  exact (c.tendsto.comp tendsto_snd).mul (moving_read hg hs L R rp fit)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
