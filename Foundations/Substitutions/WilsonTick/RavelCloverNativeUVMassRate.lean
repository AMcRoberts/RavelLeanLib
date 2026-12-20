import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRecutRate

/-! # Relative matching at physical resolution with a variable width -/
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

namespace Recut
variable {d : ℝ} {k n : ℕ} {X Y : ℝ → ℝ}
theorem physical_step (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {u : ℝ} (hp : 0 ≤ u) (sp : 0 < s) (fit : s+s*u ≤ traceRadius) :
    zoomWeight s * (G s - G (s+s*u)) ≤ 1024*u := by
  have le := le_add_of_nonneg_right (a := s) (mul_nonneg sp.le hp)
  have sm := le.trans fit
  have a := ((fixed L sp (sm.trans_lt radius_lt)).sub
    (fixed L (sp.trans_le le) (fit.trans_lt radius_lt))).const_mul (zoomWeight s)
  have fine := L.meshMono.tendsto_atTop.comp nested_mesh
  have w : Tendsto (fun z : ℕ × ℕ => s*((m z.2:ℝ)+2)) nested atTop :=
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp fine)).const_mul_atTop sp
  have b := (w.inv_tendsto_atTop.const_mul 2048).const_add (1024*u)
  rw [mul_zero,add_zero] at b
  apply le_of_tendsto_of_tendsto a b
  filter_upwards [fine.eventually (regular_grid hg hs),w.eventually_ge_atTop 8] with z h wide
  refine (shift_cost hs (h (o z.1)) ⟨sp,sm⟩ le fit wide).2.trans_eq ?_
  change driftPrice (m z.2) s (s+s*u) = 1024*u + 2048*(s*((m z.2:ℝ)+2))⁻¹
  unfold driftPrice
  field_simp
  ring


def value (X : ℝ → ℝ) (s u : ℝ) :=
  zoomWeight s * localRead X s (s*u/8)

theorem weight_unit (sp : 0 < s) (fit : s ≤ traceRadius) : zoomWeight s ≤ 1 := by
  apply (zoomWeight_mono sp fit le_rfl).trans
  rw [zoomWeight,Real.log_inv,traceRadius,Real.log_exp,neg_neg,one_pow,mul_one]
  exact pow_le_one₀ radius_pos.le radius_lt.le

theorem estimate {r ε u : ℝ} (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (h : Fits X G r ε) (ep : 0 ≤ ε) (up : 0 < u) (sp : 0 < s)
    (low : r ≤ s) (fit : s+s*u ≤ traceRadius) :
    |value X s u - zoomWeight s * G s| ≤ ε + 1024*u := by
  let d := s*u/8
  have dp : 0 < d := by unfold d; positivity
  have sl := (le_add_of_nonneg_right (mul_pos sp up).le).trans fit
  have wp := zoomWeight_pos sp (sl.trans_lt radius_lt)
  have eq : s+8*d = s+s*u := by unfold d; ring
  have a : |value X s u - value G s u| ≤ ε := by
    have b := h s d low dp (eq.trans_le fit) .stop
    change mismatch X G s d ≤ _ at b
    have cmp : |localRead X s d - localRead G s d| ≤ ε := by
      rw [localRead,localRead,← sub_div,abs_div,abs_of_pos (price_pos _ dp)]
      exact (div_le_iff₀ (price_pos _ dp)).mpr b
    rw [value,value,← mul_sub,abs_mul,abs_of_pos wp]
    exact (mul_le_mul_of_nonneg_left cmp wp.le).trans (mul_le_of_le_one_left ep (weight_unit sp sl))
  have b := local_read_bounds (sheet_convergence hg hs L).1 sp.le dp
    (a := G (s+s*u)) (b := G s) (fun z hz =>
      ⟨(limit_order L hs (sp.trans hz.1) (hz.2.le.trans_eq eq)).2,
       (limit_order L hs sp hz.1.le).2⟩)
  have e := physical_step hg hs L up.le sp fit
  have lower : zoomWeight s * G (s+s*u) ≤ value G s u :=
    mul_le_mul_of_nonneg_left b.1 wp.le
  have upper : value G s u ≤ zoomWeight s * G s :=
    mul_le_mul_of_nonneg_left b.2 wp.le
  exact abs_le.mpr ⟨by linarith only [lower,e,(abs_le.mp a).1],
    by linarith only [upper,(abs_le.mp a).2,up]⟩

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.estimate
