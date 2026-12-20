import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVTwoGrid

/-! # Transferring common physical smears without choosing a counting limit -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


def panelMean (g : GaugeGroup) (slope : ℝ) (N p A B : ℕ) (s d : ℝ) :=
  (∫ x in s..(s+s*d), pairedRead g slope N p A B s x) / (s*d)

theorem panel_error (hs : 0 < slope)
    (left : Regular g slope N p) (right : Regular g slope A B) (le : N ≤ A)
    (sm : s ∈ Ioc (0:ℝ) traceRadius) {d : ℝ} (dp : 0 < d) (fit : s+s*d ≤ traceRadius)
    (wide : 8 ≤ s*((N:ℝ)+2)) :
    |pairedRead g slope N p A B s s - panelMean g slope N p A B s d| ≤
      1024*d + 2048*(s*((N:ℝ)+2))⁻¹ := by
  have sp := sm.1
  have h := paired_panel hs left right le sm (le_add_of_nonneg_right (mul_pos sp dp).le) fit wide
  rw [add_sub_cancel_left] at h
  have e : driftPrice N s (s+s*d) = 1024*d + 2048*(s*((N:ℝ)+2))⁻¹ := by
    unfold driftPrice
    field_simp
    ring
  rw [e] at h
  apply le_of_mul_le_mul_left _ (mul_pos sp dp)
  rw [← abs_of_pos (mul_pos sp dp),← abs_mul,abs_of_pos (mul_pos sp dp),mul_sub,
    panelMean,mul_div_cancel₀ _ (mul_pos sp dp).ne']
  exact h

section
variable {N p A B : ℕ → ℕ} {r d : ℕ → ℝ}

theorem common_smear (hg : g.IsSimple) (hs : 0 < slope)
    (fine : Tendsto N atTop atTop) (ge : ∀ i, N i ≤ A i)
    (rp : ∀ i, 0 < r i) (small : Tendsto r atTop (𝓝 0))
    (wide : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (dp : ∀ i, 0 < d i) (thin : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => pairedRead g slope (N i) (p i) (A i) (B i) (r i) (r i) -
      panelMean g slope (N i) (p i) (A i) (B i) (r i) (d i)) atTop (𝓝 0) := by
  have fit := small.add (small.mul thin)
  rw [zero_mul,add_zero] at fit
  have h := (thin.const_mul 1024).add (wide.inv_tendsto_atTop.const_mul 2048)
  rw [mul_zero,mul_zero,zero_add] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [fine.eventually (regular_grid hg hs),
    (tendsto_atTop_mono ge fine).eventually (regular_grid hg hs),
    fit.eventually (gt_mem_nhds radius_pos),wide.eventually_ge_atTop 8]
    with i l a f w
  rw [Real.norm_eq_abs]
  exact panel_error hs (l _) (a _) (ge i)
    ⟨rp i,(le_add_of_nonneg_right (mul_pos (rp i) (dp i)).le).trans f.le⟩ (dp i) f.le w

theorem actual_transfer (hg : g.IsSimple) (hs : 0 < slope)
    {G : ℝ → ℝ} (run : Run g slope N p r) (ge : ∀ i, N i ≤ A i)
    (physical : Finer g slope G r A B) (dp : ∀ i, 0 < d i) (thin : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => panelMean g slope (N i) (p i) (A i) (B i) (r i) (d i) +
      zoomWeight (r i) * G (r i)) atTop (𝓝 1) := by
  have h := common_smear (p := p) (B := B) hg hs run.fine ge
    (fun i => (run.domain i).1) run.small run.wide dp thin
  have e := (run.peak.sub (fine_error run physical (le_refl (1:ℝ)))).sub h
  rw [sub_zero,sub_zero] at e
  refine e.congr fun i => ?_
  simp only [pairedRead,profile,blowup,mul_one,one_mul]
  change zoomWeight (r i) * atTime g slope (N i) (p i) (r i) - _ - _ = _
  ring

end

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.actual_transfer
