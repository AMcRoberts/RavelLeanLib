import Foundations.Substitutions.WilsonTick.RavelContinuumCharge

/-! # Matching the normalized crossing to the microscopic Wilson estimate -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
noncomputable section

variable {g : GaugeGroup} {slope : ℝ}

def firstRadius (N : ℕ) := 3/((N:ℝ)+2)

theorem firstRadius_limit : Tendsto firstRadius atTop (𝓝[>] 0) := by
  have a : Tendsto firstRadius atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact tendsto_nhdsWithin_iff.mpr ⟨a,Eventually.of_forall fun i =>
    (show 0 < firstRadius i by unfold firstRadius; positivity)⟩

theorem firstRadius_index (N : ℕ) : oddScale (firstRadius N) N = 1 := by
  rw [oddScale,firstRadius,div_mul_cancel₀ _ (by positivity : (N:ℝ)+2 ≠ 0)]
  norm_num

theorem micro_charge_lower (hg : g.IsSimple) (hs : 0 < slope)
    (dim : DimensionFourScale g slope) :
    ∃ b > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      b ≤ fixedCutSquare g slope N p (firstRadius N) := by
  obtain ⟨c,hc,low⟩ := microscopic_lower hg hs
  obtain ⟨d,hd,scale⟩ := dim
  have pos := mul_pos hd hc
  refine ⟨d*c/2,half_pos pos,?_⟩
  have cost := ((weight_zero.comp firstRadius_limit).const_mul 2).div_const (zoomWeight endRadius)
  rw [mul_zero,zero_div] at cost
  filter_upwards [low,scale,fixed_cut_account hg hs,
    (tendsto_nhdsWithin_iff.mp firstRadius_limit).1.eventually (gt_mem_nhds end_pos),
    cost.eventually (gt_mem_nhds (half_pos pos))] with N b z acc le e p
  have r : 0 < firstRadius N := by unfold firstRadius; positivity
  have idx := firstRadius_index N
  obtain ⟨S,_,_,_,_,_,up⟩ := acc p (firstRadius N) r le.le idx.ge
  have ca := b p
  let C := ravelTwoPoint g slope N p 3
  let Z := traceNormalization g slope N
  let D := (N:ℝ)+2
  change c ≤ D^8 * zoomWeight (firstRadius N) * C at ca
  change d*D^8 ≤ Z^2 at z
  have dp : 0 < D := by unfold D; positivity
  have t : 0 < zoomWeight (firstRadius N) * C := by
    rw [mul_assoc] at ca
    exact pos_of_mul_pos_right (hc.trans_le ca) (by positivity)
  have i : oddAddress N (firstRadius N) = 3 := by rw [oddAddress,idx]
  rw [i] at up
  change zoomWeight (firstRadius N) * (Z^2*C) - fixedCutSquare g slope N p (firstRadius N) ≤ _ at up
  change 2 * zoomWeight (firstRadius N) / zoomWeight endRadius < d*c/2 at e
  linarith [mul_le_mul_of_nonneg_left ca hd.le,mul_le_mul_of_nonneg_right z t.le]

/-- Conversely, any positive response here fixes the normalization from
below. This direction uses the unrenormalized thermal estimate. -/
theorem dimension_of_micro_charge (hg : g.IsSimple) (hs : 0 < slope)
    {b : ℝ} (hb : 0 < b) (h : ∀ᶠ N : ℕ in atTop, ∃ p,
      b ≤ fixedCutSquare g slope N p (firstRadius N)) : DimensionFourScale g slope := by
  obtain ⟨K,hk,raw⟩ := uniform_raw_bound g hs
  refine ⟨b*slope^2/(4*3^8*K),by positivity,?_⟩
  filter_upwards [h,raw,fixed_cut_account hg hs,
    (tendsto_nhdsWithin_iff.mp firstRadius_limit).1.eventually (gt_mem_nhds end_pos)]
      with N sig a acc le
  obtain ⟨p,hp⟩ := sig
  let D := (N:ℝ)+2
  let r := firstRadius N
  let Z := traceNormalization g slope N
  let C := ravelTwoPoint g slope N p 3
  have dp : 1 < D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) N]
  have rp : 0 < r := by unfold r firstRadius; positivity
  have rt : r < 1 := le.trans (end_small.trans_lt radius_lt)
  have idx := firstRadius_index N
  obtain ⟨S,_,_,_,_,pay,_⟩ := acc p r rp le.le idx.ge
  rw [show oddAddress N r = 3 by rw [oddAddress,idx]] at pay
  change 0 ≤ zoomWeight r * (Z^2*C) - fixedCutSquare g slope N p r at pay
  have peak : b ≤ zoomWeight r * (Z^2*C) := hp.trans (sub_nonneg.mp pay)
  have nn := (pos_of_mul_pos_right (hb.trans_le peak) (zoomWeight_pos rp rt).le).le
  have hlog := Real.log_pos (one_lt_inv_iff₀.mpr ⟨rp,rt⟩)
  have eq : r*D = 3 := div_mul_cancel₀ _ (by linarith : D ≠ 0)
  have lg := Real.log_le_log (inv_pos.mpr rp) ((inv_le_iff_one_le_mul₀ rp).mpr
    (by rw [mul_comm]; linarith : 1 ≤ D*r))
  have w : D^8 * zoomWeight r ≤ 3^8 * Real.log D^2 := by
    rw [zoomWeight,← mul_assoc,mul_comm (D^8),← mul_pow,eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le lg 2) (by positivity)
  have cost : (slope * Real.log D/2)^2 * C ≤ K := a p 3
  change b*slope^2/(4*3^8*K) * D^8 ≤ Z^2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have p1 := mul_le_mul_of_nonneg_left peak (by positivity : 0 ≤ D^8)
  have p2 := mul_le_mul_of_nonneg_right w nn
  have p3 : D^8*b ≤ 3^8 * Real.log D^2 * (Z^2*C) := by linarith
  linarith [mul_le_mul_of_nonneg_left p3 (sq_nonneg slope),
    mul_le_mul_of_nonneg_left cost (sq_nonneg Z)]

theorem dimension_iff_micro_charge (hg : g.IsSimple) (hs : 0 < slope) :
    DimensionFourScale g slope ↔
      ∃ b > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, b ≤ fixedCutSquare g slope N p (firstRadius N) := by
  refine ⟨micro_charge_lower hg hs,?_⟩
  rintro ⟨b,hb,e⟩
  exact dimension_of_micro_charge hg hs hb (e.mono fun _ v => ⟨0,v 0⟩)

theorem charge_peak_sequence (hg : g.IsSimple) (hs : 0 < slope) :
    PhysicalTraceSignal g slope ∨
    ∃ (p : ℕ → ℕ) (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) ∧
      (∀ᶠ N in atTop, 1 ≤ oddScale (r N) N) ∧
      Tendsto (fun N => fixedCutSquare g slope N (p N) (r N)) atTop (𝓝 1) := by
  obtain ⟨p,r,hr,h⟩ := peak_sequence hg hs
  by_cases zero : Tendsto r atTop (𝓝 0)
  · right
    have h0 : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨zero,hr.mono fun _ hi => hi.1⟩
    have fit := hr.mono fun _ hi => hi.2.2
    refine ⟨p,r,h0,fit,?_⟩
    have a := h.sub (moving_end_zero hg hs tendsto_id p h0 fit)
    simpa only [id_eq,sub_sub_cancel,sub_zero] using a
  · exact Or.inl (physical_of_radius hs (N := id) strictMono_id
      (by filter_upwards [hr] with i hi; exact ⟨hi.1,hi.2.1⟩) h zero)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.dimension_iff_micro_charge
#print axioms Foundations.Substitutions.WilsonTick.charge_peak_sequence
