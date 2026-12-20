import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVContact

/-! # An integrable critical majorant including Wilson contact -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


def density (t : ℝ) := 1 / (t * (Real.log t)^2)

theorem density_pos (sm : s ∈ Ioc (0:ℝ) traceRadius) : 0 < density s :=
  div_pos one_pos (mul_pos sm.1 (sq_pos_of_ne_zero
    (Real.log_neg sm.1 (sm.2.trans_lt radius_lt)).ne))

theorem contact_cap (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p t, t ∈ Ioc (0:ℝ) traceRadius →
      zoomWeight t * |atTime g slope N p t| ≤ C := by
  obtain ⟨K,kp,scaleCap⟩ := scale_bounds hg hs
  obtain ⟨B,bp,pr⟩ := contact_price g hs
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have shrink : Tendsto (fun N : ℕ => 2/((N:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop far
  refine ⟨max 1 (2^8*K*B),le_max_left _ _,?_⟩
  filter_upwards [scaleCap,pr,regular_grid hg hs,shrink.eventually (gt_mem_nhds radius_pos),
    far.eventually_ge_atTop 4] with N sc bd reg ok large p t tm
  have wp := zoomWeight_pos tm.1 (tm.2.trans_lt radius_lt)
  by_cases lo : 1 ≤ oddScale t N
  · have q := (reg p).2.1 t tm
    rw [resolved g slope N p lo] at q
    rw [← abs_of_pos wp,← abs_mul]
    exact (abs_le.mpr ⟨by linarith only [q.1],q.2⟩).trans (le_max_left _ _)
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have low : t ≤ 2/D := by
    rw [le_div_iff₀ dp]
    by_contra! e
    apply lo
    apply Nat.le_floor
    push_cast
    change 1 ≤ t*D/2
    linarith
  have e : 2/D*D=2 := div_mul_cancel₀ _ dp.ne'
  have w := (weight_window (J := 2) dp (by positivity : 0 < 2/D) e.ge e.le
    (by norm_num; exact large)).2
  have wc : D^8*zoomWeight t ≤ 2^8*(Real.log D)^2 :=
    (mul_le_mul_of_nonneg_left (zoomWeight_mono tm.1 low ok.le) (by positivity)).trans w
  let a := |raw g slope N p (oddAddress N t)|
  have q : (Real.log D)^2*a ≤ B := bd p _
  have an : 0 ≤ a := abs_nonneg _
  rw [atTime,read,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply le_trans _ (le_max_right _ _)
  have l := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sc p).2.2.2 an) wp.le
  apply l.trans
  change zoomWeight t * (K * D^8 * a) ≤ _
  linarith only [mul_le_mul_of_nonneg_right wc (mul_nonneg kp.le an),
    mul_le_mul_of_nonneg_left q kp.le]

theorem critical_cap (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p t, t ∈ Ioc (0:ℝ) traceRadius →
      t^7 * |atTime g slope N p t| ≤ C * density t := by
  obtain ⟨C,c,b⟩ := contact_cap hg hs
  refine ⟨C,c,b.mono fun N h p t tm => ?_⟩
  have l := Real.log_neg tm.1 (tm.2.trans_lt radius_lt)
  rw [density,← mul_div_assoc,mul_one,le_div_iff₀ (mul_pos tm.1 (sq_pos_of_ne_zero l.ne))]
  have q := h p t tm
  rw [zoomWeight,Real.log_inv,neg_sq] at q
  linarith only [q]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
