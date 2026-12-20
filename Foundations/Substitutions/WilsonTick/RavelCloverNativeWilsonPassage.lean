import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonResolution

/-! # First passage from the native clover law

A comparison at any two positive times can start the clock. Both
readings can be taken from the same physical grid. The times need not
be neighboring reciprocal radii and no initial visibility is required.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open WilsonTicks Passage
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}

def Starts (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) :=
  ∃ r, ∃ᶠ a in nested, Hit g slope m o i a 0 r

theorem passage_of_speed (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) {s : ℝ} (sp : 0 < s)
    (high : threshold (i+1) < mean S.spectrum s) :
    ∃ k, caught C.law i 0 (k+1) := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  have nz : S.spectrum ≠ 0 := by
    intro z
    have p := threshold_positive ((radius_anti (Nat.le_succ _)).trans fit)
    rw [z] at high
    simp [mean,energyRead] at high
    exact high.not_ge p.le
  have idn (b : ℕ) : size C.law b = energyRead S.spectrum (radius b) := by
    rw [size_eq C,read _ (radius_positive _)]
  have pos : 0 < size C.law i := by rw [idn]; exact read_pos cut nz (radius_positive _)
  obtain ⟨k,lo,sm⟩ := ((radius_small.eventually (gt_mem_nhds pos)).and
    (radius_small.eventually (gt_mem_nhds sp))).exists
  have visible : radius k < size C.law (i+k) := by
    refine lt_of_lt_of_le lo ?_
    rw [size_eq C,size_eq C]
    exact (limit_order S.pair.axial hs (radius_positive _)
      (radius_anti (Nat.le_add_right i k))).2
  have smaller := (radius_anti (Nat.le_add_left k i)).trans sm.le
  have move := mean_order cut hn nz (radius_positive _) smaller
  have sec : mean S.spectrum (radius (i+k)) ≤ secant C.law (i+k) := by
    rw [secant,idn,idn,le_div_iff₀ (tick_pos _),mul_comm]
    exact tangent cut hn nz (radius_positive _) (radius_positive _)
  refine ⟨k,?_⟩
  rw [last_edge C hs fit,observed,if_pos visible,Nat.add_zero]
  exact ⟨Nat.zero_le _,high.trans_le (move.trans sec)⟩

theorem passage_of_contrast (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) {s t : ℝ} (sp : 0 < s) (st : s < t)
    (contrast : Real.exp (threshold (i+1)*(t-s))*S.timeRead t < S.timeRead s) :
    Starts g slope m o i := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  have tp := sp.trans st
  rw [read t tp,read s sp] at contrast
  have nz : S.spectrum ≠ 0 := by
    intro z
    simp [z,energyRead] at contrast
  have a := read_pos cut nz tp
  have gain := Real.log_lt_log (mul_pos (Real.exp_pos _) a) contrast
  rw [Real.log_mul (Real.exp_pos _).ne' a.ne',Real.log_exp] at gain
  have high : threshold (i+1) < mean S.spectrum s := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr st).le
    linarith only [tangent cut hn nz sp tp,gain]
  obtain ⟨k,hit⟩ := passage_of_speed C hs fit sp high
  exact ⟨_,(caught_placed C fit hit).frequently⟩

/-- If no fixed passage is seen, all positive-time readings are
bounded by one value, independently of how closely zero is approached. -/
theorem ceiling_of_no_start (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (miss : ¬ Starts g slope m o i)
    {s : ℝ} (sp : 0 < s) :
    S.timeRead s ≤ Real.exp (threshold (i+1)*radius i) * S.timeRead (radius i) := by
  have th := threshold_positive ((radius_anti (Nat.le_succ _)).trans fit)
  have rp := radius_positive i
  have nn := (limit_order S.pair.axial hs rp le_rfl).1
  rcases lt_or_ge s (radius i) with lt|ge
  · have le : S.timeRead s ≤ Real.exp (threshold (i+1)*(radius i-s))*S.timeRead (radius i) :=
      le_of_not_gt fun h => miss (passage_of_contrast C hs fit sp lt h)
    exact le.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ sp.le) th.le)) nn)
  exact (limit_order S.pair.axial hs rp ge).2.trans
    (le_mul_of_one_le_left nn (Real.one_le_exp_iff.mpr (mul_pos th rp).le))

theorem zero_of_no_start (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (miss : ¬ Starts g slope m o i) :
    UVRead S.timeRead 0 := by
  have lim := weight_zero.mul_const
    (Real.exp (threshold (i+1)*radius i) * S.timeRead (radius i))
  rw [zero_mul] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact mul_nonneg (by unfold zoomWeight; positivity)
      (limit_order S.pair.axial hs (show 0 < s from h) le_rfl).1
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact mul_le_mul_of_nonneg_left (ceiling_of_no_start C hs fit miss h)
      (by unfold zoomWeight; positivity)

theorem occupied_starts (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (bands : UV.Occupied g slope m o) : Starts g slope m o i := by
  by_contra miss
  have h := UV.sharp hg hs S.pair.axial S.pair.spectral bands
    (zero_of_no_start C hs fit miss)
  norm_num at h

/-- All three series follow in the recurrent-band case without a
separate first-passage or clock growth input. -/
theorem occupied_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (c : WilsonConditioner g slope m o i)
    (bands : UV.Occupied g slope m o) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ d, S.Calibrated d) :=
  (one_passage_iff hg hs C c).mp (occupied_starts hg hs C c.fit bands)

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
