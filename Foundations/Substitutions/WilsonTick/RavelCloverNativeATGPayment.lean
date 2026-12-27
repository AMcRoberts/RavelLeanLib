import Foundations.Substitutions.WilsonTick.RavelCloverNativeATG
import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSharp

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set Bands.Wordwise
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ}
  {A : History.Family g slope} {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}

namespace Waiting.ATG

/-- A permanent mark forces a vanishing ultraviolet coefficient on the same row.
No calibration or construction of a hierarchy is used. -/
theorem zero_of_persistent (C : Record A W S row base rows) (hs : 0 < slope)
    {i : ℕ} (fit : radius i ≤ traceRadius)
    (sing : ∃ d, ∀ r, ((geometry C.law i d).capacity r).det = 0) :
    UVRead S.timeRead 0 := by
  have moment := (singular_moment C hs fit).mp sing
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  let major (E : ℝ) := E + Real.exp 1 * Real.exp (-1 * E)
  have fin : Integrable major S.spectrum :=
    moment.add ((energyRead_integrable cut one_pos).const_mul _)
  have bound (t : ℝ) (pos : 0 < t) : S.timeRead t ≤ ∫ E, major E ∂S.spectrum := by
    rw [read _ pos]
    apply integral_mono_ae (energyRead_integrable cut pos) fin
    have support : ∀ᵐ E ∂S.spectrum, 0 ≤ E := by
      rw [ae_iff,show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun _ => not_le]
      exact hn
    filter_upwards [support] with E hE
    have small := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) hE)
    refine small.trans ?_
    unfold major
    rcases le_total 1 E with hi | lo
    · exact hi.trans (le_add_of_nonneg_right (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    · apply le_add_of_nonneg_of_le hE
      rw [← Real.exp_add,neg_one_mul,← sub_eq_add_neg]
      exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr lo)
  have lim := weight_zero.mul_const (∫ E, major E ∂S.spectrum)
  rw [zero_mul] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (mul_nonneg (pow_nonneg (show 0 < t from ht).le _) (sq_nonneg _))
      (limit_order S.pair.axial hs (show 0 < t from ht) le_rfl).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_le_mul_of_nonneg_left (bound t ht)
      (mul_nonneg (pow_nonneg (show 0 < t from ht).le _) (sq_nonneg _))

theorem exit_of_signal (C : Record A W S row base rows) (hs : 0 < slope)
    (signal : ¬ UVRead S.timeRead 0) {i : ℕ} (fit : radius i ≤ traceRadius) :
    ∀ d, ∃ r, ((geometry C.law i d).capacity r).det ≠ 0 := by
  intro d
  by_contra none
  exact signal (zero_of_persistent C hs fit ⟨d,fun r => not_not.mp (fun h => none ⟨r,h⟩)⟩)



variable (C : Record A W S row base rows) (hg : g.IsSimple) (hs : 0 < slope)
    {i : ℕ} (fit : radius i ≤ traceRadius)

include hs fit in
theorem budget_iff_exits :
    BddAbove (range (price C.law i)) ↔
      (∀ d, ∃ r, ((geometry C.law i d).capacity r).det ≠ 0) ∧
      Summable (Survivor.waitingBefore C.law i) := by
  rw [price_eq C hs fit,clears,← Survivor.full_loss C fit]
  have nn (k : ℕ) : 0 ≤ tick (i+k)*count C.law i k :=
    mul_nonneg (tick_pos _).le (Finset.sum_nonneg fun j _ => (bounds C.law i j k).1)
  constructor
  · rintro ⟨B,cap⟩
    exact summable_of_sum_range_le nn (c := B) fun k => cap (mem_range_self k)
  · intro h
    refine ⟨∑' k, tick (i+k)*count C.law i k,?_⟩
    rintro _ ⟨K,rfl⟩
    exact h.sum_le_tsum _ (fun k _ => nn k)

include hg hs fit in
/-- The reverse implication first obtains escape from the physical signal,
then sums the first-exit charges. Neither step consumes an ATG closure. -/
theorem raw_payment :
    BddAbove (range (price C.law i)) ↔
      ¬ UVRead S.timeRead 0 ∧ Summable (Survivor.waitingBefore C.law i) := by
  rw [budget_iff_exits C hs fit]
  constructor
  · intro paid
    obtain ⟨c,cal⟩ := ((payment C hs fit hg).mp paid).2.2.2.2
    refine ⟨?_,paid.2⟩
    intro zero
    unfold UVRead at zero
    have h : UVRead (fun t => c^2 * S.timeRead t) 0 := by
      have z := zero.const_mul (c^2)
      rw [mul_zero] at z
      exact z.congr fun t => mul_left_comm _ _ _
    exact (Wick.amplitude_positive hg).ne' (tendsto_nhds_unique cal.2 h)
  · rintro ⟨signal,delay⟩
    exact ⟨exit_of_signal C hs signal fit,delay⟩

include hg hs fit in
theorem occupied_payment (occ : UV.Occupied g slope m o) :
    (∀ d, ∃ r, ((geometry C.law i d).capacity r).det ≠ 0) ∧
    (BddAbove (range (price C.law i)) ↔ Summable (Survivor.waitingBefore C.law i)) := by
  have sig : ¬ UVRead S.timeRead 0 := fun zero =>
    (half_pos zero_lt_one).not_ge (UV.sharp hg hs S.pair.axial S.pair.spectral occ zero)
  exact ⟨exit_of_signal C hs sig fit,(raw_payment C hg hs fit).trans (and_iff_right sig)⟩

end Waiting.ATG

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.zero_of_persistent
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.exit_of_signal
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.budget_iff_exits
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.raw_payment
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ATG.occupied_payment
