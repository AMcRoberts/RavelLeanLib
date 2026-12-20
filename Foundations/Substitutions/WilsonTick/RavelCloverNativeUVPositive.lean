import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVCharge

/-! # Uniform positive charge over an interval at every volume and sufficiently fine mesh -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}


def floorValue : ℝ := gain/512

theorem floorValue_pos : 0 < floorValue := div_pos gain_pos (by norm_num)

theorem scale_transfer {t r : ℝ} (tp : 0 < t) (tr : t ≤ r) (fit : r ≤ traceRadius)
    (wide : r ≤ 2*t) : zoomWeight r ≤ 256 * zoomWeight t := by
  have rp := tp.trans_le tr
  have a := Real.log_pos (one_lt_inv_iff₀.mpr ⟨rp,fit.trans_lt radius_lt⟩)
  have le := Real.log_le_log (inv_pos.mpr rp) (inv_anti₀ tp tr)
  exact (mul_le_mul (pow_le_pow_left₀ rp.le wide 8) (pow_le_pow_left₀ a.le le 2)
    (sq_nonneg _) (by positivity)).trans_eq (by unfold zoomWeight; ring)

def PeakBand (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  0 < r ∧ r ≤ traceRadius ∧ 7/2 ≤ r*((N:ℝ)+2) ∧
    1/2 < zoomWeight r * atTime g slope N p r ∧
    ∀ t ∈ Icc (4*r/7) (3*r/5), floorValue < zoomWeight t * charge (atTime g slope N p) t

theorem positive_band (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, ∃ r, PeakBand g slope N p r := by
  filter_upwards [floor_peak hg hs,lattice_order (g := g) hs] with N peak order p
  obtain ⟨r,rp,fit,wide,high⟩ := peak p
  refine ⟨r,rp,fit,wide,high,fun t ht => ?_⟩
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have small : 3*t ≤ upperRadius := by unfold upperRadius; linarith [ht.2]
  have ticks : 2 ≤ t*((N:ℝ)+2) := by
    linarith only [wide,mul_le_mul_of_nonneg_right ht.1
      (by positivity : 0 ≤ (N:ℝ)+2)]
  have price := interval_charge (G := atTime g slope N p) tp
    (by linarith [ht.2] : 5/3*t ≤ r) (by linarith [ht.1])
    (fun u v l le h => order p t ticks u v l le (h.trans small))
  have w := scale_transfer tp (by linarith [ht.2]) fit (by linarith [ht.1])
  have a : 0 < atTime g slope N p r :=
    pos_of_mul_pos_right (lt_trans (by norm_num) high) (by unfold zoomWeight; positivity)
  have low : 1/512 < zoomWeight t * atTime g slope N p r := by
    linarith only [high,mul_le_mul_of_nonneg_right w a.le]
  unfold floorValue
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left price.1
    (by unfold zoomWeight; positivity : 0 ≤ zoomWeight t))
  linarith only [mul_lt_mul_of_pos_left low gain_pos]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.positive_band
