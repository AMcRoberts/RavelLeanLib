import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRun

/-! # Dilation bounds and lattice margins for the clover signal -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {N p : ℕ → ℕ} {r : ℕ → ℝ}


def idx (N : ℕ → ℕ) (r : ℕ → ℝ) (i : ℕ) (t : ℝ) := oddScale (r i*t) (N i)

def profile (g : GaugeGroup) (slope : ℝ) (N p : ℕ → ℕ) (r : ℕ → ℝ)
    (i : ℕ) (t : ℝ) :=
  zoomWeight (r i) * atTime g slope (N i) (p i) (r i*t)

variable (h : Run g slope N p r)
include h

theorem idx_limit {t : ℝ} (tp : 0 < t) :
    Tendsto (fun i => (idx N r i t:ℝ) / resolution (N i) (r i)) atTop (𝓝 (t/2)) := by
  have a := scaled_address_limit (Eventually.of_forall fun i => (h.domain i).1) h.wide tp
  have b := (a.sub h.wide.inv_tendsto_atTop).div_const 2
  rw [sub_zero] at b
  refine b.congr fun i => ?_
  simp only [Pi.inv_apply]
  unfold idx oddAddress
  push_cast
  ring

theorem valid {t : ℝ} (tp : 0 < t) :
    ∀ᶠ i in atTop, 1 ≤ idx N r i t ∧
      2 * idx N r i t + 3 ≤ (p i+1)*(N i+2) := by
  have small := h.small.mul_const t
  rw [zero_mul] at small
  filter_upwards [small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    h.fine.eventually_ge_atTop 8,h.wide.eventually_ge_atTop (2/t)] with i sm big wide
  have rp := (h.domain i).1
  have lo := (div_le_iff₀ tp).mp wide
  unfold resolution at lo
  have a := Nat.floor_le (by positivity : 0 ≤ r i*t*((N i:ℝ)+2)/2)
  have b : r i*t*((N i:ℝ)+2) ≤ 1/2*((N i:ℝ)+2) := mul_le_mul_of_nonneg_right sm.le (by positivity)
  have c : (8:ℝ) ≤ N i := by exact_mod_cast big
  unfold idx oddScale
  refine ⟨Nat.le_floor (by push_cast; linarith),le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [a,b,c]

theorem profile_cap (hg : g.IsSimple) (hs : 0 < slope) {t : ℝ} (tp : 0 < t) :
    ∀ᶠ i in atTop, 0 ≤ profile g slope N p r i t ∧
      profile g slope N p r i t ≤ 2/t^8 ∧
      zoomWeight (r i*t) / zoomWeight (r i) * profile g slope N p r i t ≤ 1 := by
  have ratio := zoom_scale_ratio (Eventually.of_forall h.domain) h.small tp
  have small := h.small.mul_const t
  rw [zero_mul] at small
  filter_upwards [h.fine.eventually (scale_exact hg hs),valid h tp,
    small.eventually (gt_mem_nhds radius_pos),
    ratio.eventually (lt_mem_nhds (half_lt_self (pow_pos tp 8)))] with i e ok fit low
  have w := zoomWeight_pos (h.domain i).1 ((h.domain i).2.trans_lt radius_lt)
  have pos : 0 ≤ profile g slope N p r i t :=
    mul_nonneg w.le (read_order hs.le _ _ ok.1 le_rfl (by omega)).1
  have bd : zoomWeight (r i*t) / zoomWeight (r i) * profile g slope N p r i t ≤ 1 := by
    rw [profile,← mul_assoc,div_mul_cancel₀ _ w.ne']
    exact (e (p i)).1 _ (mul_pos (h.domain i).1 tp) fit.le ok.1
  refine ⟨pos,(le_div_iff₀ (by positivity)).mpr ?_,bd⟩
  linarith only [(mul_le_mul_of_nonneg_right low.le pos).trans bd]

theorem profile_order (hs : 0 < slope) {s t : ℝ} (sp : 0 < s) (le : s ≤ t) :
    ∀ᶠ i in atTop, profile g slope N p r i t ≤ profile g slope N p r i s := by
  filter_upwards [valid h sp,valid h (sp.trans_le le)] with i a b
  have rp := (h.domain i).1
  have k : idx N r i s ≤ idx N r i t := Nat.floor_le_floor (by gcongr)
  exact mul_le_mul_of_nonneg_left (read_order hs.le _ _ a.1 k (by omega)).2
    (by unfold zoomWeight; positivity)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
