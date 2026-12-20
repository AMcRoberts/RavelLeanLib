import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVFloor

/-! # Lower and upper bounds for a whole interval of crossing measurements -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}


def gain : ℝ := Real.log (5/3) - (Real.log 3 - Real.log 2)

theorem gain_pos : 0 < gain := by
  rw [gain,sub_pos,← Real.log_div (by norm_num) (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem interval_charge {r t : ℝ} (ht : 0 < t) (lo : 5/3*t ≤ r) (hi : r ≤ 2*t)
    (ord : ∀ u v, t ≤ u → u ≤ v → v ≤ 3*t → 0 ≤ G v ∧ G v ≤ G u) :
    gain * G r ≤ charge G t ∧ charge G t ≤ Real.log 2 * G t := by
  let f := fun u => G (Real.exp u * t)
  have a : 0 ≤ Real.log (5/3) := Real.log_nonneg (by norm_num)
  have b := Real.log_le_log (by norm_num : (0:ℝ)<5/3) (by norm_num : (5:ℝ)/3 ≤ 2)
  have c := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ 3)
  have l {x : ℝ} (hx : 0 ≤ x) : t ≤ Real.exp x*t :=
    le_mul_of_one_le_left ht.le (Real.one_le_exp hx)
  have u {x : ℝ} (hx : x ≤ Real.log 3) : Real.exp x*t ≤ 3*t :=
    mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hx).trans_eq
      (Real.exp_log (by norm_num))) ht.le
  have integr {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y3 : y ≤ Real.log 3) :
      IntervalIntegrable f volume x y := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le xy]
    intro v hv w hw le
    exact (ord _ _ (l (x0.trans hv.1))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr le) ht.le) (u (hw.2.trans y3))).2
  have pos {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y3 : y ≤ Real.log 3) :
      0 ≤ ∫ z in x..y, f z := by
    apply intervalIntegral.integral_nonneg xy
    intro v hv
    exact (ord t _ le_rfl (l (x0.trans hv.1)) (u (hv.2.trans y3))).1
  have first : Real.log (5/3)*G r ≤ ∫ z in (0:ℝ)..Real.log (5/3), f z := by
    have q (z : ℝ) (hz : z ∈ Icc (0:ℝ) (Real.log (5/3))) : G r ≤ f z :=
      (ord _ r (l hz.1) ((mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hz.2).trans_eq
        (Real.exp_log (by norm_num))) ht.le).trans lo) (by linarith)).2
    simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] using
      intervalIntegral.integral_mono_on a intervalIntegrable_const (integr le_rfl a (b.trans c)) q
  have last : (∫ z in Real.log 2..Real.log 3, f z) ≤ (Real.log 3-Real.log 2)*G r := by
    have q (z : ℝ) (hz : z ∈ Icc (Real.log 2) (Real.log 3)) : f z ≤ G r :=
      (ord r _ (by linarith) (hi.trans (mul_le_mul_of_nonneg_right
        ((Real.exp_log (by norm_num : (0:ℝ)<2)).symm.trans_le (Real.exp_le_exp.mpr hz.1))
        ht.le)) (u hz.2)).2
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on c (integr (a.trans b) c le_rfl) intervalIntegrable_const q
  have top : (∫ z in (0:ℝ)..Real.log 2, f z) ≤ Real.log 2 * G t := by
    have q (z : ℝ) (hz : z ∈ Icc (0:ℝ) (Real.log 2)) : f z ≤ G t :=
      (ord t _ le_rfl (l hz.1) (u (hz.2.trans c))).2
    simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] using
      intervalIntegral.integral_mono_on (a.trans b) (integr le_rfl (a.trans b) c)
        intervalIntegrable_const q
  change gain*G r ≤ (∫ z in (0:ℝ)..Real.log 2, f z) - (∫ z in Real.log 2..Real.log 3, f z) ∧
    (∫ z in (0:ℝ)..Real.log 2, f z) - (∫ z in Real.log 2..Real.log 3, f z) ≤ _
  unfold gain
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (integr le_rfl a (b.trans c)) (integr a b c)
  constructor
  · linarith only [first,last,eq,pos a b c]
  exact (sub_le_self _ (pos (a.trans b) c le_rfl)).trans top

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
