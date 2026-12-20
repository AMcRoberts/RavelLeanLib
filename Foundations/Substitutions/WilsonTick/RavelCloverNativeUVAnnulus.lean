import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileJoint

import Foundations.Substitutions.WilsonTick.RavelCutReconstruction

/-! # A compact two-interval observable for the axial Wilson trace -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}


def window (G : ℝ → ℝ) (a t : ℝ) := ∫ u in (0:ℝ)..a, G (Real.exp u * t)

def primitive (G : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..Real.log t, G (Real.exp u)

def charge (G : ℝ → ℝ) (t : ℝ) :=
  window G (Real.log 2) t - ∫ u in Real.log 2..Real.log 3, G (Real.exp u * t)

theorem window_eq (hc : ContinuousOn G (Ioi 0)) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    window G a t = primitive G (Real.exp a * t) - primitive G t := by
  let f := fun u => G (Real.exp u)
  have c : Continuous f := hc.comp_continuous Real.continuous_exp (fun u => Real.exp_pos u)
  have e : (fun u => G (Real.exp u * t)) = fun u => f (u + Real.log t) := by
    funext u
    simp only [f,Real.exp_add,Real.exp_log ht]
  unfold window primitive
  rw [e,intervalIntegral.integral_comp_add_right,zero_add,
    Real.log_mul (Real.exp_pos _).ne' ht.ne',Real.log_exp]
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 (Real.log t)) (c.intervalIntegrable _ _))

theorem charge_window (hc : ContinuousOn G (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    charge G t = 2 * window G (Real.log 2) t - window G (Real.log 3) t := by
  have c : Continuous (fun u => G (Real.exp u * t)) :=
    hc.comp_continuous (Real.continuous_exp.mul continuous_const)
      (fun u => mul_pos (Real.exp_pos _) ht)
  unfold charge window
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 (Real.log 2)) (c.intervalIntegrable _ (Real.log 3))]
  ring

theorem charge_eq (hc : ContinuousOn G (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    charge G t = -localSquare (primitive G) t := by
  rw [charge_window hc ht,window_eq hc _ ht,window_eq hc _ ht,
    Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_log (by norm_num : (0:ℝ) < 3)]
  unfold localSquare cutReturn
  ring

theorem recut (hc : ContinuousOn G (Ioi 0)) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    localSquare (window G a) t = charge G t - charge G (Real.exp a*t) := by
  rw [charge_eq hc ht,charge_eq hc (mul_pos (Real.exp_pos _) ht)]
  unfold localSquare cutReturn
  rw [window_eq hc _ ht,window_eq hc _ (by positivity : 0 < 2*t),
    window_eq hc _ (by positivity : 0 < 3*t),mul_left_comm (Real.exp a) 2,
    mul_left_comm (Real.exp a) 3]
  ring

theorem sandwich (hc : ContinuousOn G (Ioi 0)) (down : AntitoneOn G (Ioi 0))
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    a*G (Real.exp a*t) ≤ window G a t ∧ window G a t ≤ a*G t := by
  have c : Continuous (fun u => G (Real.exp u * t)) :=
    hc.comp_continuous (Real.continuous_exp.mul continuous_const)
      (fun _ => mul_pos (Real.exp_pos _) ht)
  have cmp (u : ℝ) (hu : u ∈ Icc (0:ℝ) a) :
      G (Real.exp a*t) ≤ G (Real.exp u*t) ∧ G (Real.exp u*t) ≤ G t :=
    ⟨down (by exact mul_pos (Real.exp_pos _) ht) (by exact mul_pos (Real.exp_pos _) ht)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.2) ht.le),
     down ht (mul_pos (Real.exp_pos _) ht)
      (le_mul_of_one_le_left ht.le (Real.one_le_exp hu.1))⟩
  constructor
  · simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,window] using
      intervalIntegral.integral_mono_on (μ := volume) ha.le intervalIntegrable_const (c.intervalIntegrable _ _)
        (fun x hx => (cmp x hx).1)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,window] using
    intervalIntegral.integral_mono_on (μ := volume) ha.le (c.intervalIntegrable _ _) intervalIntegrable_const
      (fun x hx => (cmp x hx).2)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
