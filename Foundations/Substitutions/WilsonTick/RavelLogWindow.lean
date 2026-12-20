import Foundations.Substitutions.WilsonTick.RavelCloverSpectralIdentity
import Foundations.Substitutions.WilsonTick.RavelTraceShellGrowth

/-! # Cancelling the common interior of two logarithmic scale intervals -/
namespace Foundations.Substitutions.WilsonTick.LogTrace
open MeasureTheory Filter Set Topology
noncomputable section

def read (ρ : Measure ℝ) (x : ℝ) := zoomWeight (Real.exp (-x)) * energyRead ρ (Real.exp (-x))

def mean (f : ℝ → ℝ) (a L : ℝ) := (∫ x in a..a+L, f x) / L

variable {ρ : Measure ℝ}

theorem cont (hn : ρ (Iio 0) = 0) (hc : HasEnergyCutoffs ρ) :
    Continuous (read ρ) := by
  unfold read
  have h : Continuous (fun x : ℝ => energyRead ρ (Real.exp (-x))) :=
    continuous_iff_continuousAt.mpr fun x =>
      (energyRead_continuous hn hc (Real.exp_pos (-x))).comp (f := fun y : ℝ => Real.exp (-y))
        (show ContinuousAt (fun y : ℝ => Real.exp (-y)) x by fun_prop)
  exact (show Continuous (fun x : ℝ => zoomWeight (Real.exp (-x))) by
    simp only [zoomWeight,Real.log_inv,Real.log_exp,neg_neg]; fun_prop).mul h

theorem read_nonneg (ρ : Measure ℝ) (x : ℝ) : 0 ≤ read ρ x := by
  unfold read zoomWeight energyRead
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => Real.exp_nonneg _)

theorem read_cap (cap : TraceControlled ρ) {x : ℝ} (hx : 1 ≤ x) : |read ρ x| ≤ 1 := by
  rw [abs_of_nonneg (read_nonneg _ _)]
  exact cap _ (Real.exp_pos _) (Real.exp_le_exp.mpr (neg_le_neg hx))

theorem mean_range (cap : TraceControlled ρ) {a L : ℝ} (ha : 1 ≤ a) (hL : 0 < L) :
    mean (read ρ) a L ∈ Icc (0:ℝ) 1 := by
  have le : a ≤ a+L := by linarith
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg_of_forall le (read_nonneg ρ)) hL.le,?_⟩
  unfold mean
  rw [div_le_iff₀ hL]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (f := read ρ)
    (a := a) (b := a+L) (C := 1) (by
      rw [uIoc_of_le le]
      exact fun x hx => by rw [Real.norm_eq_abs]; exact read_cap cap (ha.trans hx.1.le))
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos hL] at b
  exact (le_abs_self _).trans b

private theorem end_cost (cap : TraceControlled ρ) {a u : ℝ} (ha : 1 ≤ a) (hu : 1 ≤ a+u) :
    |∫ x in a..a+u, read ρ x| ≤ |u| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := read ρ)
    (a := a) (b := a+u) (C := 1) (fun x hx => by
      rw [Real.norm_eq_abs]
      exact read_cap cap ((le_min ha hu).trans hx.1.le))
  simpa only [Real.norm_eq_abs,one_mul,add_sub_cancel_left] using h

theorem shift_cost (hn : ρ (Iio 0) = 0) (hc : HasEnergyCutoffs ρ)
    (cap : TraceControlled ρ) {a L u : ℝ} (ha : 1 ≤ a) (hu : 1 ≤ a+u) (hL : 0 < L) :
    |mean (fun x => read ρ (x+u)) a L - mean (read ρ) a L| ≤ 2*|u|/L := by
  have i (x y : ℝ) : IntervalIntegrable (read ρ) volume x y := (cont hn hc).intervalIntegrable _ _
  have e := intervalIntegral.integral_add_adjacent_intervals
    (i a (a+u)) (i (a+u) (a+L+u))
  have f := intervalIntegral.integral_add_adjacent_intervals
    (i a (a+L)) (i (a+L) (a+L+u))
  have eq : (∫ x in a+u..a+L+u, read ρ x) - (∫ x in a..a+L, read ρ x) =
      (∫ x in a+L..a+L+u, read ρ x) - (∫ x in a..a+u, read ρ x) := by linarith
  rw [mean,mean,intervalIntegral.integral_comp_add_right,← sub_div,abs_div,abs_of_pos hL,eq]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add (end_cost cap (by linarith) (by linarith)) (end_cost cap ha hu)).trans_eq
      (two_mul _).symm)) hL.le

end
end Foundations.Substitutions.WilsonTick.LogTrace
