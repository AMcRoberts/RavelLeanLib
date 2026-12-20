import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordQuadrature

/-! # Two endpoint control of the fast Wilson modes -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}


def Slow (m : ℕ) (A r : ℝ) := 1 ≤ A*r^m ∧ r^m ≤ A

theorem fast_at_cut {A r : ℝ} {m k : ℕ} (ha : 1 ≤ A) (hr : 0 ≤ r)
    (hk : m ≤ k) (hk' : k ≤ 3*m) (fast : ¬ Slow m A r) :
    A*r^k ≤ 1 + r^(4*m) := by
  by_cases h : 1 ≤ A*r^m
  · have high : A < r^m := lt_of_not_ge (fun le => fast ⟨h,le⟩)
    have u : 1 ≤ r := le_of_not_gt fun e =>
      (ha.trans_lt high).not_ge (pow_le_one₀ hr e.le)
    calc
      _ ≤ r^m * r^k := mul_le_mul_of_nonneg_right high.le (pow_nonneg hr _)
      _ = r^(m+k) := (pow_add _ _ _).symm
      _ ≤ r^(4*m) := pow_le_pow_right₀ u (by omega)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  · have u : r ≤ 1 := le_of_not_ge fun e =>
      h (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ e))
    exact ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr u hk)
      (zero_le_one.trans ha)).trans (le_of_not_ge h)).trans
      (le_add_of_nonneg_right (pow_nonneg hr _))

theorem slow_log {A r : ℝ} {m : ℕ} (ha : 1 ≤ A) (hr : 0 ≤ r)
    (hm : 0 < m) (h : Slow m A r) :
    0 < r ∧ (m:ℝ)*|Real.log r| ≤ Real.log A := by
  have ap := zero_lt_one.trans_le ha
  have rp : 0 < r := by
    refine hr.lt_of_ne ?_
    intro e
    have low := h.1
    rw [← e,zero_pow hm.ne',mul_zero] at low
    exact one_pos.not_ge low
  have high := Real.log_le_log (pow_pos rp _) h.2
  have low := Real.log_le_log one_pos h.1
  rw [Real.log_one,Real.log_mul ap.ne' (pow_pos rp m).ne',Real.log_pow] at low
  rw [Real.log_pow] at high
  refine ⟨rp,?_⟩
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),← abs_mul,abs_le]
  exact ⟨by linarith,high⟩

open scoped Classical in
def retainedSum {d : ℕ} (m : ℕ) (A : ℝ) (r w : Fin d → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => Slow m A (r i)), w i * r i ^ k

theorem discarded {d m k : ℕ} {A : ℝ} (ha : 1 ≤ A)
    {r w : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hk : m ≤ k) (hk' : k ≤ 3*m) :
    let E := (∑ i, w i * r i ^ k) - retainedSum m A r w k
    0 ≤ E ∧ A * E ≤ (∑ i, w i) + ∑ i, w i * r i^(4*m) := by
  classical
  let S := Finset.univ.filter (fun i => Slow m A (r i))
  let T := Finset.univ \ S
  have e : (∑ i, w i * r i ^ k) - retainedSum m A r w k =
      ∑ i ∈ T, w i * r i^k := by
    exact (Finset.sum_sdiff_eq_sub (Finset.subset_univ S)).symm
  dsimp only
  rw [e,Finset.mul_sum,← Finset.sum_add_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw _) (pow_nonneg (hr _) _),?_⟩
  refine le_trans (b := ∑ i ∈ T, (w i + w i * r i ^ (4*m))) (Finset.sum_le_sum ?_) ?_
  · intro i hi
    have hf : ¬ Slow m A (r i) := fun h =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have b := mul_le_mul_of_nonneg_left (fast_at_cut ha (hr i) hk hk' hf) (hw i)
    linarith only [b]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => add_nonneg (hw i) (mul_nonneg (hw i) (pow_nonneg (hr i) _))

end
end Foundations.Substitutions.WilsonTick.CloverNative
