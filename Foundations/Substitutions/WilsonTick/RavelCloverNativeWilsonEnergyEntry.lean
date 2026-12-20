import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonCrossings

/-! # First entry before projecting away the energy coordinate

The moving threshold partitions the actual energy line. For any fixed
energy, all positive losses occur after a single first entry. Their
sum is exactly the value on entry. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
namespace EnergyEntry
variable {i j k : ℕ} {E : ℝ} {ρ : Measure ℝ}

def ray (E : ℝ) (j : ℕ) := zoomWeight (radius j) * Real.exp (-radius j * E)

theorem bracket (fit : radius j ≤ traceRadius) :
    threshold j ≤ breakEven j ∧ breakEven j ≤ threshold (j+1) := by
  change threshold j ≤ clockPrice j / tick j ∧ clockPrice j / tick j ≤ _
  rw [le_div_iff₀ (tick_pos _),div_le_iff₀ (tick_pos _),tick_eq]
  constructor
  · rw [threshold,← mul_assoc,div_mul_cancel₀ _ (radius_positive _).ne']
    exact clock_lower fit
  rw [threshold,mul_comm (radius j),← mul_assoc,div_mul_cancel₀ _ (radius_positive _).ne']
  exact clock_upper fit

theorem ordered (fit : radius j ≤ traceRadius) (le : j ≤ k) :
    breakEven j ≤ breakEven k := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  have cmp := (threshold_span ((radius_anti (Nat.le_succ j)).trans fit) lt).1
  have nn : (↑(j+1:ℕ):ℝ) ≤ k := by exact_mod_cast lt
  apply (bracket fit).2.trans
  apply le_trans _ (bracket ((radius_anti lt.le).trans fit)).1
  linarith only [cmp,nn]

theorem entry_exists (fit : radius i ≤ traceRadius) (E : ℝ) :
    ∃ k : ℕ, E ≤ breakEven (i+k) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (E/6)
  refine ⟨k,le_trans ?_ (bracket ((radius_anti (Nat.le_add_right i k)).trans fit)).1⟩
  have h := (threshold_span fit (Nat.le_add_right i k)).1
  push_cast at h
  linarith only [hk,h,threshold_positive fit]

open scoped Classical in
def entry (fit : radius i ≤ traceRadius) (E : ℝ) := Nat.find (entry_exists fit E)

theorem entered (fit : radius i ≤ traceRadius) (E : ℝ) (k : ℕ) :
    entry fit E ≤ k ↔ E ≤ breakEven (i+k) := by
  classical
  constructor
  · intro h
    exact (Nat.find_spec (entry_exists fit E)).trans
      (ordered ((radius_anti (Nat.le_add_right i (entry fit E))).trans fit)
        (Nat.add_le_add_left h i))
  exact fun h => Nat.find_min' (entry_exists fit E) h

theorem step (fit : radius j ≤ traceRadius) (E : ℝ) :
    Real.log (ray E j) - Real.log (ray E (j+1)) = (breakEven j-E)*tick j := by
  have u := zoomWeight_pos (radius_positive _) (fit.trans_lt radius_lt)
  have v := zoomWeight_pos (radius_positive (j+1))
    ((radius_anti (Nat.le_succ _)).trans_lt (fit.trans_lt radius_lt))
  rw [ray,ray,Real.log_mul u.ne' (Real.exp_pos _).ne',Real.log_mul v.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,sub_mul,show breakEven j = clockPrice j / tick j from rfl,
    div_mul_cancel₀ _ (tick_pos _).ne']
  unfold clockPrice tick
  ring

theorem falls (fit : radius i ≤ traceRadius) (E : ℝ) (k : ℕ) :
    ray E (i+k+1) ≤ ray E (i+k) ↔ entry fit E ≤ k := by
  have a := (radius_anti (Nat.le_add_right i k)).trans fit
  have b := (radius_anti (Nat.le_succ _)).trans a
  have p {n : ℕ} (h : radius n ≤ traceRadius) : 0 < ray E n :=
    mul_pos (zoomWeight_pos (radius_positive _) (h.trans_lt radius_lt)) (Real.exp_pos _)
  rw [← Real.log_le_log_iff (p b) (p a),← sub_nonneg,step a,entered,
    mul_nonneg_iff_of_pos_right (tick_pos _),sub_nonneg]

def loss (E : ℝ) (n : ℕ) := max 0 (ray E n - ray E (n+1))

/-- The intersection is removed once. The telescoping term is the
part of the same energy ray still present at the terminal cut. -/
theorem losses (fit : radius i ≤ traceRadius) (E : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, loss E (i+k)) =
      ray E (i+entry fit E) - ray E (i+max K (entry fit E)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,ih,loss]
    by_cases le : entry fit E ≤ K
    · rw [max_eq_left le,max_eq_left (le.trans (Nat.le_succ K)),
        max_eq_right (sub_nonneg.mpr ((falls fit E K).mpr le)),show i+K.succ=i+K+1 by omega]
      ring
    have up := le_of_not_ge (mt (falls fit E K).mp le)
    rw [max_eq_right (le_of_not_ge le),max_eq_right (show K.succ ≤ entry fit E from Nat.lt_of_not_ge le),
      max_eq_left (sub_nonpos.mpr up),add_zero]

theorem loss_sum (fit : radius i ≤ traceRadius) (E : ℝ) :
    HasSum (fun k => loss E (i+k)) (ray E (i+entry fit E)) := by
  have sm : Summable (fun k => loss E (i+k)) := by
    apply summable_of_sum_range_le (fun k => le_max_left _ _) (c := ray E (i+entry fit E))
    intro K
    change (∑ k ∈ Finset.range K, loss E (i+k)) ≤ _
    rw [losses fit]
    exact sub_le_self _ (by unfold ray zoomWeight; positivity)
  have far : Tendsto (fun K => i+max K (entry fit E)) atTop atTop :=
    tendsto_atTop_mono (fun K => (le_max_left K _).trans (Nat.le_add_left _ _)) tendsto_id
  have small := radius_small.comp far
  have right := Real.continuous_exp.continuousAt.tendsto.comp (small.neg.mul_const E)
  have z := (weight_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨small,Eventually.of_forall fun _ => radius_positive _⟩)).mul right
  rw [zero_mul] at z
  have lim := z.const_sub (ray E (i+entry fit E))
  rw [sub_zero] at lim
  have eq := tendsto_nhds_unique sm.hasSum.tendsto_sum_nat
    (lim.congr fun K => (losses fit E K).symm)
  rw [← eq]
  exact sm.hasSum

end EnergyEntry
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
