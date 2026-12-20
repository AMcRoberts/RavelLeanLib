import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordHankel

/-! # A two-sided difference estimate including growing transfer roots -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


theorem root_gain {r : ℝ} (hr : 0 ≤ r) (L : ℕ) :
    (r ≤ 1 → (L:ℝ) * |1-r| * r^L ≤ 1) ∧
    (1 ≤ r → (L:ℝ) * |1-r| * r^L ≤ r^(2*L)) := by
  constructor
  · intro le
    have a : (L:ℝ) * r^L ≤ ∑ i ∈ Finset.range L, r^i := by
      simpa using (Finset.sum_le_sum (s := Finset.range L) (f := fun _ => r^L)
        (g := fun i => r^i) (fun i h =>
          pow_le_pow_of_le_one hr le (Finset.mem_range.mp h).le))
    rw [abs_of_nonneg (sub_nonneg.mpr le),mul_right_comm]
    refine (mul_le_mul_of_nonneg_right a (sub_nonneg.mpr le)).trans ?_
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hr _)
  · intro le
    have a : (L:ℝ) ≤ ∑ i ∈ Finset.range L, r^i := by
      simpa using (Finset.sum_le_sum (s := Finset.range L) (f := fun _ => (1:ℝ))
        (g := fun i => r^i) (fun i _ => one_le_pow₀ le))
    rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a
      (sub_nonneg.mpr le)) (pow_nonneg hr _)).trans ?_
    rw [geom_sum_mul,two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (pow_nonneg hr _)

theorem root_gain_iterated {r : ℝ} (hr : 0 ≤ r) {L a k : ℕ} (ha : L*k ≤ a) :
    (L:ℝ)^k * (r^a * |1-r|^k) ≤ r^(a-L*k) + r^(a+L*k) := by
  have eq : (L:ℝ)^k * (r^a * |1-r|^k) = ((L:ℝ)*|1-r| * r^L)^k * r^(a-L*k) := by
    rw [mul_pow,mul_pow,← pow_mul, mul_assoc _ (r^(L*k)),← pow_add,
      Nat.add_sub_of_le ha]
    ring
  rw [eq]
  rcases le_total r 1 with low|high
  · exact (mul_le_of_le_one_left (pow_nonneg hr _) (pow_le_one₀ (by positivity)
      ((root_gain hr L).1 low))).trans (le_add_of_nonneg_right (by positivity))
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((root_gain hr L).2 high) k) (pow_nonneg hr _)).trans ?_
    rw [← pow_mul,← pow_add,show 2*L*k+(a-L*k)=a+L*k by rw [mul_assoc]; omega]
    exact le_add_of_nonneg_left (by positivity)

theorem spectral_diff {d : ℕ} {f : ℕ → ℝ} (w r : Fin d → ℝ) (k a : ℕ)
    (eq : ∀ j, a ≤ j → j ≤ a+k → f j = ∑ i, w i * r i^j) :
    traceDiff f k a = ∑ i, w i * r i^a * (1-r i)^k := by
  induction k generalizing a with
  | zero => simpa only [traceDiff,pow_zero,mul_one] using eq a le_rfl le_rfl
  | succ k ih =>
    rw [traceDiff.eq_2,ih a (fun j l h => eq j l (by omega)),
      ih (a+1) (fun j l h => eq j (by omega) (by omega)),← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ,pow_succ]
    ring

theorem spectral_gain {d L a k : ℕ} (hL : 1 ≤ L) (ha : L*k < a)
    {f : ℕ → ℝ} {w r : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (eq : ∀ j, a-L*k ≤ j → j ≤ a+L*k → f j = ∑ i, w i * r i^j) :
    (L:ℝ)^k * |traceDiff f k a| ≤ f (a-L*k) + f (a+L*k) := by
  have kp := Nat.le_mul_of_pos_left k hL
  rw [spectral_diff w r k a (fun j l h => eq j (by omega) (by omega)),
    eq _ le_rfl (by omega),eq _ (by omega) le_rfl,← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity :
    (0:ℝ) ≤ (L:ℝ)^k)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg (hw i) (pow_nonneg (hr i) _)),abs_pow]
  have b := mul_le_mul_of_nonneg_left (root_gain_iterated (hr i) ha.le) (hw i)
  linarith only [b]

end
end Foundations.Substitutions.WilsonTick.CloverNative
