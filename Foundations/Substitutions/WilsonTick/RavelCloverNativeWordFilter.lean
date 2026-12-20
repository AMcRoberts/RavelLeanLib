import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordAxisBound

/-! # Stable recovery from the actual time block averages -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


def meanAt (M : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ Finset.range M, f (i+j))/(M:ℝ)

def remainder (M : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | k+1, i => remainder M f k i - meanAt M (remainder M f k) i

theorem meanAt_bound {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) (i : ℕ)
    {B : ℝ} (h : ∀ j < M, |f (i+j)| ≤ B) :
    |meanAt M f i| ≤ B := by
  unfold meanAt
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < M)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < M)).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.range M) (fun j hj => h j (Finset.mem_range.mp hj))).trans_eq
    (by simp [mul_comm])

theorem meanAt_sub (M : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    meanAt M (fun j => f j - g j) i = meanAt M f i - meanAt M g i := by
  simp only [meanAt,Finset.sum_sub_distrib,sub_div]

theorem meanAt_defect {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) (i : ℕ) :
    f i - meanAt M f i = meanAt M (fun j => f i - f j) i := by
  rw [meanAt_sub M (fun _ => f i) f]
  have e : meanAt M (fun _ => f i) i = f i := by
    simp only [meanAt,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [e]

theorem meanAt_gain {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) (i : ℕ)
    {B : ℝ} (bp : 0 ≤ B) (h : ∀ j < M, |f (i+j) - f (i+j+1)| ≤ B) :
    |f i - meanAt M f i| ≤ M * B := by
  rw [meanAt_defect hM]
  apply meanAt_bound hM
  intro j hj
  have eq := Finset.sum_range_sub' (fun a => f (i+a)) j
  simp only [Nat.add_zero,← Nat.add_assoc] at eq
  rw [← eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.range j) (fun a ha =>
    h a ((Finset.mem_range.mp ha).trans hj))).trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) bp

theorem remainder_diff (M : ℕ) (f : ℕ → ℝ) (k i : ℕ) :
    remainder M f k i - remainder M f k (i+1) = remainder M (traceDiff f 1) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [remainder.eq_2]
    have e : meanAt M (remainder M f k) i - meanAt M (remainder M f k) (i+1) =
        meanAt M (remainder M (traceDiff f 1) k) i := by
      unfold meanAt
      rw [← sub_div,← Finset.sum_sub_distrib]
      apply congrArg (· / (M:ℝ))
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show i+1+a=i+a+1 by omega,ih]
    linarith only [e,ih i]

theorem remainder_gain {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) (k i : ℕ)
    {B : ℝ} (bp : 0 ≤ B)
    (h : ∀ j ≤ k*M, |traceDiff f k (i+j)| ≤ B) :
    |remainder M f k i| ≤ (M:ℝ)^k * B := by
  induction k generalizing f i with
  | zero => simpa [remainder,traceDiff] using h 0 (by omega)
  | succ k ih =>
    rw [remainder.eq_2,pow_succ',mul_assoc]
    apply meanAt_gain hM _ _ (by positivity)
    intro j hj
    rw [remainder_diff]
    apply ih
    intro a ha
    have e (k j) : traceDiff (traceDiff f 1) k j = traceDiff f (k+1) j := by
      induction k generalizing j with
      | zero => rfl
      | succ k rec => rw [traceDiff.eq_2,rec,rec,traceDiff.eq_2 (k := k+1)]
    rw [e,Nat.add_assoc]
    exact h (j+a) (by rw [Nat.succ_mul]; omega)

end
end Foundations.Substitutions.WilsonTick.CloverNative
