import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonUniform

/-! # Difference control at every integer stride -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace Recut

def stride (f : ℕ → ℝ) (a : ℕ) : ℕ → ℕ → ℝ
  | 0,i => f i
  | k+1,i => stride f a k i - stride f a k (i+a)

theorem stride_as_sum (f : ℕ → ℝ) (a k i : ℕ) :
    stride f a (k+1) i =
      ∑ j ∈ Finset.range a, stride (traceDiff f 1) a k (i+j) := by
  have one (k i : ℕ) : stride (traceDiff f 1) a k i =
      stride f a k i - stride f a k (i+1) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      simp only [stride.eq_2,ih,show i+a+1=i+1+a by omega]
      ring
  rw [stride.eq_2]
  simp_rw [one]
  simpa only [Nat.add_zero,← Nat.add_assoc] using
    (Finset.sum_range_sub' (fun j => stride f a k (i+j)) a).symm

theorem stride_bound {f : ℕ → ℝ} (a k i : ℕ) {B : ℝ}
    (h : ∀ j ≤ k*a, |traceDiff f k (i+j)| ≤ B) :
    |stride f a k i| ≤ (a:ℝ)^k * B := by
  induction k generalizing f i with
  | zero => simpa [traceDiff,stride] using h 0 (by omega)
  | succ k ih =>
    rw [stride_as_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _j ∈ Finset.range a, (a:ℝ)^k * B)
      (Finset.sum_le_sum fun j hj => ?_) ?_
    · apply ih
      intro l hl
      have e (b t : ℕ) : traceDiff (traceDiff f 1) b t = traceDiff f (b+1) t := by
        induction b generalizing t with
        | zero => rfl
        | succ b rec => rw [traceDiff.eq_2,rec,rec,traceDiff.eq_2 (k := b+1)]
      rw [e,Nat.add_assoc]
      exact h _ (by rw [Nat.succ_mul]; have := Finset.mem_range.mp hj; omega)
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ',mul_assoc]

theorem stride_five (f : ℕ → ℝ) (a : ℕ) :
    stride f a 5 0 = f 0 - 5*f a + 10*f (2*a) - 10*f (3*a) + 5*f (4*a) - f (5*a) := by
  simp only [stride,Nat.zero_add,two_mul,show 3*a=a+a+a by omega,
    show 4*a=a+a+a+a by omega,show 5*a=a+a+a+a+a by omega]
  ring

theorem stride_large {f : ℕ → ℝ} {B : ℝ} {M : ℕ} (bp : 0 ≤ B) (large : 0 < f 0)
    (h : ∀ j ≤ 5*M, |traceDiff f 5 j| ≤ B)
    (low : (M:ℝ)^5 * B ≤ f 0 / 2) {a : ℕ} (ha : a ≤ M) :
    ∃ j ∈ Finset.Icc 1 5, f 0 / 64 < |f (j*a)| := by
  have e := (stride_bound (f := f) a 5 0 (B := B) (by
    intro j hj
    rw [zero_add]
    exact h j (by omega))).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg a)
        (Nat.cast_le.mpr ha) 5) bp).trans low)
  rw [stride_five] at e
  by_contra! all
  have t (j) (lo : 1 ≤ j) (hi : j ≤ 5) := abs_le.mp (all j (Finset.mem_Icc.mpr ⟨lo,hi⟩))
  have u := t 1 (by omega) (by omega)
  rw [one_mul] at u
  linarith only [(abs_le.mp e).2,large,u,t 2 (by omega) (by omega),t 3 (by omega) (by omega),
    t 4 (by omega) (by omega),t 5 (by omega) (by omega)]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
