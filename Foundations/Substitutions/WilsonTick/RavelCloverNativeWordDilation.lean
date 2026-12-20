import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordMidpoint

/-! # Transporting signed differences through an entire mixed Wilson cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


abbrev HalfRead (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  halfField g slope N p → ℝ

theorem pairing_diff_left {X Y Z : HalfRead g slope N p}
    (cx : Continuous X) (cy : Continuous Y) (cz : Continuous Z) :
    pairing g slope N p (X-Y) Z = pairing g slope N p X Z - pairing g slope N p Y Z := by
  have := law_prob g slope N p
  unfold pairing reflForm
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub (reflForm_integrable _ cx cz) (reflForm_integrable _ cy cz)

theorem pairing_diff_right {X Y Z : HalfRead g slope N p}
    (cx : Continuous X) (cy : Continuous Y) (cz : Continuous Z) :
    pairing g slope N p X (Y-Z) = pairing g slope N p X Y - pairing g slope N p X Z := by
  have := law_prob g slope N p
  unfold pairing reflForm
  simp only [Pi.sub_apply,mul_sub]
  exact integral_sub (reflForm_integrable _ cx cy) (reflForm_integrable _ cx cz)

theorem cut_differences {X Y : ℕ → HalfRead g slope N p}
    (cx : ∀ i, Continuous (X i)) (cy : ∀ i, Continuous (Y i))
    {f : ℕ → ℝ} (k l a b : ℕ)
    (e : ∀ i j, a ≤ i → i ≤ a+k → b ≤ j → j ≤ b+l →
      pairing g slope N p (X i) (Y j) = f (i+j)) :
    pairing g slope N p (traceDiff X k a) (traceDiff Y l b) =
      traceDiff f (k+l) (a+b) := by
  induction k generalizing a with
  | zero =>
    rw [zero_add]
    induction l generalizing b with
    | zero => exact e a b le_rfl le_rfl le_rfl le_rfl
    | succ l ih =>
      rw [traceDiff.eq_2,pairing_diff_right (diff_continuous cx 0 a) (diff_continuous cy l b)
        (diff_continuous cy l (b+1)),ih b (fun i j u v w z => e i j u v w (by omega)),
        ih (b+1) (fun i j u v w z => e i j u v (by omega) (by omega)),
        traceDiff.eq_2,Nat.add_assoc]
  | succ k ih =>
    rw [traceDiff.eq_2,pairing_diff_left (diff_continuous cx k a)
      (diff_continuous cx k (a+1)) (diff_continuous cy l b),
      ih a (fun i j u v w z => e i j u (by omega) w z),
      ih (a+1) (fun i j u v w z => e i j (by omega) (by omega) w z),
      show k+1+l=k+l+1 by omega,traceDiff.eq_2,show a+1+b=a+b+1 by omega]

def cross (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n)
    (y : Sites g slope N p b) (j : ℕ) :=
  (moment g slope N p (join (advance x j) y)).re -
    (moment g slope N p x).re * (moment g slope N p y).re

def movingHalf (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n)
    (i : ℕ) := centeredHalf g slope N p (advance x i)

theorem moving_cont (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n)
    (i : ℕ) : Continuous (movingHalf g slope N p x i) := centeredHalf_cont _ _ _ _ _

theorem moving_entry (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b} {m t : ℕ}
    (rx : Room g slope N p x m) (ry : Room g slope N p y t)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ t) :
    pairing g slope N p (movingHalf g slope N p x i) (movingHalf g slope N p y j) =
      cross g slope N p x y (i+j) := by
  unfold movingHalf cross
  rw [link_center hz (rx.fits hi) (ry.fits hj),moment_shift hz x i,moment_shift hz y j,
    ← recut x y i j,moment_shift hz]

theorem mixed_difference (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b} {m t : ℕ}
    (rx : Room g slope N p x m) (ry : Room g slope N p y t)
    {k l i j : ℕ} (hi : i+k ≤ m) (hj : j+l ≤ t) :
    pairing g slope N p (traceDiff (movingHalf g slope N p x) k i)
      (traceDiff (movingHalf g slope N p y) l j) =
      traceDiff (cross g slope N p x y) (k+l) (i+j) :=
  cut_differences (moving_cont _ _ _ _ _) (moving_cont _ _ _ _ _) _ _ _ _
    fun _ _ _ u _ v => moving_entry hz rx ry (u.trans hi) (v.trans hj)

end
end Foundations.Substitutions.WilsonTick.CloverNative
