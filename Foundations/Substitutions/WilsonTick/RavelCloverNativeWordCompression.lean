import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordTransport

/-! # Forward differences on a translated word and their two endpoint estimate -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


def forward (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i

/-- Extrapolation from the first J values by repeated discrete integration. -/
def predict : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, _ => 0
  | J+1, f, k => f 0 + ∑ i ∈ Finset.range k, predict J (forward f) i

theorem predict_congr (J : ℕ) {f g : ℕ → ℝ} (eq : ∀ i < J, f i = g i) (k : ℕ) :
    predict J f k = predict J g k := by
  induction J generalizing f g k with
  | zero => rfl
  | succ J ih =>
    rw [predict,predict,eq 0 (by omega)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
      ih (fun j hj => by unfold forward; rw [eq (j+1) (by omega),eq j (by omega)]) i)

theorem predict_sum {d : ℕ} (f : Fin d → ℕ → ℝ) (J k : ℕ) :
    predict J (fun i => ∑ a, f a i) k = ∑ a, predict J (f a) k := by
  induction J generalizing f k with
  | zero => simp [predict]
  | succ J ih =>
    have eq : forward (fun i => ∑ a, f a i) = fun i => ∑ a, forward (f a) i := by
      funext i
      simp only [forward,Finset.sum_sub_distrib]
    rw [predict,eq]
    simp_rw [ih (fun a => forward (f a))]
    rw [Finset.sum_comm (s := Finset.range k)]
    simp only [predict,Finset.sum_add_distrib]

theorem predict_power (r : ℝ) (hr : 0 ≤ r) (J k : ℕ) (c : ℝ) :
    2^J * |c * r^k - predict J (fun i => c * r^i) k| ≤ |c| * (1+2*|r-1|)^k := by
  induction k generalizing J c with
  | zero =>
    cases J <;> simp [predict]
  | succ k ih =>
    cases J with
    | zero =>
      simp only [predict,pow_zero,one_mul,sub_zero,abs_mul,abs_pow,abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr
        (by linarith [le_abs_self (r-1),abs_nonneg (r-1)]) _) (abs_nonneg _)
    | succ J =>
      let f := fun i : ℕ => c * r^i
      let b := c * (r-1)
      have e : forward f = fun i => b * r^i := by
        funext i
        unfold forward f b
        rw [pow_succ]
        ring
      have split : c*r^(k+1) - predict (J+1) f (k+1) =
          (c*r^k - predict (J+1) f k) + (b*r^k - predict J (fun i => b*r^i) k) := by
        rw [predict,predict,Finset.sum_range_succ,e,pow_succ]
        unfold b
        ring
      change 2^(J+1) * |c*r^(k+1) - predict (J+1) f (k+1)| ≤ _
      rw [split]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : (0:ℝ) ≤ 2^(J+1))).trans ?_
      have h := ih J b
      have h' := ih (J+1) c
      change 2^(J+1) * |c*r^k - predict (J+1) f k| ≤ _ at h'
      rw [show |b| = |c| * |r-1| from abs_mul _ _] at h
      rw [mul_add, pow_succ (1+2*|r-1|)]
      linear_combination h' + 2*h

theorem two_ends {r : ℝ} (hr : 0 ≤ r) {m k : ℕ} (le : k ≤ m) :
    r^(2*m) * (1+2*|r-1|)^k ≤ 1 + r^(4*m) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by linarith [abs_nonneg (r-1)] : 1 ≤ 1+2*|r-1|) le) (pow_nonneg hr (2*m))).trans ?_
  rw [pow_mul,← mul_pow,pow_mul]
  rcases le_total r 1 with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have a : r^2 * (1+2* -(r-1)) ≤ 1 := by
      linarith [mul_nonneg (sq_nonneg (r-1)) (by linarith : 0 ≤ 2*r+1)]
    exact (pow_le_one₀ (mul_nonneg (sq_nonneg _) (by linarith)) a).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have a : r^2 * (1+2*(r-1)) ≤ r^4 := by
      linarith [mul_nonneg (sq_nonneg (r-1)) (sq_nonneg r)]
    exact (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (by linarith)) a _).trans
      (le_add_of_nonneg_left zero_le_one)

end
end Foundations.Substitutions.WilsonTick.CloverNative
