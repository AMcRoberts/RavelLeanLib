import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordFilter

/-! # Bounded coefficient recovery from positive time averages -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


/-- Only the input averages are read. No point samples are used. -/
def recoverMean (M : ℕ) (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, i => recoverMean M a k i + a i - meanAt M (recoverMean M a k) i

theorem recovery_identity (M : ℕ) (f : ℕ → ℝ) (k i : ℕ) :
    recoverMean M (meanAt M f) k i = f i - remainder M f k i := by
  induction k generalizing i with
  | zero => simp [recoverMean,remainder]
  | succ k ih =>
    rw [recoverMean.eq_2,remainder.eq_2,funext ih,meanAt_sub]
    ring

theorem recovery_stable {M : ℕ} (hM : 0 < M) (a : ℕ → ℝ) (k i : ℕ)
    {B : ℝ} (h : ∀ j ≤ k*M, |a (i+j)| ≤ B) :
    |recoverMean M a k i| ≤ (2^k-1)*B := by
  induction k generalizing i with
  | zero => simp [recoverMean]
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have u (j : ℕ) (hj : j ≤ M) : |recoverMean M a k (i+j)| ≤ (2^k-1)*B := by
      apply ih
      intro l hl
      rw [Nat.add_assoc]
      exact h _ (by omega)
    have t := u 0 (by omega)
    have s := h 0 (by omega)
    simp only [Nat.add_zero] at t s
    rw [recoverMean.eq_2]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t s))
      (meanAt_bound hM _ _ (fun j hj => u j hj.le))).trans_eq ?_)
    ring

theorem recovery_linear (M : ℕ) (a b : ℕ → ℝ) (k i : ℕ) :
    recoverMean M a k i - recoverMean M b k i = recoverMean M (fun j => a j - b j) k i := by
  induction k generalizing i with
  | zero => simp [recoverMean]
  | succ k ih =>
    have eq : recoverMean M (fun j => a j - b j) k =
        fun j => recoverMean M a k j - recoverMean M b k j := (funext ih).symm
    simp only [recoverMean.eq_2,eq,meanAt_sub]
    ring

theorem recovery_error {M : ℕ} (hM : 0 < M) (f a : ℕ → ℝ) (k i : ℕ)
    {B ε : ℝ} (bp : 0 ≤ B)
    (h : ∀ j ≤ k*M, |traceDiff f k (i+j)| ≤ B)
    (err : ∀ j ≤ k*M, |meanAt M f (i+j) - a (i+j)| ≤ ε) :
    |f i - recoverMean M a k i| ≤ (M:ℝ)^k * B + (2^k-1)*ε := by
  have e := recovery_stable hM (fun j => meanAt M f j - a j) k i err
  rw [← recovery_linear,recovery_identity] at e
  have r := remainder_gain hM f k i bp h
  rw [show f i - recoverMean M a k i = remainder M f k i +
    (f i - remainder M f k i - recoverMean M a k i) by ring]
  exact (abs_add_le _ _).trans (add_le_add r e)

theorem scale_balance {D M : ℝ} (dp : 0 < D) (le : M^2 ≤ D)
    (n : ℕ) {A : ℝ} (ap : 0 ≤ A) :
    M^(8*n+2) * (A * D⁻¹^(4*n+2)) ≤ A * D⁻¹ := by
  have h : M^(8*n+2) ≤ D^(4*n+1) := by
    rw [show 8*n+2 = 2*(4*n+1) by omega,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) le _
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ A * D⁻¹^(4*n+2))).trans_eq ?_
  rw [show 4*n+2=(4*n+1)+1 by omega,pow_succ (D⁻¹),inv_pow]
  field_simp

end
end Foundations.Substitutions.WilsonTick.CloverNative
