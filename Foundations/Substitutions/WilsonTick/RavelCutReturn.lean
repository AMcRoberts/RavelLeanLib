import Foundations.Substitutions.WilsonTick.RavelContinuumCharge
import Foundations.Spectral.UnifiedCarrierGap

/-! # Weighted return from a complete Wilson crossing square

The two outgoing times of the recut are kept together. At each
generation the full variation of the return is at most 3/64 of
the preceding bound, after normalization by the trace weight.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology Foundations.Spectral.UnifiedCarrierGap
noncomputable section

def cutReturn (F : ℝ → ℝ) (r : ℝ) := 2 * F (2*r) - F (3*r)
def localSquare (F : ℝ → ℝ) (r : ℝ) := F r - cutReturn F r

def cutRebuild (D : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k+1 => fun r => D r + cutReturn (cutRebuild D k) r

theorem cut_return_bound {r b : ℝ} (hp : 0 < r) (hi : 3*r ≤ endRadius)
    {F : ℝ → ℝ} (a : |zoomWeight (2*r) * F (2*r)| ≤ b)
    (c : |zoomWeight (3*r) * F (3*r)| ≤ b) :
    |zoomWeight r * cutReturn F r| ≤ 3/64 * b := by
  have lt : 4*r ≤ 1 := by linarith [hi.trans (min_le_right traceRadius (1/4))]
  have inc := twice_weight hp lt
  have inc' := inc.trans (zoomWeight_mono (by positivity) (by linarith : 2*r ≤ 3*r)
    (hi.trans end_small))
  have aux (t : ℝ) (e : 64 * zoomWeight r ≤ zoomWeight t)
      (f : |zoomWeight t * F t| ≤ b) : |zoomWeight r * F t| ≤ b/64 := by
    rw [abs_mul,abs_of_pos (zoomWeight_pos hp (by linarith))]
    rw [abs_mul] at f
    linarith [mul_le_mul_of_nonneg_right (e.trans (le_abs_self _)) (abs_nonneg (F t))]
  rw [cutReturn, mul_sub, mul_left_comm _ 2]
  apply (abs_sub _ _).trans
  rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [aux _ inc a,aux _ inc' c]

def cutError (F : ℝ → ℝ) (k : ℕ) (r : ℝ) :=
  |zoomWeight r * (F r - cutRebuild (localSquare F) k r)|

theorem cut_error_step (F : ℝ → ℝ) (k : ℕ) (r : ℝ) :
    cutError F (k+1) r = |zoomWeight r *
      cutReturn (fun t => F t - cutRebuild (localSquare F) k t) r| := by
  unfold cutError
  rw [cutRebuild]
  congr 2
  unfold localSquare cutReturn
  ring

theorem cut_error_bound {F : ℝ → ℝ} {A : ℝ}
    (cap : ∀ t, 0 < t → t ≤ endRadius → |zoomWeight t * F t| ≤ A)
    (k : ℕ) {r : ℝ} (hp : 0 < r) (fit : 3^k * r ≤ endRadius) :
    cutError F k r ≤ (3/64)^k * A := by
  induction k generalizing r with
  | zero =>
    simp only [pow_zero,one_mul] at fit ⊢
    simpa [cutError,cutRebuild] using cap r hp fit
  | succ k ih =>
    rw [cut_error_step,pow_succ',mul_assoc]
    rw [pow_succ,mul_assoc] at fit
    have fit' := (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ 3*r)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans fit
    exact cut_return_bound hp fit'
      (ih (by positivity) ((mul_le_mul_of_nonneg_left (by linarith : 2*r ≤ 3*r)
        (by positivity : 0 ≤ (3:ℝ)^k)).trans fit)) (ih (by positivity) fit)

def cutWorst (F : ℝ → ℝ) (k : ℕ) :=
  ⨆ r : {r : ℝ // 0 < r ∧ 3^k*r ≤ endRadius}, cutError F k r.val

theorem cut_le_worst {F : ℝ → ℝ} {A : ℝ}
    (cap : ∀ t, 0 < t → t ≤ endRadius → |zoomWeight t * F t| ≤ A) (k : ℕ) {r : ℝ} (h : 0 < r) (f : 3^k*r ≤ endRadius) :
      cutError F k r ≤ cutWorst F k := by
    unfold cutWorst
    exact le_ciSup (f := fun t : {r : ℝ // 0 < r ∧ 3^k*r ≤ endRadius} => cutError F k t.val)
      ⟨(3/64)^k*A,by rintro _ ⟨t,rfl⟩; exact cut_error_bound cap k t.property.1 t.property.2⟩
      ⟨r,h,f⟩

theorem cut_system {F : ℝ → ℝ} {A : ℝ}
    (cap : ∀ t, 0 < t → t ≤ endRadius → |zoomWeight t * F t| ≤ A) :
    BlockedScaleSystem (cutWorst F) 1 1 (3/64) := by
  have ex (k : ℕ) : Nonempty {r : ℝ // 0 < r ∧ 3^k*r ≤ endRadius} :=
    ⟨endRadius/3^k,div_pos end_pos (by positivity), (mul_div_cancel₀ _ (by positivity)).le⟩
  have b := cut_le_worst cap
  refine BlockedScaleSystem.of_one_step ?_ (by norm_num) (by norm_num) ?_
  · intro k
    obtain ⟨r,h,f⟩ := ex k
    exact (abs_nonneg _).trans (b k h f)
  · intro k
    have := ex (k+1)
    unfold cutWorst
    apply ciSup_le
    rintro ⟨r,h,f⟩
    rw [cut_error_step]
    rw [pow_succ,mul_assoc] at f
    have fit := (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ 3*r)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans f
    exact cut_return_bound h fit
      (b k (by positivity) ((mul_le_mul_of_nonneg_left (by linarith : 2*r ≤ 3*r)
        (by positivity : 0 ≤ (3:ℝ)^k)).trans f)) (b k (by positivity) f)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.cut_system
