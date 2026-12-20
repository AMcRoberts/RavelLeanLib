import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordCompression

/-! # A logarithmic number of source readings controls the full middle interval -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


open scoped InnerProductSpace
variable {d m J : ℕ}

theorem weighted_error {B : ℝ} {r w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) (first : (∑ i, w i) ≤ B) (last : (∑ i, w i * r i^(8*m)) ≤ B)
    {u : EuclideanSpace ℝ (Fin d)} (un : ‖u‖^2 ≤ B) :
    (∑ i, |u i * Real.sqrt (w i)| * (1 + r i^(4*m))) ≤ 2*B := by
  have us : ∑ i, u i^2 ≤ B := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply] at un
    simpa only [Real.inner_apply,sq] using un
  have point (i : Fin d) :
      |u i * Real.sqrt (w i)| * (1 + r i^(4*m)) ≤
        (u i^2 + (w i + w i*r i^(8*m))/2) := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have a := sq_nonneg (|u i| - Real.sqrt (w i))
    have b := sq_nonneg (|u i| - Real.sqrt (w i) * r i^(4*m))
    rw [sub_sq,sq_abs,Real.sq_sqrt (hw i)] at a
    rw [sub_sq,sq_abs,mul_pow,Real.sq_sqrt (hw i),← pow_mul,
      show 4*m*2 = 8*m by omega] at b
    linarith
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  linarith

theorem exponential_prediction (r c : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i)
    {f : ℕ → ℝ} (e : ∀ k, k ≤ m → f k = ∑ i, c i * r i^(2*m+k))
    (hJ : J ≤ m+1) {k : ℕ} (hk : k ≤ m) :
    2^J * |f k - predict J f k| ≤ ∑ i, |c i| * (1 + r i^(4*m)) := by
  let a := fun i j => (c i * r i^(2*m)) * r i^j
  have eq (j) (hj : j ≤ m) : f j = ∑ i, a i j := by
    rw [e _ hj]
    simp only [a,pow_add,mul_assoc]
  rw [predict_congr J (f := f) (g := fun j => ∑ i, a i j)
    (fun i hi => eq i (by omega)),eq k hk,predict_sum,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity :
    (0:ℝ) ≤ 2^J)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (predict_power (r i) (hr i) J k (c i * r i^(2*m))).trans ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg (hr i) _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (two_ends (hr i) hk) (abs_nonneg _)

def depth (C : ℝ) (N n : ℕ) := Nat.clog 2 ⌈spreadCap C N n⌉₊

theorem depth_pays (C : ℝ) (N n : ℕ) :
    spreadCap C N n ≤ (2:ℝ)^depth C N n := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈spreadCap C N n⌉₊

theorem source_mono {C : ℝ} (hc : 1 ≤ C) {N b n : ℕ} (le : b ≤ n) :
    sourceCap C N b ≤ sourceCap C N n := by
  have hd : 1 ≤ (N:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hd)) le

end
end Foundations.Substitutions.WilsonTick.CloverNative
