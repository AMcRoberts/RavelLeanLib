import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPayment

/-! # Local mass accounting for the entire cancellation window -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

variable {d : ℝ}

theorem ramp_height (hd : 0 ≤ d) (k : ℕ) (x : ℝ) :
    difference (ramp k) d (k+2) x ≤ ((k+1).factorial:ℝ)*d^(k+1) := by
  induction k generalizing x with
  | zero =>
    simp only [difference,ramp,Nat.zero_add,pow_one,Nat.factorial_one,Nat.cast_one,one_mul]
    simp only [max_def]; split_ifs <;> linarith
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega,ramp_repeat k (k+2) hd]
    have c := diff_cont (show Continuous (ramp k) by unfold ramp; fun_prop) d (k+2)
    have a : Continuous (fun v => difference (ramp k) d (k+2) (x+v)) :=
      c.comp (continuous_const.add continuous_id')
    have q := intervalIntegral.integral_mono_on (μ := volume) hd (a.intervalIntegrable 0 d)
      intervalIntegrable_const (fun v _ => ih (x+v))
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at q
    refine (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (k:ℝ)+2)).trans_eq ?_
    rw [Nat.factorial_succ (k+1),Nat.cast_mul,pow_succ d (k+1)]
    push_cast
    ring

theorem placed_height (hd : 0 ≤ d) (t u : ℝ) :
    placedKernel d t u ≤ Real.exp (-u)*d^7 := by
  rw [placedKernel,placedKernel_formula]
  refine (mul_le_mul_of_nonneg_left (ramp_height hd 6 (t-u)) (by positivity)).trans_eq ?_
  norm_num [Nat.factorial]
  ring

def localError (X Y : ℝ → ℝ) (t d : ℝ) :=
  ∫ u in Ioo t (t+8*d), |critical X u-critical Y u|

theorem local_cost {X Y : ℝ → ℝ} (x : Integrable (sheet X) future) (y : Integrable (sheet Y) future)
    (ix : Integrable (critical X) timeLaw) (iy : Integrable (critical Y) timeLaw)
    (ht : 0 < t) (hd : 0 < d) (fit : t+8*d ≤ traceRadius) :
    t^7 * |difference (inserted X) d 8 t - difference (inserted Y) d 8 t| ≤
      Real.exp (-t)*d^7 * localError X Y t d := by
  let W := Ioo t (t+8*d)
  let F := fun u => placedKernel d t u * X u - placedKernel d t u * Y u
  obtain ⟨a,b⟩ := placed_integral x ht.le hd.le
  obtain ⟨c,e⟩ := placed_integral y ht.le hd.le
  have w : W ⊆ Ioc 0 traceRadius := fun u h => ⟨ht.trans h.1,h.2.le.trans fit⟩
  have w' : W ⊆ Ioi 0 := fun u h => ht.trans h.1
  have m : IntegrableOn F W := (show IntegrableOn F (Ioi 0) volume from a.sub c).mono_set w'
  have eq : (∫ u, F u ∂future) = ∫ u in W, F u := by
    have ident : F = W.indicator F := by
      funext u
      by_cases h : u ∈ W
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h]
      simp only [W,mem_Ioo,not_and_or,not_lt] at h
      simp [F,placedKernel_zero hd.le h]
    calc
      _ = ∫ u in Ioi (0:ℝ), W.indicator F u := congrArg (fun f : ℝ → ℝ => ∫ u, f u ∂future) ident
      _ = _ := by rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right w']
  have q : IntegrableOn (fun u => |critical X u-critical Y u|) W :=
    (show IntegrableOn (fun u => |critical X u-critical Y u|) (Ioc 0 traceRadius) volume from (ix.sub iy).abs).mono_set w
  rw [← b,← e,← integral_sub a c]
  change t^7 * |∫ u, F u ∂future| ≤ _
  rw [eq,← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg ht.le 7)).trans
  rw [localError,← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on (m.norm.const_mul _) (q.const_mul _) measurableSet_Ioo
  intro u hu
  have up := ht.trans hu.1
  have pr := (placed_height hd.le t u).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu.1.le)) (by positivity))
  simp only [F,critical,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (placedKernel_nonnegative hd.le t u),
    abs_of_pos (pow_pos up 7)]
  rw [← mul_assoc,← mul_assoc,mul_comm (t^7)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul pr (pow_le_pow_left₀ ht.le hu.1.le 7)
    (by positivity) (by positivity)) (abs_nonneg _)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.local_cost
