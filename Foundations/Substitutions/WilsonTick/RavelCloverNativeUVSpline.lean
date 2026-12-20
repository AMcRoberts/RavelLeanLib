import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVBlockLimit

/-! # The full signed stencil is positive and has no exterior term -/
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

theorem ramp_support (hd : 0 ≤ d) (k : ℕ) (x : ℝ) :
    0 ≤ difference (ramp k) d (k+2) x ∧
    (x+((k:ℝ)+2)*d ≤ 0 ∨ 0 ≤ x → difference (ramp k) d (k+2) x = 0) := by
  induction k generalizing x with
  | zero =>
    simp only [difference,ramp,pow_one,Nat.cast_zero,zero_add]
    constructor
    · simp only [max_def]; split_ifs <;> linarith
    rintro (h|h) <;> simp only [max_def] <;> split_ifs <;> linarith
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega,ramp_repeat k (k+2) hd]
    constructor
    · exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg hd (fun v _ => (ih _).1))
    intro h
    rw [intervalIntegral.integral_of_le hd]
    suffices (∫ v in Ioc (0:ℝ) d, difference (ramp k) d (k+2) (x+v)) = 0 by rw [this,mul_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    apply (ih _).2
    rcases h with a|b
    · left
      push_cast at a
      linarith only [a,hv.2]
    exact Or.inr (add_nonneg b hv.1.le)

def placedKernel (d t u : ℝ) :=
  difference (fun x => stencil x u) d 8 t

theorem placedKernel_formula (d t u : ℝ) (j : ℕ) :
    difference (fun x => stencil x u) d j t =
      Real.exp (-u)/5040 * difference (ramp 6) d j (t-u) := by
  induction j generalizing t with
  | zero =>
    simp only [difference,ramp,stencil,neg_sub]
    norm_num
    ring
  | succ j ih =>
    simp only [difference,ih,show t+d-u=t-u+d by ring,mul_sub]

theorem placedKernel_nonnegative (hd : 0 ≤ d) (t u : ℝ) : 0 ≤ placedKernel d t u := by
  rw [placedKernel,placedKernel_formula]
  exact mul_nonneg (by positivity) (ramp_support hd 6 (t-u)).1

theorem placedKernel_zero (hd : 0 ≤ d) {u : ℝ} (outside : u ≤ t ∨ t+8*d ≤ u) :
    placedKernel d t u = 0 := by
  rw [placedKernel,placedKernel_formula,(ramp_support hd 6 (t-u)).2,mul_zero]
  push_cast
  rcases outside with a|a
  · exact Or.inr (sub_nonneg.mpr a)
  left
  linarith

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.placedKernel_zero
