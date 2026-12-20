import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVAveraged

/-! # Exact difference of consecutive truncated powers at a common cut -/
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

def ramp (k : ℕ) (t : ℝ) := max (-t) 0 ^ (k+1)
variable {d : ℝ}

theorem ramp_integral (k : ℕ) (a b : ℝ) (ab : a ≤ b) :
    ((k:ℝ)+2) * (∫ u in a..b, max u 0 ^ (k+1)) =
      max b 0 ^ (k+2) - max a 0 ^ (k+2) := by
  have z (x y : ℝ) (xy : x ≤ y) (yl : y ≤ 0) :
      (∫ u in x..y, max u 0 ^ (k+1)) = 0 := by
    rw [intervalIntegral.integral_of_le xy]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [max_eq_right (hu.2.trans yl),zero_pow (by omega)]
  have p (x y : ℝ) (xy : x ≤ y) (xl : 0 ≤ x) :
      ((k:ℝ)+2) * (∫ u in x..y, max u 0 ^ (k+1)) =
        y^(k+2)-x^(k+2) := by
    have e : (∫ u in x..y, max u 0 ^ (k+1)) = ∫ u in x..y, u^(k+1) := by
      rw [intervalIntegral.integral_of_le xy,intervalIntegral.integral_of_le xy]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [max_eq_left (xl.trans hu.1.le)]
    rw [e,integral_pow]
    push_cast
    rw [show (k:ℝ)+1+1=k+2 by ring,mul_div_cancel₀ _ (by positivity)]
  rcases le_total 0 a with ha|ha
  · rw [max_eq_left ha,max_eq_left (ha.trans ab)]
    exact p a b ab ha
  rcases le_total b 0 with hb|hb
  · rw [z a b ab hb,max_eq_right hb,max_eq_right ha,sub_self,mul_zero]
  have c : Continuous (fun u : ℝ => max u 0 ^ (k+1)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable a 0)
    (c.intervalIntegrable 0 b),z a 0 ha le_rfl,zero_add,max_eq_right ha,max_eq_left hb]
  exact p 0 b hb le_rfl

theorem ramp_step (k : ℕ) (hd : 0 ≤ d) (t : ℝ) :
    ramp (k+1) t - ramp (k+1) (t+d) =
      ((k:ℝ)+2) * (∫ v in (0:ℝ)..d, ramp k (t+v)) := by
  unfold ramp
  simp_rw [show ∀ v : ℝ, -(t+v) = -t-v by intro; ring]
  rw [intervalIntegral.integral_comp_sub_left (fun u => max u 0 ^ (k+1)),sub_zero,
    ramp_integral k _ _ (sub_le_self _ hd)]

theorem diff_cont {f : ℝ → ℝ} (c : Continuous f) (d : ℝ) (j : ℕ) :
    Continuous (difference f d j) := by
  induction j with
  | zero => exact c
  | succ j ih =>
    rw [difference]
    exact ih.sub (ih.comp (continuous_id'.add continuous_const))

theorem ramp_repeat (k j : ℕ) (hd : 0 ≤ d) (t : ℝ) :
    difference (ramp (k+1)) d (j+1) t =
      ((k:ℝ)+2) * (∫ v in (0:ℝ)..d, difference (ramp k) d j (t+v)) := by
  induction j generalizing t with
  | zero => exact ramp_step k hd t
  | succ j ih =>
    have c := diff_cont (show Continuous (ramp k) by unfold ramp; fun_prop) d j
    have w (x : ℝ) : Continuous (fun v => difference (ramp k) d j (x+v)) :=
      c.comp (continuous_const.add continuous_id')
    conv_lhs => rw [difference]; dsimp only
    rw [ih,ih,← mul_sub,← intervalIntegral.integral_sub
      ((w t).intervalIntegrable _ _) ((w (t+d)).intervalIntegrable _ _)]
    simp only [difference,add_right_comm t d]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
