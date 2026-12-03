import Foundations.Substitutions.Model.SourceMassBudget
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometric decay from a zero-residual dwell trial

`dyadic_survival_bound` halves the surviving mass every `2T` steps. The same
hypotheses give geometric decay at rate `1 - 1/T` per step:
`surviving K k ≤ T (1 - 1/T)^k`. For a family of sources this shortens the
depth needed to push the total escaping mass below a threshold.
-/

namespace PisotSpec.SourceMassBudget

open Foundations.Substitutions.Dynamics.SurvivalMass
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] (K : Kernel V Unit E)

/-- A zero-residual trial is at least one everywhere and contracts by `1 - 1/T` under transfer. -/
theorem trial_contracts (f : V → ℝ) (hf : ∀ s, 0 ≤ f s) {T : ℝ} (cap : ∀ s, f s ≤ T)
    (exactDrift : residual K f = 0) (s : V) :
    1 ≤ f s ∧ K.transfer () f s ≤ (1 - 1 / T) * f s := by
  let _ : Nonempty V := ⟨s⟩
  have drift := le_peak (fun t => 1 + K.transfer () f t - f t) s
  change 1 + K.transfer () f s - f s ≤ residual K f at drift
  rw [exactDrift] at drift
  have tn := K.transfer_nonneg () hf s
  have one : 1 ≤ f s := by linarith
  have hT : 0 < T := lt_of_lt_of_le one_pos (one.trans (cap s))
  refine ⟨one, ?_⟩
  have : f s / T ≤ 1 := (div_le_one hT).mpr (cap s)
  have e : (1 - 1 / T) * f s = f s - f s / T := by ring
  rw [e]; linarith

/-- **Geometric survival bound.** With a zero-residual trial `0 ≤ f ≤ T` (`1 ≤ T`),
`surviving K k ≤ T (1 - 1/T)^k`. -/
theorem geometric_survival_bound (f : V → ℝ) (hf : ∀ s, 0 ≤ f s) {T : ℝ} (hT : 1 ≤ T)
    (cap : ∀ s, f s ≤ T) (exactDrift : residual K f = 0) (k : ℕ) :
    surviving K k ≤ T * (1 - 1 / T) ^ k := by
  have q0 : 0 ≤ 1 - 1 / T := by
    rw [sub_nonneg, div_le_one (lt_of_lt_of_le one_pos hT)]; exact hT
  have pointwise : ∀ j s, K.survival () j s ≤ (1 - 1 / T) ^ j * f s := by
    intro j
    induction j with
    | zero => intro s; change (1 : ℝ) ≤ _; simpa using (trial_contracts K f hf cap exactDrift s).1
    | succ j ih =>
      intro s
      change K.transfer () (K.survival () j) s ≤ _
      calc K.transfer () (K.survival () j) s
          ≤ K.transfer () (fun t => (1 - 1 / T) ^ j * f t) s := K.transfer_mono () ih s
        _ = (1 - 1 / T) ^ j * K.transfer () f s := K.transfer_mul_const () _ f s
        _ ≤ (1 - 1 / T) ^ j * ((1 - 1 / T) * f s) :=
            mul_le_mul_of_nonneg_left (trial_contracts K f hf cap exactDrift s).2 (pow_nonneg q0 j)
        _ = (1 - 1 / T) ^ (j + 1) * f s := by ring
  apply peak_le (mul_nonneg (by linarith) (pow_nonneg q0 k))
  intro s
  calc K.survival () k s ≤ (1 - 1 / T) ^ k * f s := pointwise k s
    _ ≤ (1 - 1 / T) ^ k * T := mul_le_mul_of_nonneg_left (cap s) (pow_nonneg q0 k)
    _ = T * (1 - 1 / T) ^ k := by ring

/-- `(1 - 1/T)^T ≤ e^{-1} < 3/8` for every positive integer `T`. -/
theorem one_sub_inv_pow_le (T : ℕ) (hT : 0 < T) : (1 - 1 / (T : ℝ)) ^ T ≤ 3 / 8 := by
  have h := Real.one_sub_div_pow_le_exp_neg (n := T) (t := 1) (by exact_mod_cast hT)
  have e1 : Real.exp (-1) < 3 / 8 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  linarith

/-- **Rational geometric bound.** With a zero-residual trial `0 ≤ f ≤ T` for a positive integer `T`,
`surviving K k ≤ T (3/8)^⌊k/T⌋`. -/
theorem geometric_survival_rational (f : V → ℝ) (hf : ∀ s, 0 ≤ f s) {T : ℕ} (hT : 0 < T)
    (cap : ∀ s, f s ≤ T) (exactDrift : residual K f = 0) (k : ℕ) :
    surviving K k ≤ T * (3 / 8 : ℝ) ^ (k / T) := by
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have q0 : 0 ≤ 1 - 1 / (T : ℝ) := by
    rw [sub_nonneg, div_le_one (lt_of_lt_of_le one_pos T1)]; exact T1
  have q1 : 1 - 1 / (T : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (T : ℝ) := by positivity
    linarith
  refine (geometric_survival_bound K f hf T1 cap exactDrift k).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc (1 - 1 / (T : ℝ)) ^ k ≤ (1 - 1 / (T : ℝ)) ^ (T * (k / T)) :=
        pow_le_pow_of_le_one q0 q1 (Nat.mul_div_le k T)
    _ = ((1 - 1 / (T : ℝ)) ^ T) ^ (k / T) := pow_mul _ _ _
    _ ≤ (3 / 8 : ℝ) ^ (k / T) := pow_le_pow_left₀ (pow_nonneg q0 T) (one_sub_inv_pow_le T hT) _

end
end PisotSpec.SourceMassBudget
