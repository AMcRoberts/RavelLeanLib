import Mathlib

/-!
# Proven sign test in `ℚ(β)`

Spec layer of the Pisot halting automaton. An element of `ℚ(β)` is a rational
polynomial `v` evaluated at the real Pisot root `β`. The automaton never sees `β`; it
keeps a rational bracket `lo ≤ β ≤ hi` and decides `sign v(β)` from `v(lo)` once

  `|v(lo)| > (hi - lo) * Σ_k k |a_k| R^(k-1)`,   `R = max |lo| |hi|`.

`sign_eq_of_bound` proves that this answer is correct for every `β` in the bracket.
-/

open Polynomial

namespace PisotSpec

/-- Derivative bound of `v` on `[-R, R]`: `Σ_{i ≤ deg v} (i+1) |a_{i+1}| R^i`. -/
def derivBound (v : ℚ[X]) (R : ℚ) : ℚ :=
  (Finset.range (v.natDegree + 1)).sum fun i => ((i : ℚ) + 1) * |v.coeff (i + 1)| * R ^ i

lemma abs_eval_derivative_le (v : ℚ[X]) (R : ℚ) (x : ℝ) (hx : |x| ≤ R) :
    |(v.map (algebraMap ℚ ℝ)).derivative.eval x| ≤ (derivBound v R : ℝ) := by
  rw [derivative_map, eval_map,
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le ((natDegree_derivative_le v).trans (Nat.sub_le _ _)))]
  unfold derivBound
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [coeff_derivative]
  have e : (algebraMap ℚ ℝ) (v.coeff (i + 1) * ((i : ℚ) + 1)) = (v.coeff (i + 1) : ℝ) * ((i : ℝ) + 1) := by
    simp
  rw [e, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)]
  calc |(v.coeff (i + 1) : ℝ)| * ((i : ℝ) + 1) * |x| ^ i
      ≤ |(v.coeff (i + 1) : ℝ)| * ((i : ℝ) + 1) * (R : ℝ) ^ i := by gcongr
    _ = ((i : ℝ) + 1) * |(v.coeff (i + 1) : ℝ)| * (R : ℝ) ^ i := by ring

/-- **Soundness of the sign test.** If `lo ≤ β ≤ hi` and `|v(lo)|` exceeds the derivative
bound times the bracket width, then `v(β)` has the sign of `v(lo)`. -/
theorem sign_eq_of_bound (v : ℚ[X]) (lo hi : ℚ) (β : ℝ) (hlo : (lo : ℝ) ≤ β) (hhi : β ≤ hi)
    (hb : (hi - lo) * derivBound v (max |lo| |hi|) < |v.eval lo|) :
    SignType.sign ((v.map (algebraMap ℚ ℝ)).eval β) = SignType.sign (v.eval lo : ℚ) := by
  set V := v.map (algebraMap ℚ ℝ)
  set R := max |lo| |hi|
  have hseg : ∀ x ∈ Set.Icc (lo : ℝ) hi, |x| ≤ R := by
    intro x ⟨h1, h2⟩
    have : |x| ≤ max |(lo : ℝ)| |(hi : ℝ)| := abs_le_max_abs_abs h1 h2
    simpa [R] using this
  -- mean value inequality on [lo, β]
  have hmv : |V.eval β - V.eval (lo : ℝ)| ≤ (derivBound v R : ℝ) * (β - lo) := by
    have hd : ∀ x ∈ Set.Icc (lo : ℝ) β, ‖deriv (fun y => V.eval y) x‖ ≤ (derivBound v R : ℝ) := by
      intro x hx
      rw [Polynomial.deriv, Real.norm_eq_abs]
      exact abs_eval_derivative_le v R x (hseg x ⟨hx.1, hx.2.trans hhi⟩)
    have := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun y => V.eval y) (s := Set.Icc (lo : ℝ) β)
      (fun x _ => (Polynomial.differentiable _).differentiableAt) hd (convex_Icc _ _)
      (Set.left_mem_Icc.2 hlo) (Set.right_mem_Icc.2 hlo)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hlo)] using this
  have hVlo : V.eval (lo : ℝ) = ((v.eval lo : ℚ) : ℝ) := by
    simp only [V, eval_map]; exact (eval₂_at_apply (algebraMap ℚ ℝ) lo).trans (by simp)
  have hDB : (0 : ℝ) ≤ derivBound v R := by
    have hR0 : (0 : ℚ) ≤ R := le_max_of_le_left (abs_nonneg _)
    have : (0 : ℚ) ≤ derivBound v R := by
      unfold derivBound
      exact Finset.sum_nonneg fun k _ => by positivity
    exact_mod_cast this
  have hwidth : (derivBound v R : ℝ) * (β - lo) ≤ ((hi - lo) * derivBound v R : ℚ) := by
    push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hDB
  have hgap : |V.eval β - ((v.eval lo : ℚ) : ℝ)| < |((v.eval lo : ℚ) : ℝ)| := by
    calc |V.eval β - ((v.eval lo : ℚ) : ℝ)| = |V.eval β - V.eval (lo : ℝ)| := by rw [hVlo]
      _ ≤ _ := hmv
      _ ≤ _ := hwidth
      _ < _ := by exact_mod_cast hb
  -- same sign: |a - b| < |b| forces sign a = sign b
  have key : ∀ a b : ℝ, |a - b| < |b| → SignType.sign a = SignType.sign b := by
    intro a b h
    rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
    · rw [abs_of_neg hb0] at h
      have : a < 0 := by linarith [le_abs_self (a - b)]
      rw [sign_neg this, sign_neg hb0]
    · rw [hb0, abs_zero] at h; exact absurd (abs_nonneg _) (not_le.2 h)
    · rw [abs_of_pos hb0] at h
      have : 0 < a := by linarith [neg_abs_le (a - b)]
      rw [sign_pos this, sign_pos hb0]
  rw [key _ _ hgap]
  rcases lt_trichotomy (v.eval lo) 0 with h | h | h
  · rw [sign_neg h, sign_neg (by exact_mod_cast h)]
  · rw [h]; simp
  · rw [sign_pos h, sign_pos (by exact_mod_cast h)]

end PisotSpec
