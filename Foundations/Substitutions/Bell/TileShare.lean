import Mathlib

/-! Two facts behind the response curves.

A deterministic pair of responses `a = a₀ + a₁ x`, `b = b₀ + b₁ y` with `b₀ = a₀ + a₁ b₁` wins the CHSH
condition `a + b = x y` except at `x = b₁ + 1`, `y = a₁ + 1`. For a symmetric count matrix of two
letters the share of length of the second letter is fixed by the matrix. -/

namespace Foundations.Substitutions.Bell

/-- The one lost pair of settings. -/
theorem one_loss : ∀ a₀ a₁ b₁ x y : ZMod 2,
    ((a₀ + a₁*x) + ((a₀ + a₁*b₁) + b₁*y) = x*y) ↔ ¬ (x = b₁ + 1 ∧ y = a₁ + 1) := by decide

/-- The responses lose exactly when the relative register is zero. -/
theorem loss_iff : ∀ a₀ x y d e : ZMod 2,
    ((a₀ + (1+y+e)*x) + ((a₀ + (1+y+e)*(1+x+d)) + (1+x+d)*y) = x*y) ↔ ¬ (d = 0 ∧ e = 0) := by decide

/-- With lengths and counts both proportional to `(1,t)`, the second letter has share `t²/(1+t²)`. -/
theorem share {m n k t β : ℝ} (hk : k ≠ 0) (h₁ : m + k*t = β) (h₂ : k + n*t = β*t) :
    k*t^2 + (m-n)*t - k = 0 ∧ (1 - 2*(t^2/(1+t^2)))^2 * ((m-n)^2 + 4*k^2) = (m-n)^2 := by
  have e : k*t^2 + (m-n)*t - k = 0 := by rw [← h₁] at h₂; linarith
  refine ⟨e,?_⟩
  have p : (1+t^2) ≠ 0 := by positivity
  by_cases ht : t = 0
  · rw [ht] at e
    simp at e
    exact absurd e hk
  · have d : m - n = k*(1-t^2)/t := by field_simp; linarith
    rw [d]
    field_simp
    ring

end Foundations.Substitutions.Bell
