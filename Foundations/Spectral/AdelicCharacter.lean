import Foundations.Spectral.PadicProductFormula

/-! # The real/finite-place additive character and diagonal cancellation

This is the explicit Archimedean half missing from the p-adic product-formula layer.
The real character uses the opposite sign from the local fractional-part characters,
so the product is trivial on the diagonal copy of the rationals.
-/
namespace Foundations.Spectral.AdelicCharacter

open Complex Real
open Foundations.Spectral.PadicCharacter

/-- The standard Archimedean additive character with the sign convention compatible
with `PadicCharacter.prod_psi`. -/
noncomputable def realChar (x : ℝ) : ℂ :=
  Complex.exp (-(2 * π * I * (x : ℂ)))

@[simp] theorem realChar_zero : realChar 0 = 1 := by
  simp [realChar]

theorem realChar_add (x y : ℝ) : realChar (x + y) = realChar x * realChar y := by
  unfold realChar
  rw [show (-(2 * (π : ℂ) * I * ((x + y : ℝ) : ℂ))) =
      -(2 * π * I * (x : ℂ)) + -(2 * π * I * (y : ℂ)) by push_cast; ring]
  exact Complex.exp_add _ _

/-- The Archimedean factor as an additive character. -/
noncomputable def realAddChar : AddChar ℝ ℂ where
  toFun := realChar
  map_zero_eq_one' := realChar_zero
  map_add_eq_mul' := realChar_add

@[simp] theorem norm_realChar (x : ℝ) : ‖realChar x‖ = 1 := by
  unfold realChar
  rw [Complex.norm_exp]
  simp

/-- Product of the p-adic fractional-part characters over the primes of `d`. -/
noncomputable def finiteChar (d : ℕ) (q : ℚ) : ℂ :=
  ∏ p ∈ d.primeFactors, PadicCharacter.psi p q

/-- The scalar adelic character restricted to a rational diagonal point. -/
noncomputable def diagonalChar (d : ℕ) (q : ℚ) : ℂ :=
  realChar (q : ℝ) * finiteChar d q

/-- **Diagonal triviality.**  Whenever the denominator of `q` is supported on the
primes of `d`, the real factor cancels the finite-place product exactly. -/
theorem diagonalChar_eq_one (d : ℕ) (hd : d ≠ 0) (q : ℚ) (hq : q.den ∣ d) :
    diagonalChar d q = 1 := by
  unfold diagonalChar finiteChar realChar
  rw [PadicCharacter.prod_psi d hd q hq]
  have hcast : (((q : ℝ) : ℂ)) = (q : ℂ) := by norm_num
  rw [hcast, ← Complex.exp_add]
  have hexp : -(2 * (π : ℂ) * I * (q : ℂ)) + 2 * π * I * (q : ℂ) = 0 := by ring
  rw [hexp]
  simp

/-- Equivalent cancellation equation, convenient when the real factor appears on the other side. -/
theorem finiteChar_eq_realChar_inv (d : ℕ) (hd : d ≠ 0) (q : ℚ) (hq : q.den ∣ d) :
    finiteChar d q = (realChar (q : ℝ))⁻¹ := by
  have h := diagonalChar_eq_one d hd q hq
  unfold diagonalChar at h
  have hn : realChar (q : ℝ) ≠ 0 := by
    unfold realChar
    exact Complex.exp_ne_zero _
  calc
    finiteChar d q = ((realChar (q : ℝ))⁻¹ * realChar (q : ℝ)) * finiteChar d q := by
      rw [inv_mul_cancel₀ hn, one_mul]
    _ = (realChar (q : ℝ))⁻¹ * (realChar (q : ℝ) * finiteChar d q) := by
      rw [mul_assoc]
    _ = (realChar (q : ℝ))⁻¹ := by
      rw [h, mul_one]

end Foundations.Spectral.AdelicCharacter
