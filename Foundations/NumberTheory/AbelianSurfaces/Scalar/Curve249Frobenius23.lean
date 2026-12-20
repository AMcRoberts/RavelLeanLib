/- Ravel Project, various models
The named good place for the four-inertia transfer at eleven. From the
projective point counts over 𝔽₂₃ and 𝔽₅₂₉ the Frobenius data at 23 are
a = 23 + 1 - #C(𝔽₂₃) = 0 and b = (#C(𝔽₅₂₉) - 23² - 1 + a²)/2 = -26. The
word with inertia parameters (1, 1, 5, 4) has the same multiplier and the same
reciprocal characteristic polynomial modulo eleven,
x⁴ + 7x² + 1 = (x² + 3)(x² + 4), with two distinct irreducible factors, and
its discriminant a² - 4b + 8 is the nonsquare unit 2 modulo eleven, as is
Δ₂₃ = a² - 4b + 8·23 = 288. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count23
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Word
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count
open Curve249Word

/-- Frobenius trace at 23 from the point count over `𝔽₂₃`. -/
noncomputable def frobA : ℤ := 23 + 1 - Fintype.card (ProjPoints (ZMod 23))

/-- Middle Frobenius coefficient at 23 from the counts over `𝔽₂₃` and `𝔽₅₂₉`. -/
noncomputable def frobB : ℤ := (Fintype.card (ProjPoints (K 23)) - 23 ^ 2 - 1 + frobA ^ 2) / 2

theorem frobA_eq : frobA = 0 := by rw [frobA, card_line_23]; norm_num

theorem frobB_eq : frobB = -26 := by rw [frobB, frobA_eq, card_square_23]; norm_num

/-- **The word class at 23.** The multipliers agree modulo eleven, the residual
characteristic data agree (`a ≡ tr W`, `2b ≡ (tr W)² - tr W²`), the common
residual polynomial is `(x² + 3)(x² + 4)` with both factors rootless, and both
discriminants are the nonsquare unit 2. -/
theorem frobenius_word_23 :
    23 % 11 = 1 ∧
    (frobA : ZMod 11) = ((wordT 1 1 5 4).trace : ZMod 11) ∧
    (2 * frobB : ZMod 11) =
      (((wordT 1 1 5 4).trace ^ 2 - ((wordT 1 1 5 4) * (wordT 1 1 5 4)).trace : ℤ) : ZMod 11) ∧
    (∀ x : ZMod 11, x ^ 4 + 7 * x ^ 2 + 1 = (x ^ 2 + 3) * (x ^ 2 + 4)) ∧
    (∀ x : ZMod 11, x ^ 2 + 3 ≠ 0 ∧ x ^ 2 + 4 ≠ 0) ∧
    ((frobA ^ 2 - 4 * frobB + 8 * 23 : ℤ) : ZMod 11) = 2 ∧
    ((disc (wordT 1 1 5 4) : ℤ) : ZMod 11) = 2 ∧
    ∀ x : ZMod 11, x ^ 2 ≠ 2 := by
  rw [frobA_eq, frobB_eq, wordT_1154]
  decide

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count
