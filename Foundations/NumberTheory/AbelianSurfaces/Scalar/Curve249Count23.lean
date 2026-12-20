/- Ravel Project, various models
The numerical certificate at the good prime 23 (conductor 249 = 3 · 83):
the table agrees with Euler's criterion, and the evaluator returns 24 and
478. Through `Curve249Points` these are the projective point counts of
y² + (x³+1)y = x² + x over 𝔽₂₃ and 𝔽₅₂₉. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Points
import Mathlib.Tactic.NormNum.Prime
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count

instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance fact_mod_four_23 : Fact (23 % 4 = 3) := ⟨by decide⟩

theorem table_23 : ∀ y < 23, look (table 23) y =
    if y = 0 then 1 else if y ^ (23 / 2) % 23 = 1 then 2 else 0 := by decide +kernel

theorem pointsLine_23 : pointsLine 23 = 24 := by decide +kernel

theorem pointsSquare_23 : pointsSquare 23 = 478 := by decide +kernel

/-- `#C(𝔽₂₃) = 24`. -/
theorem card_line_23 : Fintype.card (ProjPoints (ZMod 23)) = 24 := by
  rw [card_line 23 table_23, pointsLine_23]

/-- `#C(𝔽₅₂₉) = 478`. -/
theorem card_square_23 : Fintype.card (ProjPoints (K 23)) = 478 := by
  rw [card_square 23 table_23, pointsSquare_23]

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count
