/- Ravel Project, various models
Finite inputs for the comparison at the good place 11 (the coefficient prime)
through the auxiliary coefficient prime 5. All counts are projective point
counts of y² + (x³+1)y = x² + x, by `card_line` and `card_square`.

* At 11: a₁₁ = 1, b₁₁ = 2, so P₁₁ = x⁴ - x³ + 2x² - 11x + 121.
* At 31: a₃₁ = 3, b₃₁ = 30. Modulo 5 the Frobenius polynomial
  x⁴ - 3x³ + 30x² - 93x + 961 has no root and no factorization into two
  monic quadratics, and its trace is nonzero. This is the irreducibility and
  primitivity witness for the residual image at 5. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Points
import Mathlib.Tactic.NormNum.Prime
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count

instance fact_prime_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_mod_four_11 : Fact (11 % 4 = 3) := ⟨by decide⟩
instance fact_prime_31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
instance fact_mod_four_31 : Fact (31 % 4 = 3) := ⟨by decide⟩

theorem table_11 : ∀ y < 11, look (table 11) y =
    if y = 0 then 1 else if y ^ (11 / 2) % 11 = 1 then 2 else 0 := by decide +kernel
theorem table_31 : ∀ y < 31, look (table 31) y =
    if y = 0 then 1 else if y ^ (31 / 2) % 31 = 1 then 2 else 0 := by decide +kernel

theorem card_line_11 : Fintype.card (ProjPoints (ZMod 11)) = 11 := by
  rw [card_line 11 table_11]; decide +kernel
theorem card_square_11 : Fintype.card (ProjPoints (K 11)) = 125 := by
  rw [card_square 11 table_11]; decide +kernel
theorem card_line_31 : Fintype.card (ProjPoints (ZMod 31)) = 29 := by
  rw [card_line 31 table_31]; decide +kernel
theorem card_square_31 : Fintype.card (ProjPoints (K 31)) = 1013 := by
  rw [card_square 31 table_31]; decide +kernel

/-- Frobenius data `(a, b)` at `p` from the counts over `𝔽_p` and `𝔽_{p²}`. -/
def frobData (p N₁ N₂ : ℤ) : ℤ × ℤ := (p + 1 - N₁, (N₂ - p ^ 2 - 1 + (p + 1 - N₁) ^ 2) / 2)

/-- `P₁₁ = x⁴ - x³ + 2x² - 11x + 121`. -/
theorem frob_11 :
    frobData 11 (Fintype.card (ProjPoints (ZMod 11))) (Fintype.card (ProjPoints (K 11))) = (1, 2) := by
  rw [card_line_11, card_square_11]; decide

theorem frob_31 :
    frobData 31 (Fintype.card (ProjPoints (ZMod 31))) (Fintype.card (ProjPoints (K 31))) = (3, 30) := by
  rw [card_line_31, card_square_31]; decide

/-- The residual witness at 5: `P₃₁ mod 5` is an irreducible quartic with nonzero trace. -/
theorem witness_31_mod_5 :
    ((3 : ℤ) : ZMod 5) ≠ 0 ∧
    (∀ x : ZMod 5, x ^ 4 - 3 * x ^ 3 + 30 * x ^ 2 - 93 * x + 961 ≠ 0) ∧
    ∀ c d e f : ZMod 5, ¬ (c + e = -3 ∧ d + f + c * e = 30 ∧ c * f + d * e = -93 ∧ d * f = 961) := by
  decide


/-- No two roots of `P₁₁ = x⁴ - x³ + 2x² - 11x + 121` have ratio 11: a Bezout identity
`U(x) P₁₁(x) + V(x) P₁₁(11x) = R` with `R = Res(P₁₁(x), P₁₁(11x)) ≠ 0`. Hence an unramified
Weil parameter with these Frobenius eigenvalues admits no nonzero monodromy operator. -/
theorem no_ratio_eleven {k : Type*} [Field k] [CharZero k] (β : k)
    (h₁ : β ^ 4 - β ^ 3 + 2 * β ^ 2 - 11 * β + 121 = 0)
    (h₂ : (11 * β) ^ 4 - (11 * β) ^ 3 + 2 * (11 * β) ^ 2 - 11 * (11 * β) + 121 = 0) : False := by
  have h : (9761996191667071179520000 : k) = 0 := by
    linear_combination
      (80682302830618081868000 + 7330704631644854768000 * β - 658537609977108312000 * β ^ 2
        + 435926456530166052000 * β ^ 3) * h₁ +
      (-4648354030716748000 - 598182892109528000 * β + 72046608062352000 * β ^ 2
        - 29774363535972000 * β ^ 3) * h₂
  norm_num at h


/-- `P₁₁ = (x² - 5x + 11)(x² + 4x + 11)`; the factors have discriminants `-19` and `-28`
and no common root, so in characteristic zero `P₁₁` has four distinct roots and
any Frobenius with this characteristic polynomial is semisimple. -/
theorem P11_factor {k : Type*} [Field k] [CharZero k] :
    (∀ x : k, x ^ 4 - x ^ 3 + 2 * x ^ 2 - 11 * x + 121 = (x ^ 2 - 5 * x + 11) * (x ^ 2 + 4 * x + 11)) ∧
    ((-5 : ℤ) ^ 2 - 4 * 11 = -19) ∧ ((4 : ℤ) ^ 2 - 4 * 11 = -28) ∧
    ∀ x : k, ¬ (x ^ 2 - 5 * x + 11 = 0 ∧ x ^ 2 + 4 * x + 11 = 0) := by
  refine ⟨fun x => by ring, by norm_num, by norm_num, ?_⟩
  rintro x ⟨h₁, h₂⟩
  have hx : x = 0 := by
    have : (9 : k) * x = 0 := by linear_combination h₂ - h₁
    simpa using this
  subst hx; norm_num at h₁

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count
