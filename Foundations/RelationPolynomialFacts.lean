import Foundations.RootIsolation

/-!
# Facts about the relation polynomial

`quotientRelationPolynomial rel` is the monic polynomial `X^n - Σ rel(i) X^i`
(low-to-high integer coefficients). These facts are shared by the internal law
and its consumers.
-/

namespace Foundations.RootIsolation

theorem quotientRelationPolynomial_nil : (quotientRelationPolynomial []).toPolynomial = 1 := by
  simp [quotientRelationPolynomial, PolyQ.fromIntegerCoeffs,
    PolyQ.toPolynomial, PolyQ.normalize]

theorem quotientRelationPolynomial_cons (a : ℤ) (rel : List ℤ) :
    (quotientRelationPolynomial (a :: rel)).toPolynomial =
      Polynomial.X * (quotientRelationPolynomial rel).toPolynomial - Polynomial.C (a : ℚ) := by
  simp [quotientRelationPolynomial, PolyQ.fromIntegerCoeffs,
    PolyQ.toPolynomial, PolyQ.normalize,
    List.reverse_append]
  ring

/-- The executable low-to-high coefficient representation has the displayed
monic companion-polynomial meaning, including signed coefficients. -/
theorem quotientRelationPolynomial_eq (rel : List ℤ) :
    (quotientRelationPolynomial rel).toPolynomial = Polynomial.X ^ rel.length -
      ∑ i : Fin rel.length, Polynomial.C (rel.getD i.val 0 : ℚ) *
        Polynomial.X ^ i.val := by
  induction rel with
  | nil => simp [quotientRelationPolynomial_nil]
  | cons a rel ih =>
      rw [quotientRelationPolynomial_cons, ih]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp [List.getD, Fin.val_succ, pow_succ]
      have hs : (∑ i : Fin rel.length, Polynomial.C (rel[i.val] : ℚ) *
          (Polynomial.X ^ i.val * Polynomial.X)) = Polynomial.X *
          ∑ i : Fin rel.length, Polynomial.C (rel[i.val] : ℚ) * Polynomial.X ^ i.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp only [map_intCast] at hs
      rw [hs]
      ring

/-- A root of the relation polynomial in any characteristic-zero field
satisfies the displayed power relation. -/
theorem quotientRelationPolynomial_root_eq {K : Type*} [Field K] [CharZero K]
    (rel : List ℤ) (z : K)
    (h : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ K) z = 0) :
    z ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.val 0 : K) * z ^ (i : ℕ) := by
  rw [quotientRelationPolynomial_eq] at h
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
  simp only [map_intCast] at h
  exact sub_eq_zero.mp h

theorem quotientRelationPolynomial_eval₂_zero_of_root {K : Type*} [Field K] [CharZero K]
    (rel : List ℤ) (z : K)
    (h : z ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.val 0 : K) * z ^ (i : ℕ)) :
    (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ K) z = 0 := by
  rw [quotientRelationPolynomial_eq, Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum]
  simp only [Polynomial.eval₂_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, h]
  simp [map_intCast]

theorem quotientRelationPolynomial_monic (rel : List ℤ) :
    (quotientRelationPolynomial rel).toPolynomial.Monic := by
  rw [quotientRelationPolynomial_eq]
  exact Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt _)

theorem quotientRelationPolynomial_natDegree (rel : List ℤ) :
    (quotientRelationPolynomial rel).toPolynomial.natDegree = rel.length := by
  rw [quotientRelationPolynomial_eq]
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_sub_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow _
  · simpa only [Polynomial.degree_X_pow] using Polynomial.degree_sum_fin_lt
      (fun i : Fin rel.length => (rel.getD i.val 0 : ℚ))


-- Future circle-rotation law: use `Law Context` with a geometric quotient
-- context, ℝ/ℤ, Haar probability measure, and rotation by √2 - 1. The law's
-- quotient predicate supplies the relevant restrictions; no finite-index
-- or algebraic-unit requirement is implicit in this interface.

end Foundations.RootIsolation
