import Foundations.Substitutions.Laws.Law

/-! Exact outside-law controls, independent of any bounded certificate search.
These conclusions concern admission, not dynamical spectral type. -/
namespace Foundations.Substitutions.Law
open Foundations.RootIsolation Polynomial

private theorem eval₂_intConstant {K : Type*} [CommRing K]
    (f : ℚ →+* K) (t : K) (z : ℤ) :
    Polynomial.eval₂ f t (z : Polynomial ℚ) = (z : K) :=
  map_intCast (Polynomial.eval₂RingHom f t) z

private theorem nonunit_of_coeff {q : Polynomial ℚ} {k : ℕ}
    (hk : k ≠ 0) (h : q.coeff k ≠ 0) : ¬ IsUnit q := by
  intro hu
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
  rw [he,Polynomial.coeff_C,if_neg hk] at h
  exact h rfl

theorem golden_reducible_presentation_not_internalLaw :
    ¬ GreedyMethod.InternalLaw [1,1,0,1] := by
  intro h
  have hf : (quotientRelationPolynomial [1,1,0,1]).toPolynomial =
      (X^2+1)*(X^2-X-1) := by
    norm_num [quotientRelationPolynomial,PolyQ.fromIntegerCoeffs,PolyQ.toPolynomial,PolyQ.normalize]
    ring
  rcases h.1.isUnit_or_isUnit hf with hu | hu
  · exact nonunit_of_coeff (k := 2) (by decide) (by norm_num [Polynomial.coeff_one,Polynomial.coeff_X]) hu
  · exact nonunit_of_coeff (k := 2) (by decide) (by norm_num [Polynomial.coeff_one,Polynomial.coeff_X]) hu

theorem integer_reducible_presentation_not_internalLaw :
    ¬ GreedyMethod.InternalLaw [2,1,1] := by
  intro h
  have hf : (quotientRelationPolynomial [2,1,1]).toPolynomial =
      (X-2)*(X^2+X+1) := by
    have h2 : (C (2 : ℚ) : Polynomial ℚ) = 2 := map_ofNat Polynomial.C 2
    norm_num [quotientRelationPolynomial,PolyQ.fromIntegerCoeffs,PolyQ.toPolynomial,PolyQ.normalize,Polynomial.C_eq_natCast]
    rw [h2]
    ring
  rcases h.1.isUnit_or_isUnit hf with hu | hu
  · exact nonunit_of_coeff (k := 1) (by decide) (by norm_num [Polynomial.coeff_one,Polynomial.coeff_X,Polynomial.coeff_natCast_ite]) hu
  · exact nonunit_of_coeff (k := 2) (by decide) (by norm_num [Polynomial.coeff_one,Polynomial.coeff_X]) hu

/-- The other root is c-beta <= -beta < -1, regardless of the
constant coefficient. This is a root obstruction, not failed search. -/
theorem quadratic_nonpositive_top_not_internalLaw (a c : ℤ) (hc : c ≤ 0) :
    ¬ GreedyMethod.InternalLaw [a,c] := by
  rintro ⟨_,β,hβ,hroot,hall⟩
  have hp : (quotientRelationPolynomial [a,c]).toPolynomial =
      X^2-C (c : ℚ)*X-C (a : ℚ) := by
    simp [quotientRelationPolynomial,PolyQ.fromIntegerCoeffs,PolyQ.toPolynomial,PolyQ.normalize]
    ring
  have hr : β^2-(c : ℝ)*β-(a : ℝ) = 0 := by
    rw [hp] at hroot
    simpa only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_mul,
      Polynomial.eval₂_X,Polynomial.eval₂_C,map_intCast,eval₂_intConstant] using hroot
  have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast hc
  have hg : (c : ℝ)-β < 0 := by linarith
  have hr' : ((c : ℝ)-β)^2-(c : ℝ)*((c : ℝ)-β)-(a : ℝ) = 0 := by nlinarith [hr]
  have hz : (quotientRelationPolynomial [a,c]).toPolynomial.eval₂ (algebraMap ℚ ℂ)
      (((c : ℝ)-β : ℝ) : ℂ) = 0 := by
    rw [hp]
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_mul,
      Polynomial.eval₂_X,Polynomial.eval₂_C,map_intCast,eval₂_intConstant]
    exact_mod_cast hr'
  have hne : (((c : ℝ)-β : ℝ) : ℂ) ≠ (β : ℂ) := by
    intro he
    have he' := Complex.ofReal_injective he
    linarith
  have hn := hall _ hz hne
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg hg] at hn
  linarith

theorem negative_top_three_not_internalLaw : ¬ GreedyMethod.InternalLaw [3,-1] :=
  quadratic_nonpositive_top_not_internalLaw 3 (-1) (by decide)

theorem negative_top_five_not_internalLaw : ¬ GreedyMethod.InternalLaw [5,-2] :=
  quadratic_nonpositive_top_not_internalLaw 5 (-2) (by decide)

theorem zero_constant_showcase_not_internalLaw : ¬ GreedyMethod.InternalLaw [0,1] := by
  intro h
  have hx := GreedyMethod.betaInversion_available [0,1] h
  have hz : (Foundations.FiniteAdelicCarrier.Executable.constructBetaInverse
      ⟨2,[0,-1]⟩).isOk = false := by decide
  change (Foundations.FiniteAdelicCarrier.Executable.constructBetaInverse
      ⟨2,[0,-1]⟩).isOk = true at hx
  rw [hz] at hx
  exact Bool.noConfusion hx

end Foundations.Substitutions.Law
