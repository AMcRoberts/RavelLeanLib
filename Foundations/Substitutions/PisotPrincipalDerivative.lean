import Foundations.Substitutions.GreedyRealSteinExistence
import Foundations.Substitutions.GreedyCertificateRootBracket
import Mathlib.Analysis.Polynomial.Order

namespace Foundations.Substitutions

open Polynomial Foundations.RootIsolation

theorem monic_simple_largest_root_derivative_pos (P : Polynomial ℝ) (beta : ℝ)
    (hmonic : P.Monic) (hsep : P.Separable) (hroot : P.IsRoot beta)
    (hlargest : ∀ x, P.IsRoot x → x ≠ beta → x < beta) :
    0 < P.derivative.eval beta := by
  have hn : P.derivative.eval beta ≠ 0 := by
    have h := Polynomial.aeval_ne_zero_of_isCoprime hsep beta
    have hr0 : P.eval beta = 0 := hroot
    simpa [aeval_def,hr0] using h
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hqm : Q.Monic := (monic_X_sub_C beta).of_mul_monic_left (hQ ▸ hmonic)
  have he : P.derivative.eval beta = Q.eval beta := by
    rw [hQ,derivative_mul]
    simp
  have hr : ∀ x, Q.IsRoot x → x < beta := by
    intro x hx
    have hpx : P.IsRoot x := by
      change P.eval x = 0
      rw [hQ,Polynomial.eval_mul]
      have hx0 : Q.eval x = 0 := hx
      rw [hx0,mul_zero]
    apply hlargest x hpx
    intro hxb
    subst x
    exact hn (he.trans hx)
  rw [he]
  exact Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hr (by rw [hqm.leadingCoeff]; positivity)

/-- The principal root is simple and largest, with positive derivative.
This fixes the orientation required by the executable bracket checker. -/
theorem Law.irreduciblePisot_principal_derivative_pos (rel : List ℤ)
    (hlaw : Law.irreduciblePisot rel) (D : GreedyMethodDomain rel) :
    0 < (quotientRelationPolynomial rel).toRealPolynomial.derivative.eval D.β := by
  obtain ⟨hirr,beta,_,_,hother⟩ := hlaw
  let p := quotientRelationPolynomial rel
  have hcD : p.toPolynomial.eval₂ (algebraMap ℚ ℂ) (D.β : ℂ) = 0 := by
    apply quotientRelationPolynomial_eval₂_zero_of_root
    exact_mod_cast D.root
  have heq : D.β = beta := by
    by_contra hne
    have h := hother (D.β : ℂ) hcD (by exact_mod_cast hne)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [D.one_lt] : 0 < D.β)] at h
    linarith [D.one_lt]
  have hroot : p.toRealPolynomial.IsRoot D.β := by
    rw [IsRoot.def,← p.eval_eq_toRealPolynomial_eval]
    exact quotientRelationPolynomial_eval₂_zero_of_root rel D.β D.root
  have hmonic : p.toRealPolynomial.Monic := (quotientRelationPolynomial_monic rel).map _
  have hsep : p.toRealPolynomial.Separable := hirr.separable.map
  apply monic_simple_largest_root_derivative_pos _ _ hmonic hsep hroot
  intro x hx hne
  have hxreal : p.toPolynomial.eval₂ (algebraMap ℚ ℝ) x = 0 := by
    rwa [p.eval_eq_toRealPolynomial_eval]
  have hxcomplex : p.toPolynomial.eval₂ (algebraMap ℚ ℂ) (x : ℂ) = 0 := by
    have hh := congrArg (algebraMap ℝ ℂ) hxreal
    simp only [Polynomial.eval₂_eq_sum,Polynomial.sum,map_sum,map_mul,map_pow,map_zero] at hh ⊢
    simpa only [IsScalarTower.algebraMap_apply ℚ ℝ ℂ,Complex.coe_algebraMap] using hh
  have hnx : (x : ℂ) ≠ (beta : ℂ) := by rw [← heq]; exact_mod_cast hne
  have hg := hother (x : ℂ) hxcomplex hnx
  rw [Complex.norm_real,Real.norm_eq_abs] at hg
  have hx1 := (le_abs_self x).trans_lt hg
  exact hx1.trans D.one_lt

end Foundations.Substitutions
