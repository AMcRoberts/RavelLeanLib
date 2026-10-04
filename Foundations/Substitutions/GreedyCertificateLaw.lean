import Foundations.Substitutions.PisotPolynomialIrreducibility
import Foundations.Substitutions.GreedyBoundCertificateCompleteness

/-! Accepted stage certificates derive the irreducible Pisot annotation. -/
namespace Foundations.Substitutions

open Polynomial Foundations.RootIsolation Foundations.Spectral.RationalLyapunov
open scoped BigOperators

noncomputable def integerRelationPolynomial (rel : List ℤ) : Polynomial ℤ :=
  X^rel.length - ∑ i : Fin rel.length, C (rel.getD i.val 0)*X^i.val

theorem integerRelationPolynomial_map (rel : List ℤ) :
    (integerRelationPolynomial rel).map (algebraMap ℤ ℚ) =
      (quotientRelationPolynomial rel).toPolynomial := by
  rw [quotientRelationPolynomial_eq]
  simp only [integerRelationPolynomial,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C]
  rfl

theorem GreedyBoundCertificate.law_of_check {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (h0 : rel.getD 0 0 ≠ 0)
    (hc : C.check = true) : Law.irreduciblePisot rel := by
  classical
  obtain ⟨beta,hb1,hlo,hhi,hroot⟩ := C.principal_root_exists hc
  have hb := And.intro hlo.le hhi.le
  have hr : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) beta = 0 := by
    rwa [PolyQ.eval_eq_toRealPolynomial_eval]
  have hother := C.other_root_contracts hc beta hb hr
  have hd := C.principal_derivative_ne_zero hc beta hb1 hb hroot
  let f := integerRelationPolynomial rel
  have hmapQ : f.map (algebraMap ℤ ℚ) = (quotientRelationPolynomial rel).toPolynomial :=
    integerRelationPolynomial_map rel
  have hm : f.Monic := Polynomial.monic_of_injective
    (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
    (hmapQ.symm ▸ quotientRelationPolynomial_monic rel)
  have hmapR : f.map (algebraMap ℤ ℝ) = (quotientRelationPolynomial rel).toRealPolynomial := by
    rw [PolyQ.toRealPolynomial,← hmapQ,Polynomial.map_map,IsScalarTower.algebraMap_eq ℤ ℚ ℝ]
  have hmapC : f.map (algebraMap ℤ ℂ) =
      (quotientRelationPolynomial rel).toPolynomial.map (algebraMap ℚ ℂ) := by
    rw [← hmapQ,Polynomial.map_map,IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
  have hconstant : f.coeff 0 ≠ 0 := by
    have hc0 := real_relation_coeff rel (⟨0,(C.checked hc).1⟩ : Fin rel.length)
    rw [← hmapR,Polynomial.coeff_map] at hc0
    intro h
    rw [h,map_zero] at hc0
    have hz : (rel.getD 0 0 : ℝ) = 0 := by simpa using hc0.symm
    exact h0 (by exact_mod_cast hz)
  have hbetaC : (f.map (Int.castRingHom ℂ)).eval (beta : ℂ) = 0 := by
    change (f.map (algebraMap ℤ ℂ)).eval (beta : ℂ) = 0
    rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ,← Polynomial.map_map,hmapR,
      Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) beta)
      (quotientRelationPolynomial rel).toRealPolynomial = 0
    rw [Polynomial.eval₂_at_apply]
    simp [hroot]
  have hderC : (f.map (Int.castRingHom ℂ)).derivative.eval (beta : ℂ) ≠ 0 := by
    change (f.map (algebraMap ℤ ℂ)).derivative.eval (beta : ℂ) ≠ 0
    rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ,← Polynomial.map_map,hmapR,
      Polynomial.derivative_map,Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) beta)
      (quotientRelationPolynomial rel).toRealPolynomial.derivative ≠ 0
    rw [Polynomial.eval₂_at_apply]
    intro hz
    apply hd
    apply (algebraMap ℝ ℂ).injective
    simpa using hz
  have hirZ := int_monic_irreducible_of_simple_pisot_root f hm hconstant
    (beta : ℂ) hbetaC hderC (by
      intro z hz hne
      apply hother z
      · change (f.map (algebraMap ℤ ℂ)).eval z = 0 at hz
        rw [hmapC,Polynomial.eval_map] at hz
        exact hz
      · exact hne)
  have hirQ : Irreducible (quotientRelationPolynomial rel).toPolynomial := by
    rw [← hmapQ]
    exact (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirZ
  exact ⟨hirQ,beta,hb1,hr,hother⟩

theorem greedyBoundCertificate_iff_irreduciblePisot (rel : List ℤ)
    (h0 : rel.getD 0 0 ≠ 0) :
    (∃ C : GreedyBoundCertificate rel, C.check = true) ↔ Law.irreduciblePisot rel := by
  constructor
  · rintro ⟨C,hc⟩
    exact C.law_of_check h0 hc
  · exact Law.irreduciblePisot_has_greedyBoundCertificate rel

end Foundations.Substitutions

#print axioms Foundations.Substitutions.GreedyBoundCertificate.law_of_check
#print axioms Foundations.Substitutions.greedyBoundCertificate_iff_irreduciblePisot
