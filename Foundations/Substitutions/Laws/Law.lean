import Foundations.RootIsolation
import Foundations.RelationPolynomialFacts
import Foundations.PrimeIdealLattices
import Foundations.Spectral.CompanionHNF

/-! # The Pisot law

`Law` singles out which relations `rel : List ℤ` a claim about the Pisot
substitution conjecture is made for. `Law.irreduciblePisot` is not a
combinatorial proxy condition on `rel` to be separately proven sufficient -- it is the
actual, standard definition of a Pisot number, taken directly as the law: a
real root `β > 1` of the companion relation, every other complex root of
which has modulus strictly less than `1`.

No extra `rel(0) ≥ 2`/monotonicity clause is added on top: that would
wrongly exclude genuine Pisot *units* such as the golden ratio (`rel = [1,
1]`, `rel(0) = 1`) or the plastic number (`rel = [1, 1, 0]`), which are
covered by this law exactly as much as any non-unit Pisot number.

The `Irreducible` clause is what actually supplies `Γ`'s finiteness: the
Vandermonde argument needs `n` pairwise distinct complex roots to invert,
and `γ ≠ β` alone does not rule out two distinct non-Perron roots colliding
with each other. For a genuine minimal polynomial this is automatic (minimal
polynomials are separable in characteristic zero). -/

namespace Foundations.Substitutions

open Foundations.RootIsolation
open Foundations.FiniteAdelicCarrier.Executable

/-- A law: which relations a claim is made for. Qualified by its namespace
(`Substitutions.Law.irreduciblePisot`), not by name prefixes. -/
abbrev Law := List ℤ → Prop

namespace Law

/-- The irreducible Pisot law: the relation polynomial is irreducible, has a
real root `β > 1`, and every other complex root lies strictly inside the unit
disk. This is the project's B-grade target. -/
def irreduciblePisot : Law := fun rel =>
  Irreducible (quotientRelationPolynomial rel).toPolynomial ∧
    ∃ β : ℝ, 1 < β ∧
      (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) β = 0 ∧
      ∀ γ : ℂ,
        (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℂ) γ = 0 →
        γ ≠ (β : ℂ) → ‖γ‖ < 1

/-- The Pisot law: a root `β` of the relation polynomial is a Pisot number
(integral, `β > 1`, every other conjugate of `β`, i.e. every other root of its
minimal polynomial, lies strictly inside the unit disk). The relation
polynomial itself may be reducible; extra factors are unconstrained. -/
def pisot : Law := fun rel =>
  ∃ β : ℝ, 1 < β ∧ IsIntegral ℤ β ∧
    (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) β = 0 ∧
    ∀ z : ℂ, Polynomial.IsRoot ((minpoly ℚ β).map (algebraMap ℚ ℂ)) z →
      z ≠ (β : ℂ) → ‖z‖ < 1

theorem betaInversion_available_under_irreduciblePisot
    (rel : List ℤ) (hlaw : irreduciblePisot rel) :
    (constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩).isOk = true := by
  obtain ⟨hirr, β, hβ, hroot, _⟩ := hlaw
  have hc := relation_constant_ne_zero_of_irreducible_root_gt_one
    rel hirr β hβ hroot
  apply constructBetaInverse_ok_of_nonzero_constant
  have hmap : zcoeff (rel.map Neg.neg) 0 = -(rel.getD 0 0) := by
    cases rel <;> rfl
  change zcoeff (rel.map Neg.neg) 0 ≠ 0
  rw [hmap]
  exact neg_ne_zero.mpr hc

/-- Every relation the irreducible Pisot law admits is also admitted by the Pisot
law: an irreducible monic polynomial with root `β` is the minimal polynomial of
`β`, so its other roots are the conjugates of `β`, and `β` is integral because
the relation polynomial is monic with integer coefficients. -/
theorem irreduciblePisot_implies_pisot (rel : List ℤ) (h : irreduciblePisot rel) :
    pisot rel := by
  obtain ⟨hirr, β, hβ, hroot, hall⟩ := h
  have hmonic := quotientRelationPolynomial_monic rel
  have hmin : (quotientRelationPolynomial rel).toPolynomial = minpoly ℚ β :=
    minpoly.eq_of_irreducible_of_monic hirr
      (by rw [Polynomial.aeval_def]; exact hroot) hmonic
  refine ⟨β, hβ, ?_, hroot, ?_⟩
  · let Q : Polynomial ℤ := Polynomial.X ^ rel.length -
      ∑ i : Fin rel.length, Polynomial.C (rel.getD i.val 0) * Polynomial.X ^ i.val
    have hQ : Q.map (Int.castRingHom ℚ) = (quotientRelationPolynomial rel).toPolynomial := by
      rw [quotientRelationPolynomial_eq]
      simp [Q, Polynomial.map_sub, Polynomial.map_sum]
    have hQm : Q.Monic := Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt _)
    refine ⟨Q, hQm, ?_⟩
    have h1 : Q.eval₂ (algebraMap ℤ ℝ) β =
        (Q.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ ℝ) β := by
      rw [Polynomial.eval₂_map]
      congr 1
    rw [h1, hQ]; exact hroot
  · intro z hz hne
    apply hall z _ hne
    have := hz
    rw [Polynomial.IsRoot, Polynomial.eval_map] at this
    rw [← hmin] at this
    exact this

end Law

end Foundations.Substitutions
