import Foundations.RootIsolation
import Foundations.RelationPolynomialFacts
import Foundations.PrimeIdealLattices
import Foundations.Spectral.CompanionHNF

/-!
# Abstract relation laws and the greedy method's private admissibility law

`Law` is deliberately classification-blind: it is only a predicate on relation rows.
A method may derive its own private law from the mathematical conditions required by
its construction, and an incoming law is usable exactly when it covers that private law.

The greedy/spectral method needs three structural facts about the relation polynomial:
irreducibility, a distinguished real root above one, and strict contraction of every
other complex root.  These are recorded below as `GreedyMethod.InternalLaw`; no external
number-classification name occurs in the law interface or in the capability theorem.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation
open Foundations.FiniteAdelicCarrier.Executable

/-- A law is only a predicate on relation rows. -/
abbrev Law := List ℤ → Prop

namespace Law

/-- `provided` covers the requirements expressed by `required`. -/
def Covers (provided required : Law) : Prop :=
  ∀ rel, provided rel → required rel

end Law

namespace GreedyMethod

/-- The private law derived from the actual mathematical limits of the greedy/spectral
construction.  It is not an externally named arithmetic classification. -/
def InternalLaw : Law := fun rel =>
  Irreducible (quotientRelationPolynomial rel).toPolynomial ∧
    ∃ β : ℝ, 1 < β ∧
      (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) β = 0 ∧
      ∀ γ : ℂ,
        (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℂ) γ = 0 →
        γ ≠ (β : ℂ) → ‖γ‖ < 1

/-- Beta inversion is available from the method's own internal requirements. -/
theorem betaInversion_available
    (rel : List ℤ) (hmethod : InternalLaw rel) :
    (constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩).isOk = true := by
  obtain ⟨hirr, β, hβ, hroot, _⟩ := hmethod
  have hc := relation_constant_ne_zero_of_irreducible_root_gt_one
    rel hirr β hβ hroot
  apply constructBetaInverse_ok_of_nonzero_constant
  have hmap : zcoeff (rel.map Neg.neg) 0 = -(rel.getD 0 0) := by
    cases rel <;> rfl
  change zcoeff (rel.map Neg.neg) 0 ≠ 0
  rw [hmap]
  exact neg_ne_zero.mpr hc

end GreedyMethod

end Foundations.Substitutions
