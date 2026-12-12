import Foundations.Substitutions.Laws.Law
import Foundations.Substitutions.GreedyBoundary
import Foundations.Substitutions.GreedyOrbitFinite
import Foundations.RelationPolynomialFacts

/-!
# What the Boundary admits for the greedy-periodicity module

The greedy method exposes the root data it requires through its private internal law.
The admission proof consumes only that private law; a separately supplied law is handled
through an explicit coverage proof.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation

namespace GreedyMethod

/-- Interpret the internal law constraints as the embedding
admissibility of the finite greedy-carrier method. No sign or unit condition
on the relation is added. -/
theorem carrier_admissibility (rel : List ℤ)
    (hadmissible : InternalLaw rel) :
    ∃ beta : ℝ, 1 < beta ∧ ∃ hn : 0 < rel.length,
      ∃ f : Fin rel.length → ℂ, f ⟨0, hn⟩ = (beta : ℂ) ∧
        GreedyEmbeddingAdmissible f ⟨0, hn⟩ ∧
        ∀ j, (quotientRelationPolynomial rel).toPolynomial.eval₂
          (algebraMap ℚ ℂ) (f j) = 0 := by
  obtain ⟨hirr, beta, hbeta, hroot, hgap⟩ := hadmissible
  have hn : 0 < rel.length := by
    rw [← quotientRelationPolynomial_natDegree]
    exact hirr.natDegree_pos
  refine ⟨beta, hbeta, hn, ?_⟩
  exact greedy_embedding_admissibility_of_root_constraints
    hn (quotientRelationPolynomial rel).toPolynomial
    (quotientRelationPolynomial_monic rel)
    (quotientRelationPolynomial_natDegree rel) hirr beta hroot hgap

/-- Every relation the internal method law admits is supported by the greedy
method: the law's constraints interpret as exactly the root data the method
consumes. -/
theorem greedySupported (rel : List ℤ)
    (hadmissible : InternalLaw rel) : GreedySupported rel := by
  obtain ⟨hirr, beta, hbeta, hroot, hgap⟩ := hadmissible
  have hn : 0 < rel.length := by
    rw [← quotientRelationPolynomial_natDegree]
    exact hirr.natDegree_pos
  obtain ⟨f, hfirst, hadm, hroots⟩ :=
    greedy_embedding_admissibility_of_root_constraints
      hn (quotientRelationPolynomial rel).toPolynomial
      (quotientRelationPolynomial_monic rel)
      (quotientRelationPolynomial_natDegree rel) hirr beta hroot hgap
  exact ⟨{ pos := hn
           β := beta
           one_lt := hbeta
           root := quotientRelationPolynomial_root_eq (K := ℝ) rel beta hroot
           embedding := f
           injective := hadm.1
           principal := ⟨0, hn⟩
           principal_eq := hfirst
           contract := hadm.2
           roots := fun j =>
             quotientRelationPolynomial_root_eq (K := ℂ) rel (f j) (hroots j) }⟩

/-- The Boundary admits the internal method law for the greedy-periodicity
module: no rejection and no indeterminacy. -/
theorem admission :
    ∃ s, greedyAdmission InternalLaw = .admits s :=
  greedyAdmission_admits greedySupported

end GreedyMethod

namespace Law

/-- The law that admits every relation. -/
def permissive : Law := fun _ => True

/-- The relation `[0]` (the polynomial `X`) has no root above one, so no greedy
choice exists for it. -/
theorem not_periodic_zero : ¬ GreedyPeriodicityHolds [0] := by
  rintro ⟨hn, β, hβ, hroot, -⟩
  have : β ^ 1 = ∑ i : Fin 1, (([0] : List ℤ).getD i.1 0 : ℝ) * β ^ (i : ℕ) := hroot
  simp at this
  linarith

/-- The permissive law admits `[0]`, which has no valid choice: the Boundary
rejects it, with that counterexample as evidence. -/
theorem greedyAdmission_permissive :
    ∃ rel h invalid, greedyAdmission permissive = .rejects rel h invalid := by
  have hr : ∃ rel, permissive rel ∧ ¬ GreedyPeriodicityHolds rel :=
    ⟨[0], trivial, not_periodic_zero⟩
  unfold greedyAdmission
  rw [dif_pos hr]
  exact ⟨_, _, _, rfl⟩

end Law

end Foundations.Substitutions
