import Foundations.Substitutions.Laws.Law
import Foundations.Substitutions.GreedyBoundary
import Foundations.Substitutions.GreedyOrbitFinite
import Foundations.RelationPolynomialFacts

/-!
# What the Boundary admits for the greedy-periodicity module

The irreducible Pisot law supplies exactly the root data the greedy method
consumes, so the Boundary admits it. A permissive law is rejected, with an
explicit counterexample.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation

namespace Law

/-- Interpret the irreducible Pisot law's constraints as the embedding
admissibility of the finite greedy-carrier method. No sign or unit condition
on the relation is added. -/
theorem irreduciblePisot_carrier_admissibility (rel : List ℤ)
    (hadmissible : irreduciblePisot rel) :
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

/-- Every relation the irreducible Pisot law admits is supported by the greedy
method: the law's constraints interpret as exactly the root data the method
consumes. -/
theorem irreduciblePisot_greedySupported (rel : List ℤ)
    (hadmissible : irreduciblePisot rel) : GreedySupported rel := by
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

/-- The Boundary admits the irreducible Pisot law for the greedy-periodicity
module: no rejection and no indeterminacy. -/
theorem greedyAdmission_irreduciblePisot :
    ∃ s, greedyAdmission irreduciblePisot = .admits s :=
  greedyAdmission_admits irreduciblePisot_greedySupported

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
