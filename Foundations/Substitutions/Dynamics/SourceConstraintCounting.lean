import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exact counts of shared source-position constraints

A source position chooses one letter once. Its contribution may affect MANY
indexed child edges simultaneously. The signature group can be the product of
the original incidence-count lattice and the original branch cokernel (including
its free part). Coefficients count source assignments, not residue states or
edge witnesses. No independence between edges is assumed.

Multiplication by one position factor is an exact construction recurrence. This
is a ladder within a fixed source/template constraint problem; relating template
families across alphabet/image-bound levels is a further obligation.
-/

open scoped BigOperators
open Classical

namespace PisotSpec.SourceConstraintCounting

variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid G]
variable {Choice : I → Type*} [∀ i, Fintype (Choice i)]

noncomputable def positionFactor (weight : (i : I) → Choice i → G) (i : I) :
    AddMonoidAlgebra ℕ G :=
  ∑ a : Choice i, AddMonoidAlgebra.single (weight i a) 1

noncomputable def sourcePolynomial (weight : (i : I) → Choice i → G) :
    AddMonoidAlgebra ℕ G := ∏ i, positionFactor weight i

/-- Expansion retains one choice per SOURCE POSITION. Multiple contributions
with the same signature add their coefficients instead of being deduplicated. -/
theorem sourcePolynomial_expansion (weight : (i : I) → Choice i → G) :
    sourcePolynomial weight =
      ∑ assignment : (i : I) → Choice i,
        AddMonoidAlgebra.single (∑ i, weight i (assignment i)) 1 := by
  unfold sourcePolynomial positionFactor
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  simp

/-- The exact count of coherent source assignments with a prescribed total
signature. Taking target=(original matrix,0) enforces both incidence counts and
simultaneous integral branch solvability when that signature is used. -/
theorem coefficient_counts_assignments (weight : (i : I) → Choice i → G) (target : G) :
    (sourcePolynomial weight).coeff target =
      (Finset.univ.filter fun assignment : (i : I) → Choice i =>
        (∑ i, weight i (assignment i)) = target).card := by
  rw [sourcePolynomial_expansion]
  simp [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- One construction rung: append a source position to a finite set of decided
positions. This is an identity of full signature distributions, not fitted totals. -/
theorem append_position (weight : (i : I) → Choice i → G) (S : Finset I)
    (i : I) (fresh : i ∉ S) :
    (∏ j ∈ insert i S, positionFactor weight j) =
      positionFactor weight i * ∏ j ∈ S, positionFactor weight j := by
  exact Finset.prod_insert fresh

section OriginalCokernel

variable {U W C : Type*} [AddCommGroup U] [AddCommGroup W] [AddCommMonoid C]

/-- Retain incidence markings and original branch compatibility in ONE signature.
There is no complementary-factor projection and no per-edge choice variable. -/
noncomputable def jointWeight (B : U →ₗ[ℤ] W)
    (incidence : (i : I) → Choice i → C) (digit : (i : I) → Choice i → W)
    (i : I) (a : Choice i) : C × (W ⧸ LinearMap.range B) :=
  (incidence i a, (LinearMap.range B).mkQ (digit i a))

/-- Exact coefficient count for source incidence AND integral solvability of
all indexed branch equations. The quotient retains its free part as well as
torsion, so this also enforces the extra-branch equalities. -/
theorem joint_coefficient_count (B : U →ₗ[ℤ] W)
    (incidence : (i : I) → Choice i → C) (digit : (i : I) → Choice i → W)
    (target : C) :
    (sourcePolynomial (jointWeight B incidence digit)).coeff (target, 0) =
      (Finset.univ.filter fun assignment : (i : I) → Choice i =>
        (∑ i, incidence i (assignment i)) = target ∧
        ∃ offsets : U, B offsets = ∑ i, digit i (assignment i)).card := by
  rw [coefficient_counts_assignments]
  congr 1
  ext assignment
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs : (∑ i, jointWeight B incidence digit i (assignment i)) =
      (∑ i, incidence i (assignment i),
        (LinearMap.range B).mkQ (∑ i, digit i (assignment i))) := by
    ext
    · simp [jointWeight, Prod.fst_sum]
    · simp [jointWeight, Prod.snd_sum, map_sum]
  rw [hs, Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

end OriginalCokernel

/-- A conserved source-position charge is an exact ZERO-count certificate.
The homomorphism may see incidence markings and the full original cokernel;
it need not factor through the complementary-factor group. -/
theorem coefficient_zero_of_conserved_charge {H : Type*} [AddCommMonoid H]
    (weight : (i : I) → Choice i → G) (charge : G →+ H) (constant : I → H)
    (conserved : ∀ i a, charge (weight i a) = constant i)
    (target : G) (mismatch : charge target ≠ ∑ i, constant i) :
    (sourcePolynomial weight).coeff target = 0 := by
  rw [coefficient_counts_assignments, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro assignment _ equal
  apply mismatch
  rw [← equal, map_sum]
  exact Finset.sum_congr rfl fun i _ => conserved i (assignment i)

end PisotSpec.SourceConstraintCounting
