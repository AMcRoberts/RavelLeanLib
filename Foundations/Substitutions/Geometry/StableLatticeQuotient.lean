import Mathlib
import Foundations.Substitutions.Geometry.StableAffineRealization
import Foundations.RauzyTiling

open Foundations
open Foundations.Substitutions.Geometry.StableAffineRealization
/-!
# CSY stable-lattice quotient, constructed in Lean

This file formalizes the common geometric part of the
Carton--Sudbery--Yassawi theorem instead of taking a caller-supplied
`CSYTorusIsomorphism` proposition.  The source group is quotiented by its
zero-expansion subgroup, the stable conjugate evaluator is quotiented by its
integer lattice, and the evaluator is proved to descend continuously.  A
compact source and dense range then force the general (unit or non-unit)
epimorphism.  Exact equality of the two kernels is the additional unit-case
injectivity seam proved later from Condition F and unimodularity.
-/

namespace Foundations.Substitutions.Geometry
namespace StableLatticeQuotient

/-! The quotient construction follows Carton--Sudbery--Yassawi: zero expansions are
factored out on the source side, the stable embedding is reduced modulo its integer
lattice, and the induced continuous homomorphism is shown surjective from compactness and
dense range.  Equality of the two kernels is the additional hypothesis yielding the
unit-case isomorphism. -/

open Foundations.Substitutions.Geometry.StableAffineRealization

variable {G E : Type*}
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Exact source data for the CSY stable quotient.  The load-bearing
`zero_maps_to_lattice` field is the restacking theorem
`Phi_tilde(H_U) ⊆ L`; no quotient map, epimorphism, or isomorphism conclusion
is retained as input. -/
structure StableLatticeQuotientData (G E : Type*)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] where
  zeroSubgroup : AddSubgroup G
  lattice : AddSubgroup E
  stableEval : G →ₜ+ E
  zero_maps_to_lattice :
    zeroSubgroup ≤ lattice.comap stableEval.toAddMonoidHom
  lattice_closed : IsClosed (lattice : Set E)

namespace StableLatticeQuotientData

variable (D : StableLatticeQuotientData G E)

/-- Stable evaluation followed by reduction modulo the lattice. -/
def modStableEval : G →+ E ⧸ D.lattice :=
  (QuotientAddGroup.mk' D.lattice).comp D.stableEval.toAddMonoidHom

theorem zeroSubgroup_le_modStableEval_ker :
    D.zeroSubgroup ≤ D.modStableEval.ker := by
  intro g hg
  change QuotientAddGroup.mk' D.lattice (D.stableEval g) =
    QuotientAddGroup.mk' D.lattice 0
  rw [QuotientAddGroup.mk'_eq_mk']
  have heval : D.stableEval g ∈ D.lattice := D.zero_maps_to_lattice hg
  exact ⟨-D.stableEval g, D.lattice.neg_mem heval, by simp⟩

/-- The actual induced CSY map on the quotient by zero expansions. -/
def quotientMap : G ⧸ D.zeroSubgroup →+ E ⧸ D.lattice :=
  QuotientAddGroup.lift D.zeroSubgroup D.modStableEval
    D.zeroSubgroup_le_modStableEval_ker

@[simp] theorem quotientMap_mk (g : G) :
    D.quotientMap (g : G ⧸ D.zeroSubgroup) =
      (D.stableEval g : E ⧸ D.lattice) := rfl

theorem continuous_modStableEval : Continuous D.modStableEval :=
  QuotientAddGroup.continuous_mk.comp D.stableEval.continuous

/-- Continuity is derived through the quotient topology, not stored in the
source data. -/
theorem continuous_quotientMap : Continuous D.quotientMap := by
  apply (QuotientAddGroup.isQuotientMap_mk D.zeroSubgroup).continuous_iff.mpr
  apply D.continuous_modStableEval.congr
  intro g
  rfl

/-- Continuous-hom form used by the geometric covering pipeline. -/
def continuousQuotientMap :
    (G ⧸ D.zeroSubgroup) →ₜ+ (E ⧸ D.lattice) where
  toAddMonoidHom := D.quotientMap
  continuous_toFun := D.continuous_quotientMap

/-- The general CSY epimorphism theorem.  It applies in both unit and
non-unit cases: compactness of the U-adic quotient and density of the
realized natural orbit upgrade the constructed continuous map to an
epimorphism. -/
theorem quotientMap_surjective
    [CompactSpace (G ⧸ D.zeroSubgroup)]
    (hdense : DenseRange D.quotientMap) :
    Function.Surjective D.quotientMap := by
  letI : IsClosed (D.lattice : Set E) := D.lattice_closed
  exact surjective_of_compact_denseRange D.quotientMap
    D.continuous_quotientMap hdense

/-- If the zero-expansion subgroup is exactly the kernel of evaluation
modulo the stable lattice, then the induced CSY map is injective.  This is
the precise algebraic endpoint of CSY Hypotheses 1 and 2. -/
theorem quotientMap_injective_of_exact_kernel
    (hexact : D.zeroSubgroup = D.modStableEval.ker) :
    Function.Injective D.quotientMap := by
  exact (QuotientAddGroup.injective_lift_iff D.zeroSubgroup D.modStableEval
    D.zeroSubgroup_le_modStableEval_ker).mpr hexact

/-! ### Fibres are the precise information-loss interface

The quotient map does not have an informal notion of a shell “forgetting” a
history.  Its fibres are exactly cosets of the kernel.  Thus any apparent
loss in the geometric realization is either a genuine kernel identification,
or (in an exact-kernel/unit situation) no identification at all. -/

/-- Two source points have the same CSY realization exactly when their
difference lies in the kernel of the induced additive map. -/
theorem quotientMap_eq_iff_sub_mem_ker (x y : G ⧸ D.zeroSubgroup) :
    D.quotientMap x = D.quotientMap y ↔
      x - y ∈ D.quotientMap.ker := by
  constructor
  · intro h
    change D.quotientMap (x - y) = 0
    rw [map_sub, h, sub_self]
  · intro h
    change D.quotientMap (x - y) = 0 at h
    rw [map_sub] at h
    exact sub_eq_zero.mp h

/-- The fibre over the realization of `x` is the kernel coset described by
the difference from `x`.  This is the form used by the non-unit/solenoidal
extension, where the kernel need not be trivial. -/
theorem quotientMap_fiber_eq_sub_mem_ker (x : G ⧸ D.zeroSubgroup) :
    {y | D.quotientMap y = D.quotientMap x} =
      {y | y - x ∈ D.quotientMap.ker} := by
  ext y
  exact D.quotientMap_eq_iff_sub_mem_ker y x

/-- Under exact kernel equality, the only realizationally invisible
difference is the original zero-expansion subgroup. -/
theorem quotientMap_eq_iff_sub_mem_zeroSubgroup_of_exact_kernel
    (hexact : D.zeroSubgroup = D.modStableEval.ker)
    (x y : G ⧸ D.zeroSubgroup) :
    D.quotientMap x = D.quotientMap y ↔ x = y := by
  exact (D.quotientMap_injective_of_exact_kernel hexact).eq_iff

/-- Unit-case bijectivity after Condition F and unimodularity establish the
exact-kernel theorem. -/
theorem quotientMap_bijective_of_exact_kernel
    [CompactSpace (G ⧸ D.zeroSubgroup)]
    (hdense : DenseRange D.quotientMap)
    (hexact : D.zeroSubgroup = D.modStableEval.ker) :
    Function.Bijective D.quotientMap :=
  ⟨D.quotientMap_injective_of_exact_kernel hexact,
    D.quotientMap_surjective hdense⟩

/-- The unit-case CSY conclusion as an actual topological additive
isomorphism.  Continuity of the inverse is not retained as an additional
hypothesis: compactness of the source quotient and the Hausdorff lattice
quotient derive it from the constructed continuous bijection. -/
noncomputable def quotientContinuousAddEquiv_of_exact_kernel
    [CompactSpace (G ⧸ D.zeroSubgroup)]
    (hdense : DenseRange D.quotientMap)
    (hexact : D.zeroSubgroup = D.modStableEval.ker) :
    (G ⧸ D.zeroSubgroup) ≃ₜ+ (E ⧸ D.lattice) := by
  letI : IsClosed (D.lattice : Set E) := D.lattice_closed
  let e : (G ⧸ D.zeroSubgroup) ≃+ (E ⧸ D.lattice) :=
    AddEquiv.ofBijective D.quotientMap
      (D.quotientMap_bijective_of_exact_kernel hdense hexact)
  let h : (G ⧸ D.zeroSubgroup) ≃ₜ (E ⧸ D.lattice) :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (by
      change Continuous D.quotientMap
      exact D.continuous_quotientMap)
  exact ContinuousAddEquiv.mk' h (by
    intro x y
    change D.quotientMap (x + y) =
      D.quotientMap x + D.quotientMap y
    exact D.quotientMap.map_add x y)

/-- Package the constructed quotient map as the representation quotient used
by the compact-tile covering theorem. -/
def asRepresentationQuotient :
    RepresentationQuotient (G ⧸ D.zeroSubgroup) (E ⧸ D.lattice) where
  lattice := D.continuousQuotientMap.toAddMonoidHom.ker
  projection := D.continuousQuotientMap
  kernel_eq_lattice := rfl

end StableLatticeQuotientData

end StableLatticeQuotient
end Foundations.Substitutions.Geometry
