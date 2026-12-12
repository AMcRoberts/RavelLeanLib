import Mathlib
import Foundations.Substitutions.Geometry.ConstantDegree

/-! Approximation inside completed subtiles survives removal of finitely many
short prefix addresses. This is the topological step used to place a finite
geometric patch away from the beginning of its witnessing substitution word. -/
namespace Foundations.Substitutions.Geometry

/-- The existing contraction/slab argument supplies perfectness of the
representation space; it is not an extra regularity hypothesis on a row. -/
theorem SelfReplicatingTiling.perfectSpace
    {T Label Edge Carrier : Type*} [NormedAddCommGroup T]
    [Fintype Label] [DecidableEq Label] [Fintype Edge] [AddCommGroup Carrier]
    (S : SelfReplicatingTiling T Label Edge Carrier) : PerfectSpace T := by
  constructor
  intro point _
  apply accPt_iff_nhds.mpr
  intro neighborhood contains
  obtain ⟨radius, positive, included⟩ := Metric.mem_nhds_iff.mp contains
  obtain ⟨displacement, nonzero, small⟩ := S.nondisc radius positive
  refine ⟨point+displacement, ⟨included ?_, Set.mem_univ _⟩, ?_⟩
  · change dist (point+displacement) point < radius
    simpa [dist_eq_norm] using small
  · intro same
    have : displacement = 0 := add_left_cancel (same.trans (add_zero point).symm)
    exact nonzero this

variable {X : Type*} [TopologicalSpace X] [T1Space X] [PerfectSpace X]

/-- Deleting a finite exceptional set does not remove interior points from
an exact set's closure. No density or legality conclusion is assumed here. -/
theorem interior_closure_subset_closure_remove_finite (addresses excluded : Set X)
    (finite : excluded.Finite) :
    interior (closure addresses) ⊆ closure (addresses \ excluded) := by
  intro point inside
  apply mem_closure_iff.mpr
  intro neighborhood openNeighborhood contains
  let region := neighborhood ∩ interior (closure addresses)
  have openRegion : IsOpen region := openNeighborhood.inter isOpen_interior
  have inRegion : point ∈ region := ⟨contains, inside⟩
  have infiniteRegion : region.Infinite :=
    Set.Infinite.of_accPt (openRegion.preperfect point inRegion)
  have notExcluded : ¬ region ⊆ excluded := by
    intro subset
    exact infiniteRegion (finite.subset subset)
  obtain ⟨other, inOther, outside⟩ := Set.not_subset.mp notExcluded
  have openRemaining : IsOpen (region \ excluded) := openRegion.sdiff finite.isClosed
  have otherClosure : other ∈ closure addresses := interior_subset inOther.2
  obtain ⟨address, present, exact⟩ := mem_closure_iff.mp otherClosure
    (region \ excluded) openRemaining ⟨inOther, outside⟩
  exact ⟨address, present.1.1, ⟨exact, present.2⟩⟩

end Foundations.Substitutions.Geometry
