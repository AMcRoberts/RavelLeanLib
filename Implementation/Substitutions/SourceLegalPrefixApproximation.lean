import Implementation.Substitutions.SourceModelTiling
import Foundations.Substitutions.Geometry.LegalPrefixApproximation

/-! Exact legal prefix approximation in the actual relative representation
space. This connects the completed subtile used by the geometric partition to
its source prefix witnesses; no physical language condition is taken as input. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization

/-- The exact weighted address belongs to the already-constructed return carrier. -/
def prefixReturnVector (p : ParrySourceParam) (address : StrandLattice (Fin p.scan.N)) : PQ p :=
  ⟨Foundations.FiniteAdelicCarrier.Executable.rationalizeZVector p.rel.length
      (sourceWeightedBase p address), by
    refine ⟨0, address, ?_, rfl⟩
    rw [p.derived_returnLattice () ()]
    trivial⟩

/-- Prefix realization is exactly the geometric return-vector embedding. -/
theorem prefixReturnVector_point (p : ParrySourceParam)
    (address : StrandLattice (Fin p.scan.N)) :
    (pγ p (prefixReturnVector p address)).val = sourceMTPoint p address := by
  rw [sourceMTPoint_formula]
  apply Prod.ext
  · change powerBasisStableProjection p.domain _ = _
    congr 1
  · funext i
    change Foundations.Spectral.BetaPrimary.mk _ _ _ = Foundations.Spectral.BetaPrimary.mk _ _ _
    congr 1

noncomputable def relativeExactPrefixes (p : ParrySourceParam) (label : Fin p.scan.N) : Set (PT p) :=
  Subtype.val ⁻¹' (parryBoundary p).nativeQRealization.qImage label

theorem relativeExactPrefixes_image (p : ParrySourceParam) (label : Fin p.scan.N) :
    Subtype.val '' relativeExactPrefixes p label =
      (parryBoundary p).nativeQRealization.qImage label := by
  ext point
  constructor
  · rintro ⟨relative, present, rfl⟩
    exact present
  · rintro ⟨address, legal, rfl⟩
    refine ⟨⟨sourceMTPoint p address, sourceMTPoint_stable_kernel p address⟩, ?_, rfl⟩
    exact ⟨address, legal, rfl⟩

theorem ptile_eq_closure_relativeExactPrefixes (p : ParrySourceParam) (label : Fin p.scan.N) :
    ptile p label = closure (relativeExactPrefixes p label) := by
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    relativeExactPrefixes_image]
  rfl

/-- Points in the subtile whose return-vector height stays bounded.
These are precisely the finite exceptions relevant to a patch's left margin. -/
noncomputable def boundedHeightPoints (p : ParrySourceParam) (label : Fin p.scan.N)
    (height : ℝ) : Set (PT p) :=
  pγ p '' {q : PQ p | pγ p q ∈ ptile p label ∧ |pv p q| ≤ height}

theorem boundedHeightPoints_finite (p : ParrySourceParam) (label : Fin p.scan.N) (height : ℝ) :
    (boundedHeightPoints p label height).Finite := by
  obtain ⟨radius, bound⟩ := (ptile_compact p label).isBounded.exists_norm_le
  apply Set.Finite.image
  apply ((sourceTiling p).slab (max radius height)).subset
  intro address present
  exact ⟨(bound _ present.1).trans (le_max_left _ _),
    present.2.trans (le_max_right _ _)⟩

/-- Every interior geometric point remains approximable by exact legal
prefixes after any finite exceptional address set has been removed. -/
theorem interior_ptile_subset_prefix_closure_remove_finite (p : ParrySourceParam)
    (label : Fin p.scan.N) (excluded : Set (PT p)) (finite : excluded.Finite) :
    interior (ptile p label) ⊆ closure (relativeExactPrefixes p label \ excluded) := by
  letI : PerfectSpace (PT p) := (sourceTiling p).perfectSpace
  rw [ptile_eq_closure_relativeExactPrefixes]
  exact interior_closure_subset_closure_remove_finite _ excluded finite
/-- Interior points can be approximated by legal prefixes outside every
bounded-height exception set, uniformly for every checked source. -/
theorem interior_ptile_subset_unbounded_prefix_closure (p : ParrySourceParam)
    (label : Fin p.scan.N) (height : ℝ) :
    interior (ptile p label) ⊆
      closure (relativeExactPrefixes p label \ boundedHeightPoints p label height) :=
  interior_ptile_subset_prefix_closure_remove_finite p label _
    (boundedHeightPoints_finite p label height)

/-- The approximation is returned with its original legal address witness
and a height beyond the excluded margin, rather than just a dense-set assertion. -/
theorem exists_exact_prefix_beyond_height (p : ParrySourceParam) (label : Fin p.scan.N)
    (point : PT p) (inside : point ∈ interior (ptile p label)) (height : ℝ)
    (neighborhood : Set (PT p)) (openNeighborhood : IsOpen neighborhood)
    (contains : point ∈ neighborhood) :
    ∃ address : StrandLattice (Fin p.scan.N),
      address ∈ exactQ (parryBoundary p).substitution label ∧
      pγ p (prefixReturnVector p address) ∈ neighborhood ∧
      height < |pv p (prefixReturnVector p address)| := by
  have dense := interior_ptile_subset_unbounded_prefix_closure p label height inside
  obtain ⟨candidate, near, present, outside⟩ := mem_closure_iff.mp dense
    neighborhood openNeighborhood contains
  obtain ⟨address, legal, same⟩ := present
  have pointEq : pγ p (prefixReturnVector p address) = candidate := by
    apply Subtype.ext
    rw [prefixReturnVector_point]
    exact same
  refine ⟨address, legal, by simpa [pointEq] using near, ?_⟩
  apply lt_of_not_ge
  intro short
  apply outside
  refine ⟨prefixReturnVector p address, ?_, pointEq⟩
  refine ⟨?_, short⟩
  rw [pointEq, ptile_eq_closure_relativeExactPrefixes]
  exact subset_closure (show candidate ∈ relativeExactPrefixes p label from ⟨address, legal, same⟩)


end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
