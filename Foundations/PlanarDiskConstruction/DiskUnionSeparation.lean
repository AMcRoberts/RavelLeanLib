import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision
import Foundations.Homology.RelativeHomologyExcision
import Foundations.Homology.ExcisionSupportBundles
import Foundations.Homology.UnionIntersectionHomology
import Foundations.Homology.ReducedHomologyComponents
import Foundations.PolygonGeometry.Core
import Foundations.PlanarDiskConstruction.TverbergSeparation
import Foundations.Homology.SphereHomology
import Foundations.PlanarDiskConstruction.SchoenfliesDiskGluing
import Foundations.PlanarDiskConstruction.SiegelDiskData

/-!
# Finite disk-union assembly and planar Alexander-duality transfer

This file assembles finite sequences of glued closed-disk regions (via the
`EarGlueSchoenflies` gluing theorem), the relative Jordan–Schoenflies
extension contract, the arbitrary shared-arc disk union consumer, the
pure-algebra planar reduced-`H₀` transfer (an ordinary `H₀ ≅ ℤ × ℤ` witness
gives reduced `H₀ ≅ ℤ`), and the point-removal topology step that finishes
the planar Jordan/Schoenflies separation conclusion.
-/

namespace Sources.DiskUnionSeparation
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.RelativeHomologyExcision
open Foundations.Homology.ExcisionSupportBundles
open Foundations.Homology.UnionIntersectionHomology
open Foundations.Homology.ReducedHomologyComponents
open Foundations.PolygonGeometry.Core hiding qOrient
open Sources.TverbergSeparation
open Foundations.Homology.SphereHomology
open Foundations.PlanarDiskConstruction.SchoenfliesDiskGluing
open Sources.SiegelDiskData
open Classical Set Metric Topology RealInnerProductSpace


structure DiskUnionCertificate where
  region : Set (ℝ × ℝ)
  chart : Nonempty (region ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

def DiskUnionCertificate.singleton (S : Set (ℝ × ℝ))
    (hS : Nonempty (S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)) :
    DiskUnionCertificate :=
  { region := S, chart := hS }

def DiskUnionCertificate.attach
    (C : DiskUnionCertificate) (T : Set (ℝ × ℝ))
    (hT : Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : ∃ p q : ℝ × ℝ, p ≠ q ∧ C.region ∩ T = segment ℝ p q) :
    DiskUnionCertificate :=
  { region := C.region ∪ T
    chart := gluedDisksAreDisk_holds
      C.region T C.chart hT hshare }

theorem DiskUnionCertificate.attach_region
    (C : DiskUnionCertificate) (T : Set (ℝ × ℝ))
    (hT : Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : ∃ p q : ℝ × ℝ, p ≠ q ∧ C.region ∩ T = segment ℝ p q) :
    (C.attach T hT hshare).region = C.region ∪ T := rfl

theorem DiskUnionCertificate.attach_chart
    (C : DiskUnionCertificate) (T : Set (ℝ × ℝ))
    (hT : Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : ∃ p q : ℝ × ℝ, p ≠ q ∧ C.region ∩ T = segment ℝ p q) :
    Nonempty ((C.attach T hT hshare).region ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :=
  (C.attach T hT hshare).chart

def triangleDiskUnion (a b c d : ℝ × ℝ)
    (habc : 0 < orientR a b c)
    (hbcd : 0 < orientR b c d)
    (hshare : {x | pointInTriangleCCW a b c x} ∩
      {x | pointInTriangleCCW b c d x} = segment ℝ b c)
    (hbc : b ≠ c) : DiskUnionCertificate :=
  { region := {x | pointInTriangleCCW a b c x} ∪
      {x | pointInTriangleCCW b c d x}
    chart := earGlue_step_of_model
      gluedDisksAreDisk_holds habc
      (triangleRegion_homeomorph_closedBall hbcd)
      hshare hbc }

theorem triangleDiskUnion_chart (a b c d : ℝ × ℝ)
    (habc : 0 < orientR a b c)
    (hbcd : 0 < orientR b c d)
    (hshare : {x | pointInTriangleCCW a b c x} ∩
      {x | pointInTriangleCCW b c d x} = segment ℝ b c)
    (hbc : b ≠ c) :
    Nonempty ((triangleDiskUnion a b c d habc hbcd hshare hbc).region ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :=
  (triangleDiskUnion a b c d habc hbcd hshare hbc).chart

theorem triangleDiskUnion_region (a b c d : ℝ × ℝ)
    (habc : 0 < orientR a b c)
    (hbcd : 0 < orientR b c d)
    (hshare : {x | pointInTriangleCCW a b c x} ∩
      {x | pointInTriangleCCW b c d x} = segment ℝ b c)
    (hbc : b ≠ c) :
    (triangleDiskUnion a b c d habc hbcd hshare hbc).region =
      {x | pointInTriangleCCW a b c x} ∪
        {x | pointInTriangleCCW b c d x} := rfl

/-! ## Terminating finite disk-union sequences

The one-step certificate is lifted to a list-indexed object.  Its recursion is
on the list of pieces, and every extension records the exact seam used by the
gluing theorem.  This is the form suitable for an ear decomposition's finite
leaf list.
-/

def finiteRegion : List (Set (ℝ × ℝ)) → Set (ℝ × ℝ)
  | [] => ∅
  | S :: Ss => S ∪ finiteRegion Ss

lemma finiteRegion_append_single (xs : List (Set (ℝ × ℝ)))
    (T : Set (ℝ × ℝ)) :
    finiteRegion (xs ++ [T]) = finiteRegion xs ∪ T := by
  induction xs with
  | nil => simp [finiteRegion]
  | cons S xs ih =>
      simp only [List.cons_append, finiteRegion]
      rw [ih]
      simp only [Set.union_assoc]

structure DiskUnionSequence where
  pieces : List (Set (ℝ × ℝ))
  certificate : DiskUnionCertificate
  region_eq : certificate.region = finiteRegion pieces

def DiskUnionSequence.singleton (S : Set (ℝ × ℝ))
    (hS : Nonempty (S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)) :
    DiskUnionSequence :=
  { pieces := [S]
    certificate := DiskUnionCertificate.singleton S hS
    region_eq := by simp [finiteRegion, DiskUnionCertificate.singleton] }

def DiskUnionSequence.attach
    (C : DiskUnionSequence) (T : Set (ℝ × ℝ))
    (hT : Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : ∃ p q : ℝ × ℝ, p ≠ q ∧
      C.certificate.region ∩ T = segment ℝ p q) :
    DiskUnionSequence :=
  { pieces := C.pieces ++ [T]
    certificate := C.certificate.attach T hT hshare
    region_eq := by
      rw [DiskUnionCertificate.attach_region, C.region_eq,
        finiteRegion_append_single] }

theorem DiskUnionSequence.region
    (C : DiskUnionSequence) :
    C.certificate.region = finiteRegion C.pieces := C.region_eq

theorem DiskUnionSequence.chart
    (C : DiskUnionSequence) :
    Nonempty (finiteRegion C.pieces ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) := by
  rw [← C.region_eq]
  exact C.certificate.chart

theorem DiskUnionSequence.attach_chart
    (C : DiskUnionSequence) (T : Set (ℝ × ℝ))
    (hT : Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : ∃ p q : ℝ × ℝ, p ≠ q ∧
      C.certificate.region ∩ T = segment ℝ p q) :
    Nonempty (finiteRegion (C.pieces ++ [T]) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) := by
  exact (C.attach T hT hshare).chart

theorem DiskUnionSequence.pieces_strictly_grow
    (C : DiskUnionSequence) (T : Set (ℝ × ℝ))
    (hT : Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : ∃ p q : ℝ × ℝ, p ≠ q ∧
      C.certificate.region ∩ T = segment ℝ p q) :
    (C.attach T hT hshare).pieces.length = C.pieces.length + 1 := by
  simp [DiskUnionSequence.attach]

def diskUnionSequenceOfPair
    (S T : Set (ℝ × ℝ))
    (hS : Nonempty (S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hT : Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : ∃ p q : ℝ × ℝ, p ≠ q ∧ S ∩ T = segment ℝ p q) :
    DiskUnionSequence :=
  (DiskUnionSequence.singleton S hS).attach T hT hshare

theorem diskUnionSequenceOfPair_chart
    (S T : Set (ℝ × ℝ))
    (hS : Nonempty (S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hT : Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : ∃ p q : ℝ × ℝ, p ≠ q ∧ S ∩ T = segment ℝ p q) :
    Nonempty (finiteRegion (diskUnionSequenceOfPair S T hS hT hshare).pieces ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :=
  (diskUnionSequenceOfPair S T hS hT hshare).chart

/-! ## Homological separation conclusion

The homology route separates the algebraic component-count theorem from the
geometric common-boundary theorem.  This package records that exact split and
then assembles the public Jordan separation conclusion when both native
inputs are present.
-/


def reducedH0RankOneImpliesTwoComponents : Prop :=
  ∀ K : Set (ℝ × ℝ),
    ComplementReducedH0RankOne K → HasTwoConnectedComplementRegions K

theorem reducedH0RankOneImpliesTwoComponents_holds :
    reducedH0RankOneImpliesTwoComponents := by
  intro K hK
  exact hasTwoConnectedComplementRegions_of_reducedZero_equiv_Z K hK










/-! ## Relative Jordan--Schoenflies extension contract

The global extension statement is kept separate from the disk-union theorem.
This is the exact source-facing contract: a boundary homeomorphism is extended
to a homeomorphism of the whole plane, with pointwise agreement on the source
boundary.  The contract is a consumer target, not a disguised assertion that
an arbitrary boundary map has already been constructed.
-/

structure RelativeBoundaryHomeomorphism where
  source : Set (ℝ × ℝ)
  target : Set (ℝ × ℝ)
  map : source ≃ₜ target

def RelativeBoundaryHomeomorphism.sourceMap
    (e : RelativeBoundaryHomeomorphism) : e.source → e.target :=
  e.map

def RelativeBoundaryHomeomorphism.targetMap
    (e : RelativeBoundaryHomeomorphism) : e.target → e.source :=
  e.map.symm

structure PlaneExtensionWitness (e : RelativeBoundaryHomeomorphism) where
  extension : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  agrees : ∀ x : e.source,
    extension x = (e.map x : ℝ × ℝ)


theorem PlaneExtensionWitness.agrees_on_source
    {e : RelativeBoundaryHomeomorphism}
    (W : PlaneExtensionWitness e) (x : e.source) :
    W.extension x = (e.map x : ℝ × ℝ) :=
  W.agrees x

def jordanSchoenfliesDataRelativeBoundary
    (D : JordanSchoenfliesData) : RelativeBoundaryHomeomorphism :=
  { source := D.source_boundary
    target := D.target_boundary
    map := D.boundary_homeomorph }

structure SchoenfliesWitnessInput (D : JordanSchoenfliesData) where
  plane_extension : PlaneExtensionWitness (jordanSchoenfliesDataRelativeBoundary D)

theorem SchoenfliesWitnessInput.to_conclusion
    {D : JordanSchoenfliesData} (I : SchoenfliesWitnessInput D) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      ∀ x : D.source_boundary, F x = (D.boundary_homeomorph x : ℝ × ℝ) := by
  refine ⟨I.plane_extension.extension, ?_⟩
  intro x
  exact I.plane_extension.agrees x




structure DiskExtensionInput where
  boundary : RelativeBoundaryHomeomorphism
  sourceDisk : boundary.source ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1
  targetDisk : boundary.target ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1
  sourceRegion : Set (ℝ × ℝ)
  targetRegion : Set (ℝ × ℝ)
  sourceContainsBoundary : boundary.source ⊆ sourceRegion
  targetContainsBoundary : boundary.target ⊆ targetRegion

def DiskExtensionInput.boundaryMap
    (D : DiskExtensionInput) : RelativeBoundaryHomeomorphism :=
  D.boundary

theorem DiskExtensionInput.boundaryMap_source
    (D : DiskExtensionInput) :
    D.boundaryMap.source = D.boundary.source := rfl

theorem DiskExtensionInput.boundaryMap_target
    (D : DiskExtensionInput) :
    D.boundaryMap.target = D.boundary.target := rfl

def PlaneExtensionOfDiskInput (D : DiskExtensionInput) : Prop :=
  Nonempty (PlaneExtensionWitness D.boundary)

theorem planeExtensionOfDiskInput_of_witness
    (D : DiskExtensionInput) (W : PlaneExtensionWitness D.boundary) :
    PlaneExtensionOfDiskInput D :=
  ⟨W⟩

theorem planeExtensionOfDiskInput_agreement
    (D : DiskExtensionInput) (hD : PlaneExtensionOfDiskInput D) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      ∀ x : D.boundary.source, F x = (D.boundary.map x : ℝ × ℝ) := by
  obtain ⟨W⟩ := hD
  exact ⟨W.extension, W.agrees⟩

/-! ## Arbitrary shared-arc disk union

The two disk charts and the exact intersection equation in
`BoundaryArcRequest` already determine the union chart through the native
JCT gluing theorem.  This is the arbitrary-disk consumer; no polygonal
approximation is substituted for the given embedded boundary arc.
-/

theorem boundaryArcRequest_union_closedDisk (r : BoundaryArcRequest) :
    Nonempty ((r.S ∪ r.T : Set (ℝ × ℝ)) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) := by
  exact gluedDisksAreDisk_holds
    r.S r.T r.leftDisk r.rightDisk
    ⟨r.p, r.q, r.p_ne_q, r.sharedSegment⟩

theorem boundaryArcWitness_union_closedDisk {r : BoundaryArcRequest}
    (w : BoundaryArcWitness r) :
    Nonempty ((r.S ∪ r.T : Set (ℝ × ℝ)) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) := by
  exact gluedDisksAreDisk_holds
    r.S r.T ⟨w.leftChart⟩ ⟨w.rightChart⟩
    ⟨r.p, r.q, r.p_ne_q, r.sharedSegment⟩

theorem boundaryArcRequest_union_compact (r : BoundaryArcRequest)
    (hS : IsCompact r.S) (hT : IsCompact r.T) :
    IsCompact (r.S ∪ r.T) :=
  hS.union hT

structure BoundaryArcUnionExport (r : BoundaryArcRequest) where
  union : Set (ℝ × ℝ)
  chart : Nonempty (union ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)
  left_subset : r.S ⊆ union
  right_subset : r.T ⊆ union

def boundaryArcUnionExport (r : BoundaryArcRequest) : BoundaryArcUnionExport r :=
  { union := r.S ∪ r.T
    chart := boundaryArcRequest_union_closedDisk r
    left_subset := Set.subset_union_left
    right_subset := Set.subset_union_right }

theorem BoundaryArcUnionExport.union_eq (r : BoundaryArcRequest) :
    (boundaryArcUnionExport r).union = r.S ∪ r.T := rfl

theorem BoundaryArcUnionExport.has_chart (r : BoundaryArcRequest) :
    Nonempty ((boundaryArcUnionExport r).union ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :=
  (boundaryArcUnionExport r).chart

theorem BoundaryArcUnionExport.left_in_union (r : BoundaryArcRequest) :
    r.S ⊆ (boundaryArcUnionExport r).union :=
  (boundaryArcUnionExport r).left_subset

theorem BoundaryArcUnionExport.right_in_union (r : BoundaryArcRequest) :
    r.T ⊆ (boundaryArcUnionExport r).union :=
  (boundaryArcUnionExport r).right_subset

/-! ## Alexander-duality output contract

/-! **Plain-language purpose of this block.**
Alexander duality is the algebraic bridge from a compact subset of a sphere to the topology of its
complement. For an embedded circle, its one-dimensional homology becomes reduced H₀ of the
complement, which is exactly the invariant that counts components after removing the global base
copy of ℤ.
-/

The homology calculation has a precise source-facing output: an equivalence
between reduced degree-zero homology of the complement and `ℤ`.  This contract
keeps that output separate from the geometric boundary-refinement step and
lets the Siegel consumer use the component theorem immediately.
-/
structure AlexanderDualityComplementWitness (K : Set (ℝ × ℝ)) where
  reducedH0 : Nonempty (reducedZero (planarComplement K) ≃ₗ[ℤ] ℤ)

structure JordanCurveAlexanderDualityInput (J : JordanCurveInput) where
  reduced_h0 : Nonempty
    (reducedZero (planarComplement J.carrier) ≃ₗ[ℤ] ℤ)

theorem JordanCurveAlexanderDualityInput.toWitness
    {J : JordanCurveInput} (I : JordanCurveAlexanderDualityInput J) :
    AlexanderDualityComplementWitness J.carrier :=
  { reducedH0 := I.reduced_h0 }

theorem JordanCurveAlexanderDualityInput.two_components
    {J : JordanCurveInput} (I : JordanCurveAlexanderDualityInput J) :
    HasTwoConnectedComplementRegions J.carrier :=
  hasTwoConnectedComplementRegions_of_reducedZero_equiv_Z J.carrier I.reduced_h0

theorem AlexanderDualityComplementWitness.two_components
    {K : Set (ℝ × ℝ)} (W : AlexanderDualityComplementWitness K) :
    HasTwoConnectedComplementRegions K :=
  hasTwoConnectedComplementRegions_of_reducedZero_equiv_Z K W.reducedH0











/-! ## Rational edge algebra

The crossing and cellulation layers share these exact endpoint and symmetry
facts. Keeping them together prevents a later parity proof from silently
changing the half-open edge convention.
-/
section RationalEdgeAlgebra


theorem qClosedSegmentMember_source (a b : QPt) :
    qClosedSegmentMember a b a = true := by
  simp [qClosedSegmentMember, qOrient]

def qEdgeOrientationTable (vs : List QPt) :
    List (Nat × ℚ) :=
  let center : QPt :=
    if vs.isEmpty then (0, 0) else
      let total := vs.foldl (fun z p => (z.1 + p.1, z.2 + p.2)) (0, 0)
      (total.1 / (vs.length : ℚ), total.2 / (vs.length : ℚ))
  (List.range vs.length).map (fun i =>
    (i, qOrient (qEdge vs i).1 (qEdge vs i).2
      center))

def qEdgeOrientationPool :
    List (List QPt × List (Nat × ℚ)) :=
  qCellulationPool.map (fun vs => (vs, qEdgeOrientationTable vs))

theorem qEdgeOrientationPool_nonempty : qEdgeOrientationPool ≠ [] := by
  simp [qEdgeOrientationPool, qCellulationPool]

theorem qEdgeOrientationTable_length (vs : List QPt) :
    (qEdgeOrientationTable vs).length = vs.length := by
  simp [qEdgeOrientationTable]




structure QRayCrossingWitness where
  polygon : List QPt
  sample : QPt
  edgeIndices : List Nat
  parity : Nat
  deriving Repr

def qRayCrossingWitnessOf (vs : List QPt)
    (p : QPt) : QRayCrossingWitness :=
  { polygon := vs
    sample := p
    edgeIndices := (List.range vs.length).filter (fun i =>
      qUpwardRayCrosses p (qEdge vs i).1 (qEdge vs i).2)
    parity := qUpwardParity vs p }

def qRayCrossingWitnessPool : List QRayCrossingWitness :=
  qCellulationPool.flatMap (fun vs =>
    qUpwardSamples.map (qRayCrossingWitnessOf vs))

theorem qRayCrossingWitnessPool_nonempty : qRayCrossingWitnessPool ≠ [] := by
  simp [qRayCrossingWitnessPool, qCellulationPool, qUpwardSamples]

theorem qRayCrossingWitnessOf_parity_lt_two
    (vs : List QPt)
    (p : QPt) :
    (qRayCrossingWitnessOf vs p).parity < 2 := by
  exact qUpwardParity_lt_two vs p

/-! ## Constructive chart payload for the disk-gluing interface

/-! **Plain-language purpose of this block.**
This block makes precise the picture of gluing disks along boundary arcs. Lean needs explicit maps
and proofs that the shared seam is respected, interiors do not collide incorrectly, and the
resulting space is homeomorphic to a closed disk.
-/

The indexed Siegel layer should pass actual charts whenever it has them.  This
payload stores homeomorphisms rather than `Nonempty` wrappers.  The abstract
JCT gluing consumer is the only place where a proposition-valued chart is
selected; the source-facing payload itself contains the chart data.
-/
structure ConstructiveDiskChart where
  carrier : Set (ℝ × ℝ)
  chart : carrier ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1

structure ConstructiveSharedArc where
  left : ConstructiveDiskChart
  right : ConstructiveDiskChart
  p : ℝ × ℝ
  q : ℝ × ℝ
  p_ne_q : p ≠ q
  shared : left.carrier ∩ right.carrier = segment ℝ p q

def BoundaryArcRequest.withCharts
    (r : BoundaryArcRequest)
    (leftChart : r.S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)
    (rightChart : r.T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :
    ConstructiveSharedArc :=
  { left := { carrier := r.S, chart := leftChart }
    right := { carrier := r.T, chart := rightChart }
    p := r.p
    q := r.q
    p_ne_q := r.p_ne_q
    shared := r.sharedSegment }

def ConstructiveSharedArc.toBoundaryArcRequest
    (A : ConstructiveSharedArc) : BoundaryArcRequest :=
  { S := A.left.carrier
    T := A.right.carrier
    p := A.p
    q := A.q
    p_ne_q := A.p_ne_q
    leftDisk := ⟨A.left.chart⟩
    rightDisk := ⟨A.right.chart⟩
    sharedSegment := A.shared }

theorem ConstructiveSharedArc.toBoundaryArcRequest_sets
    (A : ConstructiveSharedArc) :
    (A.toBoundaryArcRequest).S = A.left.carrier ∧
      (A.toBoundaryArcRequest).T = A.right.carrier := ⟨rfl, rfl⟩

theorem BoundaryArcRequest.withCharts_to_request
    (r : BoundaryArcRequest)
    (leftChart : r.S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)
    (rightChart : r.T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :
    (BoundaryArcRequest.withCharts
      r leftChart rightChart).toBoundaryArcRequest = r := by
  cases r
  rfl

theorem ConstructiveSharedArc.leftDisk
    (A : ConstructiveSharedArc) : Nonempty
      (A.left.carrier ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :=
  ⟨A.left.chart⟩

theorem ConstructiveSharedArc.rightDisk
    (A : ConstructiveSharedArc) : Nonempty
      (A.right.carrier ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :=
  ⟨A.right.chart⟩

theorem ConstructiveSharedArc.left_frontier
    (A : ConstructiveSharedArc) :
    segment ℝ A.p A.q ⊆ frontier A.left.carrier := by
  exact (segment_subset_frontier A.left.chart A.right.chart
    A.p_ne_q A.shared).1

theorem ConstructiveSharedArc.right_frontier
    (A : ConstructiveSharedArc) :
    segment ℝ A.p A.q ⊆ frontier A.right.carrier := by
  exact (segment_subset_frontier A.left.chart A.right.chart
    A.p_ne_q A.shared).2

structure ConstructiveDiskGlue (A : ConstructiveSharedArc) where
  carrier : Set (ℝ × ℝ)
  carrier_eq : carrier = A.left.carrier ∪ A.right.carrier
  chart : carrier ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1
  left_subset : A.left.carrier ⊆ carrier
  right_subset : A.right.carrier ⊆ carrier

def constructiveDiskGlueOfChart (A : ConstructiveSharedArc)
    (chart : (A.left.carrier ∪ A.right.carrier : Set (ℝ × ℝ)) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :
    ConstructiveDiskGlue A :=
  { carrier := A.left.carrier ∪ A.right.carrier
    carrier_eq := rfl
    chart := chart
    left_subset := Set.subset_union_left
    right_subset := Set.subset_union_right }

theorem constructiveDiskGlue_exists
    (A : ConstructiveSharedArc)
    (hJ : GluedDisksAreDisk) :
    Nonempty (ConstructiveDiskGlue A) := by
  let h := hJ A.left.carrier A.right.carrier
    A.leftDisk A.rightDisk ⟨A.p, A.q, A.p_ne_q, A.shared⟩
  exact ⟨constructiveDiskGlueOfChart A (Classical.choice h)⟩

theorem constructiveDiskGlueOfChart_union
    (A : ConstructiveSharedArc)
    (chart : (A.left.carrier ∪ A.right.carrier : Set (ℝ × ℝ)) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :
    (constructiveDiskGlueOfChart A chart).carrier =
      A.left.carrier ∪ A.right.carrier := rfl

theorem constructiveDiskGlueOfChart_left
    (A : ConstructiveSharedArc)
    (chart : (A.left.carrier ∪ A.right.carrier : Set (ℝ × ℝ)) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :
    A.left.carrier ⊆ (constructiveDiskGlueOfChart A chart).carrier :=
  (constructiveDiskGlueOfChart A chart).left_subset

theorem constructiveDiskGlueOfChart_right
    (A : ConstructiveSharedArc)
    (chart : (A.left.carrier ∪ A.right.carrier : Set (ℝ × ℝ)) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :
    A.right.carrier ⊆ (constructiveDiskGlueOfChart A chart).carrier :=
  (constructiveDiskGlueOfChart A chart).right_subset

def constructiveDiskGlueOfChart_chart
    (A : ConstructiveSharedArc)
    (chart : (A.left.carrier ∪ A.right.carrier : Set (ℝ × ℝ)) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :
    (constructiveDiskGlueOfChart A chart).carrier ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1 :=
  (constructiveDiskGlueOfChart A chart).chart

/-! The raw witness type records image equality, but does not by itself record
that the chosen parameterizations land on the chart images.  This coherent
variant exposes exactly that missing computational datum and makes the image
identities usable without any choice principle. -/
structure CoherentBoundaryArcWitness (r : BoundaryArcRequest) where
  base : BoundaryArcWitness r
  leftParam_hits : ∀ t, ∃ x : r.S,
    x.val ∈ segment ℝ r.p r.q ∧ base.leftChart x = base.leftParam t
  rightParam_hits : ∀ t, ∃ x : r.T,
    x.val ∈ segment ℝ r.p r.q ∧ base.rightChart x = base.rightParam t

def CoherentBoundaryArcWitness.toConstructiveSharedArc
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    ConstructiveSharedArc :=
  { left := { carrier := r.S, chart := w.base.leftChart }
    right := { carrier := r.T, chart := w.base.rightChart }
    p := r.p
    q := r.q
    p_ne_q := r.p_ne_q
    shared := r.sharedSegment }

theorem CoherentBoundaryArcWitness.toConstructiveSharedArc_request
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    w.toConstructiveSharedArc.toBoundaryArcRequest = r := by
  cases r
  rfl

theorem CoherentBoundaryArcWitness.leftArc_eq_chart_image
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    w.base.leftArc = w.base.leftChart '' leftSegmentPreimage r := by
  ext z
  constructor
  · intro hz
    have hz' : z ∈ Set.range w.base.leftParam := by
      rw [w.base.leftParam_image]
      exact hz
    rcases hz' with ⟨t, ht⟩
    rcases w.leftParam_hits t with ⟨x, hx, hchart⟩
    refine ⟨x, hx, ?_⟩
    exact hchart.trans ht
  · rintro ⟨x, hx, rfl⟩
    change x.val ∈ segment ℝ r.p r.q at hx
    exact (w.base.leftArc_preimage x).mp hx

theorem CoherentBoundaryArcWitness.rightArc_eq_chart_image
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    w.base.rightArc = w.base.rightChart '' rightSegmentPreimage r := by
  ext z
  constructor
  · intro hz
    have hz' : z ∈ Set.range w.base.rightParam := by
      rw [w.base.rightParam_image]
      exact hz
    rcases hz' with ⟨t, ht⟩
    rcases w.rightParam_hits t with ⟨x, hx, hchart⟩
    refine ⟨x, hx, ?_⟩
    exact hchart.trans ht
  · rintro ⟨x, hx, rfl⟩
    change x.val ∈ segment ℝ r.p r.q at hx
    exact (w.base.rightArc_preimage x).mp hx

theorem CoherentBoundaryArcWitness.leftArc_nonempty
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    w.base.leftArc.Nonempty := by
  rw [← w.base.leftParam_image]
  exact Set.range_nonempty w.base.leftParam

theorem CoherentBoundaryArcWitness.rightArc_nonempty
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    w.base.rightArc.Nonempty := by
  rw [← w.base.rightParam_image]
  exact Set.range_nonempty w.base.rightParam

def CoherentBoundaryArcWitness.toGeneratedData
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    GeneratedBoundaryArcData r where
  leftChart := w.base.leftChart
  rightChart := w.base.rightChart
  leftArc := w.base.leftArc
  rightArc := w.base.rightArc
  leftArc_generated :=
    w.leftArc_eq_chart_image
  rightArc_generated :=
    w.rightArc_eq_chart_image
  leftEndpoint := by
    rw [w.leftArc_eq_chart_image]
    refine ⟨⟨r.p, ?_⟩, ?_, rfl⟩
    · have hp : r.p ∈ r.S ∩ r.T := by
        rw [r.sharedSegment]
        exact left_mem_segment ℝ r.p r.q
      exact hp.1
    · change r.p ∈ segment ℝ r.p r.q
      exact left_mem_segment ℝ r.p r.q
  rightEndpoint := by
    rw [w.rightArc_eq_chart_image]
    refine ⟨⟨r.p, ?_⟩, ?_, rfl⟩
    · have hp : r.p ∈ r.S ∩ r.T := by
        rw [r.sharedSegment]
        exact left_mem_segment ℝ r.p r.q
      exact hp.2
    · change r.p ∈ segment ℝ r.p r.q
      exact left_mem_segment ℝ r.p r.q

theorem CoherentBoundaryArcWitness.toGeneratedData_charts
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    (w.toGeneratedData).leftChart = w.base.leftChart ∧
      (w.toGeneratedData).rightChart = w.base.rightChart := ⟨rfl, rfl⟩

theorem CoherentBoundaryArcWitness.toGeneratedData_arcs
    {r : BoundaryArcRequest} (w : CoherentBoundaryArcWitness r) :
    (w.toGeneratedData).leftArc = w.base.leftArc ∧
      (w.toGeneratedData).rightArc = w.base.rightArc := ⟨rfl, rfl⟩

end RationalEdgeAlgebra

/-! ## Planar reduced-H₀ algebra: an ordinary-H₀-rank-two witness gives reduced H₀ ≅ ℤ

This is the pure-algebra half of Strickland 21.3 ("planar transfer"): given ANY
topological space with ordinary `H₀ ≅ ℤ × ℤ`, its reduced `H₀` is `≅ ℤ`.  Combined with
`sphereEmbeddedCircleComplementHomology` (already proven, sphere case) plus a point-removal topology step (still open — see
comment below), this closes the planar reduced-H₀ theorem.  No geometry appears below; it is a self-contained
commutative-algebra fact about a surjective ℤ-linear map `ℤ × ℤ → ℤ`. -/

open Function

/-- A ℤ-linear surjection `ℤ × ℤ → ℤ` has kernel linearly equivalent to `ℤ`. -/
theorem ker_surj_prod_int_equiv_int (φ : (ℤ × ℤ) →ₗ[ℤ] ℤ) (hφ : Surjective φ) :
    Nonempty (LinearMap.ker φ ≃ₗ[ℤ] ℤ) := by
  classical
  set a : ℤ := φ (1, 0) with ha
  set b : ℤ := φ (0, 1) with hb
  have hab : IsCoprime a b := by
    obtain ⟨x, hx⟩ := hφ 1
    have hx1 : x = x.1 • ((1,0) : ℤ × ℤ) + x.2 • ((0,1) : ℤ × ℤ) := by
      ext <;> simp
    have hxeq : x.1 * a + x.2 * b = 1 := by
      rw [hx1, map_add, map_smul, map_smul] at hx
      simpa [ha, hb, smul_eq_mul] using hx
    exact ⟨x.1, x.2, by linarith [hxeq]⟩
  -- kernel is exactly the ℤ-span of (b, -a)
  refine ⟨(LinearEquiv.ofBijective
    (LinearMap.codRestrict (LinearMap.ker φ)
      (LinearMap.toSpanSingleton ℤ (ℤ × ℤ) (b, -a)) ?_) ?_).symm⟩
  · intro k
    show φ (k • (b, -a)) = 0
    rw [map_smul]
    have : φ (b, -a) = 0 := by
      have hbma : (b, -a) = b • ((1,0):ℤ×ℤ) + (-a) • ((0,1):ℤ×ℤ) := by ext <;> simp
      rw [hbma, map_add, map_smul, map_smul, ← ha, ← hb, smul_eq_mul, smul_eq_mul]
      ring
    rw [this, smul_zero]
  · constructor
    · intro k1 k2 hk
      have hk' : k1 • (b, -a) = k2 • (b, -a) := Subtype.ext_iff.mp hk
      obtain ⟨u, v, huv⟩ := hab
      have h1 : k1 * b = k2 * b := by
        have := congrArg Prod.fst hk'
        simpa [smul_eq_mul] using this
      have h2 : k1 * (-a) = k2 * (-a) := by
        have := congrArg Prod.snd hk'
        simpa [smul_eq_mul] using this
      have h2' : k1 * a = k2 * a := by linarith
      have hz : (k1 - k2) * (u * a + v * b) = 0 := by linear_combination u * h2' + v * h1
      rw [huv, mul_one] at hz
      omega
    · rintro ⟨⟨m, n⟩, hmn⟩
      have hmn0 : φ (m, n) = 0 := hmn
      obtain ⟨u, v, huv⟩ := hab
      refine ⟨m * v - n * u, ?_⟩
      apply Subtype.ext
      show (m * v - n * u) • (b, -a) = (m, n)
      have hφmn : m * a + n * b = 0 := by
        have hmn1 : (m, n) = m • ((1,0):ℤ×ℤ) + n • ((0,1):ℤ×ℤ) := by ext <;> simp
        rw [hmn1, map_add, map_smul, map_smul] at hmn0
        simpa [ha, hb, smul_eq_mul] using hmn0
      ext
      · show (m * v - n * u) * b = m
        linear_combination m * huv - u * hφmn
      · show (m * v - n * u) * (-a) = n
        linear_combination n * huv - v * hφmn

/-- The topological packaging: any space whose ordinary `H₀` is `ℤ × ℤ` has reduced
`H₀ ≅ ℤ`.  Reuses `descendedAugmentation`'s surjectivity (always true, `X` need not even
be assumed nonempty here — a surjective linear map out of `Homology 0 X` transports along
`eK` regardless) and the pure-algebra kernel computation above. -/
theorem reducedZero_equiv_int_of_homology0_equiv_prod_int
    {X : Type*} [TopologicalSpace X] [Nonempty X]
    (eK : Homology 0 X ≃ₗ[ℤ] (ℤ × ℤ)) :
    Nonempty (reducedZero X ≃ₗ[ℤ] ℤ) := by
  classical
  set φ : (ℤ × ℤ) →ₗ[ℤ] ℤ := (descendedAugmentation (X := X)).comp eK.symm.toLinearMap
    with hφdef
  have hφsurj : Function.Surjective φ := by
    intro n
    obtain ⟨z, hz⟩ := descendedAugmentation_surjective (X := X) n
    exact ⟨eK z, by simp [hφdef, hz]⟩
  obtain ⟨eKer⟩ := ker_surj_prod_int_equiv_int φ hφsurj
  refine ⟨(?_ : reducedZero X ≃ₗ[ℤ] LinearMap.ker φ).trans eKer⟩
  -- `reducedZero X = ker(descendedAugmentation)` transports along `eK` to `ker φ`.
  refine LinearEquiv.ofLinearMap
    (LinearMap.codRestrict (LinearMap.ker φ)
      ((eK : Homology 0 X →ₗ[ℤ] ℤ × ℤ).comp (reducedZero X).subtype) ?_)
    (LinearMap.codRestrict (reducedZero X)
      (eK.symm.toLinearMap.comp (LinearMap.ker φ).subtype) ?_)
    ?_ ?_
  · rintro ⟨z, hz⟩
    show φ (eK z) = 0
    simp only [hφdef, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    exact hz
  · rintro ⟨w, hw⟩
    show descendedAugmentation (eK.symm w) = 0
    have : φ w = 0 := hw
    simpa [hφdef] using this
  · apply LinearMap.ext; rintro ⟨z, hz⟩
    apply Subtype.ext
    simp
  · apply LinearMap.ext; rintro ⟨w, hw⟩
    apply Subtype.ext
    simp

structure PlanarComplementHomologyInput (K : Set (ℝ × ℝ)) where
  complement_nonempty : (planarComplement K).Nonempty
  h0_equiv : Nonempty
    (Homology 0 ↥(planarComplement K) ≃ₗ[ℤ] (ℤ × ℤ))

theorem PlanarComplementHomologyInput.reduced_h0
    {K : Set (ℝ × ℝ)} (I : PlanarComplementHomologyInput K) :
    Nonempty (reducedZero (planarComplement K) ≃ₗ[ℤ] ℤ) := by
  letI : Nonempty (planarComplement K) := I.complement_nonempty.to_subtype
  obtain ⟨e⟩ := I.h0_equiv
  exact reducedZero_equiv_int_of_homology0_equiv_prod_int e

/-! Boundary maps of embedded closed disks extend over their disks.
The construction uses the existing planar invariance-of-domain theorem and
Alexander's radial extension. No disk-extension witness is an input.
This is a relative disk theorem; extending over the exterior is a separate
ambient Schoenflies problem.
-/

open RadialBoundaryExtension

theorem embeddedDisk_isClosed {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) : IsClosed S := by
  have hc : IsCompact (Set.range (fun z : StandardDisk =>
      (e.symm z : ℝ × ℝ))) :=
    isCompact_range (continuous_subtype_val.comp e.symm.continuous)
  have hr : Set.range (fun z : StandardDisk =>
      (e.symm z : ℝ × ℝ)) = S := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (e.symm z).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  rw [hr] at hc
  exact hc.isClosed

theorem embeddedDisk_sphere_preimage_frontier {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (x : S)
    (hx : (e x : ℝ × ℝ) ∈ Sphere) :
    (x : ℝ × ℝ) ∈ frontier S := by
  rw [frontier, Set.mem_diff, (embeddedDisk_isClosed e).closure_eq]
  refine ⟨x.property, ?_⟩
  intro hxi
  let f : interior S → ℝ × ℝ := fun y =>
    (e ⟨y.val, interior_subset y.property⟩ : ℝ × ℝ)
  have hf : Continuous f := by
    exact continuous_subtype_val.comp (e.continuous.comp
      (continuous_subtype_val.subtype_mk _))
  have hi : Function.Injective f := by
    intro y z h
    have he := e.injective (Subtype.ext h)
    have hval := congrArg Subtype.val he
    exact Subtype.ext hval
  have ho : IsOpen (f '' Set.univ) :=
    planarIoD isOpen_interior f hf hi
  have hs : f '' Set.univ ⊆ StandardDisk := by
    rintro _ ⟨y, _, rfl⟩
    exact (e ⟨y.val, interior_subset y.property⟩).property
  have hm : (e x : ℝ × ℝ) ∈ f '' Set.univ :=
    ⟨⟨x.val, hxi⟩, Set.mem_univ _, rfl⟩
  have hb := interior_maximal hs ho hm
  have hn : ‖(e x : ℝ × ℝ)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hx
  have hlt : ‖(e x : ℝ × ℝ)‖ < 1 := by
    simpa [StandardDisk, interior_closedBall, Metric.mem_ball,
      dist_zero_right] using hb
  linarith

theorem embeddedDisk_frontier_iff {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (x : S) :
    (x : ℝ × ℝ) ∈ frontier S ↔ (e x : ℝ × ℝ) ∈ Sphere := by
  constructor
  · exact disk_chart_maps_frontier_to_sphere e x.property
  · exact embeddedDisk_sphere_preimage_frontier e x

/-- Restriction of a chosen disk chart to the ambient frontier. -/
def embeddedDiskBoundaryMap {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (x : frontier S) : Sphere :=
  ⟨(e ⟨x.val, (embeddedDisk_isClosed e).frontier_subset x.property⟩).val,
    disk_chart_maps_frontier_to_sphere e
      ((embeddedDisk_isClosed e).frontier_subset x.property) x.property⟩

def embeddedDiskBoundaryInverse {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (u : Sphere) : frontier S :=
  ⟨(e.symm (sphereDisk u)).val, by
    apply embeddedDisk_sphere_preimage_frontier e
    rw [e.apply_symm_apply]
    exact u.property⟩

theorem embeddedDiskBoundary_left_inv {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (x : frontier S) :
    embeddedDiskBoundaryInverse e (embeddedDiskBoundaryMap e x) = x := by
  apply Subtype.ext
  change (e.symm (e ⟨x.val, _⟩)).val = x.val
  rw [e.symm_apply_apply]

theorem embeddedDiskBoundary_right_inv {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (u : Sphere) :
    embeddedDiskBoundaryMap e (embeddedDiskBoundaryInverse e u) = u := by
  apply Subtype.ext
  change (e (e.symm (sphereDisk u))).val = u.val
  rw [e.apply_symm_apply]
  rfl

theorem embeddedDiskBoundaryMap_continuous {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) : Continuous (embeddedDiskBoundaryMap e) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (e.continuous.comp
    (continuous_subtype_val.subtype_mk _))

theorem embeddedDiskBoundaryInverse_continuous {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) : Continuous (embeddedDiskBoundaryInverse e) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (e.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))

def embeddedDiskBoundaryHomeomorph {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) : frontier S ≃ₜ Sphere where
  toFun := embeddedDiskBoundaryMap e
  invFun := embeddedDiskBoundaryInverse e
  left_inv := embeddedDiskBoundary_left_inv e
  right_inv := embeddedDiskBoundary_right_inv e
  continuous_toFun := embeddedDiskBoundaryMap_continuous e
  continuous_invFun := embeddedDiskBoundaryInverse_continuous e

/-- Conjugate an arbitrary frontier map to the standard boundary sphere. -/
def diskBoundaryConjugate {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (b : frontier S ≃ₜ frontier T) : Sphere ≃ₜ Sphere :=
  ((embeddedDiskBoundaryHomeomorph eS).symm.trans b).trans
    (embeddedDiskBoundaryHomeomorph eT)

/-- The extension is an explicit composition of the two supplied charts
and the radial extension of the conjugated boundary map. -/
noncomputable def extendDiskBoundary {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (b : frontier S ≃ₜ frontier T) : S ≃ₜ T :=
  (eS.trans (diskHomeomorph (diskBoundaryConjugate eS eT b))).trans eT.symm

theorem diskBoundaryConjugate_apply {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (b : frontier S ≃ₜ frontier T) (x : frontier S) :
    diskBoundaryConjugate eS eT b (embeddedDiskBoundaryHomeomorph eS x) =
      embeddedDiskBoundaryHomeomorph eT (b x) := by
  change embeddedDiskBoundaryHomeomorph eT
    (b ((embeddedDiskBoundaryHomeomorph eS).symm
      (embeddedDiskBoundaryHomeomorph eS x))) = _
  rw [Homeomorph.symm_apply_apply]

theorem diskBoundary_chart_value {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (x : frontier S) :
    sphereDisk (embeddedDiskBoundaryHomeomorph e x) =
      e ⟨x.val, (embeddedDisk_isClosed e).frontier_subset x.property⟩ := rfl

theorem extendDiskBoundary_agrees {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (b : frontier S ≃ₜ frontier T) (x : frontier S) :
    (extendDiskBoundary eS eT b
      ⟨x.val, (embeddedDisk_isClosed eS).frontier_subset x.property⟩).val =
      (b x).val := by
  change (eT.symm (diskHomeomorph (diskBoundaryConjugate eS eT b)
    (eS ⟨x.val, _⟩))).val = _
  rw [← diskBoundary_chart_value eS x, diskHomeomorph_boundary,
    diskBoundaryConjugate_apply, diskBoundary_chart_value,
    eT.symm_apply_apply]

theorem extendDiskBoundary_inverse_agrees {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (b : frontier S ≃ₜ frontier T) (y : frontier T) :
    ((extendDiskBoundary eS eT b).symm
      ⟨y.val, (embeddedDisk_isClosed eT).frontier_subset y.property⟩).val =
      (b.symm y).val := by
  let x : S := ⟨(b.symm y).val,
    (embeddedDisk_isClosed eS).frontier_subset (b.symm y).property⟩
  have hx : extendDiskBoundary eS eT b x =
      ⟨y.val, (embeddedDisk_isClosed eT).frontier_subset y.property⟩ := by
    apply Subtype.ext
    have h := extendDiskBoundary_agrees eS eT b (b.symm y)
    simpa only [b.apply_symm_apply] using h
  rw [← hx, Homeomorph.symm_apply_apply]

theorem diskBoundary_extension_exists {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (b : frontier S ≃ₜ frontier T) :
    ∃ F : S ≃ₜ T, ∀ x : frontier S,
      (F ⟨x.val, (embeddedDisk_isClosed eS).frontier_subset x.property⟩).val =
        (b x).val :=
  ⟨extendDiskBoundary eS eT b, extendDiskBoundary_agrees eS eT b⟩

theorem diskBoundaryConjugate_symm {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (b : frontier S ≃ₜ frontier T) :
    (diskBoundaryConjugate eS eT b).symm =
      diskBoundaryConjugate eT eS b.symm := by
  ext u <;> rfl

theorem extendDiskBoundary_symm {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (b : frontier S ≃ₜ frontier T) :
    (extendDiskBoundary eS eT b).symm =
      extendDiskBoundary eT eS b.symm := by
  ext x <;> rfl

/-! Gluing the interior-side and exterior-side extensions.
The inverse is pasted from the two inverse maps, so continuity of the inverse
is proved directly. Compactness of the whole plane is neither used nor
required. The seam conditions are equality of functions on the overlap.
-/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure ClosedCoverEquivalence (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] where
  left : Set X
  right : Set X
  targetLeft : Set Y
  targetRight : Set Y
  left_closed : IsClosed left
  right_closed : IsClosed right
  targetLeft_closed : IsClosed targetLeft
  targetRight_closed : IsClosed targetRight
  cover : left ∪ right = Set.univ
  target_cover : targetLeft ∪ targetRight = Set.univ
  forwardLeft : X → Y
  forwardRight : X → Y
  inverseLeft : Y → X
  inverseRight : Y → X
  continuous_forwardLeft : ContinuousOn forwardLeft left
  continuous_forwardRight : ContinuousOn forwardRight right
  continuous_inverseLeft : ContinuousOn inverseLeft targetLeft
  continuous_inverseRight : ContinuousOn inverseRight targetRight
  forwardLeft_mem : MapsTo forwardLeft left targetLeft
  forwardRight_mem : MapsTo forwardRight right targetRight
  inverseLeft_mem : MapsTo inverseLeft targetLeft left
  inverseRight_mem : MapsTo inverseRight targetRight right
  inverse_forwardLeft : ∀ x ∈ left, inverseLeft (forwardLeft x) = x
  inverse_forwardRight : ∀ x ∈ right, inverseRight (forwardRight x) = x
  forward_inverseLeft : ∀ y ∈ targetLeft, forwardLeft (inverseLeft y) = y
  forward_inverseRight : ∀ y ∈ targetRight, forwardRight (inverseRight y) = y
  forward_seam : EqOn forwardLeft forwardRight (left ∩ right)
  inverse_seam : EqOn inverseLeft inverseRight (targetLeft ∩ targetRight)

noncomputable def ClosedCoverEquivalence.forward
    (D : ClosedCoverEquivalence X Y) : X → Y := by
  classical
  exact D.left.piecewise D.forwardLeft D.forwardRight

noncomputable def ClosedCoverEquivalence.inverse
    (D : ClosedCoverEquivalence X Y) : Y → X := by
  classical
  exact D.targetLeft.piecewise D.inverseLeft D.inverseRight

theorem ClosedCoverEquivalence.forward_left
    (D : ClosedCoverEquivalence X Y) {x : X} (hx : x ∈ D.left) :
    D.forward x = D.forwardLeft x := by
  classical
  simp [ClosedCoverEquivalence.forward, hx]

theorem ClosedCoverEquivalence.forward_right
    (D : ClosedCoverEquivalence X Y) {x : X} (hx : x ∈ D.right) :
    D.forward x = D.forwardRight x := by
  classical
  by_cases hl : x ∈ D.left
  · rw [D.forward_left hl]
    exact D.forward_seam ⟨hl, hx⟩
  · simp [ClosedCoverEquivalence.forward, hl]

theorem ClosedCoverEquivalence.inverse_left
    (D : ClosedCoverEquivalence X Y) {y : Y} (hy : y ∈ D.targetLeft) :
    D.inverse y = D.inverseLeft y := by
  classical
  simp [ClosedCoverEquivalence.inverse, hy]

theorem ClosedCoverEquivalence.inverse_right
    (D : ClosedCoverEquivalence X Y) {y : Y} (hy : y ∈ D.targetRight) :
    D.inverse y = D.inverseRight y := by
  classical
  by_cases hl : y ∈ D.targetLeft
  · rw [D.inverse_left hl]
    exact D.inverse_seam ⟨hl, hy⟩
  · simp [ClosedCoverEquivalence.inverse, hl]

theorem ClosedCoverEquivalence.inverse_forward
    (D : ClosedCoverEquivalence X Y) (x : X) :
    D.inverse (D.forward x) = x := by
  have hx : x ∈ D.left ∪ D.right := by rw [D.cover]; trivial
  rcases hx with hl | hr
  · rw [D.forward_left hl, D.inverse_left (D.forwardLeft_mem hl)]
    exact D.inverse_forwardLeft x hl
  · rw [D.forward_right hr, D.inverse_right (D.forwardRight_mem hr)]
    exact D.inverse_forwardRight x hr

theorem ClosedCoverEquivalence.forward_inverse
    (D : ClosedCoverEquivalence X Y) (y : Y) :
    D.forward (D.inverse y) = y := by
  have hy : y ∈ D.targetLeft ∪ D.targetRight := by rw [D.target_cover]; trivial
  rcases hy with hl | hr
  · rw [D.inverse_left hl, D.forward_left (D.inverseLeft_mem hl)]
    exact D.forward_inverseLeft y hl
  · rw [D.inverse_right hr, D.forward_right (D.inverseRight_mem hr)]
    exact D.forward_inverseRight y hr

theorem ClosedCoverEquivalence.forward_continuous
    (D : ClosedCoverEquivalence X Y) : Continuous D.forward := by
  have hl : ContinuousOn D.forward D.left := by
    apply D.continuous_forwardLeft.congr
    intro x hx
    exact D.forward_left hx
  have hr : ContinuousOn D.forward D.right := by
    apply D.continuous_forwardRight.congr
    intro x hx
    exact D.forward_right hx
  have hc := hl.union_of_isClosed hr D.left_closed D.right_closed
  rw [D.cover] at hc
  exact continuousOn_univ.mp hc

theorem ClosedCoverEquivalence.inverse_continuous
    (D : ClosedCoverEquivalence X Y) : Continuous D.inverse := by
  have hl : ContinuousOn D.inverse D.targetLeft := by
    apply D.continuous_inverseLeft.congr
    intro y hy
    exact D.inverse_left hy
  have hr : ContinuousOn D.inverse D.targetRight := by
    apply D.continuous_inverseRight.congr
    intro y hy
    exact D.inverse_right hy
  have hc := hl.union_of_isClosed hr D.targetLeft_closed D.targetRight_closed
  rw [D.target_cover] at hc
  exact continuousOn_univ.mp hc

noncomputable def ClosedCoverEquivalence.homeomorph
    (D : ClosedCoverEquivalence X Y) : X ≃ₜ Y where
  toFun := D.forward
  invFun := D.inverse
  left_inv := D.inverse_forward
  right_inv := D.forward_inverse
  continuous_toFun := D.forward_continuous
  continuous_invFun := D.inverse_continuous

theorem ClosedCoverEquivalence.image_left
    (D : ClosedCoverEquivalence X Y) :
    D.homeomorph '' D.left = D.targetLeft := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change D.forward x ∈ D.targetLeft
    rw [D.forward_left hx]
    exact D.forwardLeft_mem hx
  · intro hy
    refine ⟨D.inverseLeft y, D.inverseLeft_mem hy, ?_⟩
    change D.forward (D.inverseLeft y) = y
    rw [D.forward_left (D.inverseLeft_mem hy)]
    exact D.forward_inverseLeft y hy

theorem ClosedCoverEquivalence.image_right
    (D : ClosedCoverEquivalence X Y) :
    D.homeomorph '' D.right = D.targetRight := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change D.forward x ∈ D.targetRight
    rw [D.forward_right hx]
    exact D.forwardRight_mem hx
  · intro hy
    refine ⟨D.inverseRight y, D.inverseRight_mem hy, ?_⟩
    change D.forward (D.inverseRight y) = y
    rw [D.forward_right (D.inverseRight_mem hy)]
    exact D.forward_inverseRight y hy

theorem ClosedCoverEquivalence.image_overlap
    (D : ClosedCoverEquivalence X Y) :
    D.homeomorph '' (D.left ∩ D.right) = D.targetLeft ∩ D.targetRight := by
  rw [Set.image_inter D.homeomorph.injective, D.image_left, D.image_right]

/-- A boundary prescription for the two closed pieces becomes a prescription
for the ambient homeomorphism. This supplies the final pasting step once the
disk and exterior extensions have been constructed. -/
theorem ClosedCoverEquivalence.agrees_on
    (D : ClosedCoverEquivalence X Y) {B : Set X} {b : B → Y}
    (hB : B ⊆ D.left)
    (hb : ∀ x : B, D.forwardLeft x.val = b x) :
    ∀ x : B, D.homeomorph x.val = b x := by
  intro x
  change D.forward x.val = b x
  rw [D.forward_left (hB x.property)]
  exact hb x

theorem planeExtension_of_closedCover
    (e : RelativeBoundaryHomeomorphism)
    (D : ClosedCoverEquivalence (ℝ × ℝ) (ℝ × ℝ))
    (hB : e.source ⊆ D.left)
    (hb : ∀ x : e.source, D.forwardLeft x.val = (e.map x).val) :
    Nonempty (PlaneExtensionWitness e) := by
  exact ⟨{ extension := D.homeomorph
           agrees := D.agrees_on hB hb }⟩

/-! Complete boundary-arc witnesses for supplied embedded disk charts.
The final construction produces aligned attaching maps, not merely unrelated
surjections of two half-disks. Their common seam has the prescribed image.
-/

open SegmentParametrization

theorem chartArc_membership {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (e : S ≃ₜ StandardDisk) (x : S) :
    e x ∈ chartArc (p := p) (q := q) e ↔ x.val ∈ segment ℝ p q := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hxy := e.injective he
    simpa only [hxy, Set.mem_setOf_eq] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem chartArc_boundary_of_frontier {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (e : S ≃ₜ StandardDisk) (hfr : segment ℝ p q ⊆ frontier S) :
    chartArc (p := p) (q := q) e ⊆ standardBoundary := by
  rintro z ⟨x, hx, rfl⟩
  have hs := disk_chart_maps_frontier_to_sphere e x.property (hfr hx)
  simpa only [standardBoundary, Set.mem_setOf_eq, Metric.mem_sphere,
    dist_zero_right] using hs

noncomputable def suppliedBoundaryArcWitness
    (r : BoundaryArcRequest) (eS : r.S ≃ₜ StandardDisk)
    (eT : r.T ≃ₜ StandardDisk) : BoundaryArcWitness r where
  leftChart := eS
  rightChart := eT
  leftArc := chartArc (p := r.p) (q := r.q) eS
  rightArc := chartArc (p := r.p) (q := r.q) eT
  leftArc_preimage := fun x => (chartArc_membership eS x).symm
  rightArc_preimage := fun x => (chartArc_membership eT x).symm
  leftParam := chartParam eS (segment_subset_left r)
  rightParam := chartParam eT (segment_subset_right r)
  leftParam_continuous := chartParam_continuous eS (segment_subset_left r)
  rightParam_continuous := chartParam_continuous eT (segment_subset_right r)
  leftParam_injective := chartParam_injective eS (segment_subset_left r) r.p_ne_q
  rightParam_injective := chartParam_injective eT (segment_subset_right r) r.p_ne_q
  leftParam_image := chartParam_range eS (segment_subset_left r)
  rightParam_image := chartParam_range eT (segment_subset_right r)
  left_endpoint := chartParam_zero eS (segment_subset_left r)
  left_endpoint_one := chartParam_one eS (segment_subset_left r)
  right_endpoint := chartParam_zero eT (segment_subset_right r)
  right_endpoint_one := chartParam_one eT (segment_subset_right r)
  left_arc_in_boundary := chartArc_boundary_of_frontier eS
    (segment_subset_frontier eS eT r.p_ne_q r.sharedSegment).1
  right_arc_in_boundary := chartArc_boundary_of_frontier eT
    (segment_subset_frontier eS eT r.p_ne_q r.sharedSegment).2
  left_half_extension := HalfDiskCoordinates.left_half_extension eS
  right_half_extension := HalfDiskCoordinates.right_half_extension eT

noncomputable def suppliedCoherentBoundaryArcWitness
    (r : BoundaryArcRequest) (eS : r.S ≃ₜ StandardDisk)
    (eT : r.T ≃ₜ StandardDisk) : CoherentBoundaryArcWitness r where
  base := suppliedBoundaryArcWitness r eS eT
  leftParam_hits := fun t =>
    ⟨intoSet (segment_subset_left r) t, point_mem r.p r.q t, rfl⟩
  rightParam_hits := fun t =>
    ⟨intoSet (segment_subset_right r) t, point_mem r.p r.q t, rfl⟩

theorem boundaryArcWitness_exists (r : BoundaryArcRequest) :
    Nonempty (BoundaryArcWitness r) := by
  obtain ⟨eS⟩ := r.leftDisk
  obtain ⟨eT⟩ := r.rightDisk
  exact ⟨suppliedBoundaryArcWitness r eS eT⟩

theorem coherentBoundaryArcWitness_exists (r : BoundaryArcRequest) :
    Nonempty (CoherentBoundaryArcWitness r) := by
  obtain ⟨eS⟩ := r.leftDisk
  obtain ⟨eT⟩ := r.rightDisk
  exact ⟨suppliedCoherentBoundaryArcWitness r eS eT⟩

/-- The sphere-valued parameterization uses frontier transport, not a
postulated boundary-containment field. -/
noncomputable def suppliedSphereArc
    {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S)
    (hfr : segment ℝ p q ⊆ frontier S) :
    UnitInterval → RadialBoundaryExtension.Sphere := fun t =>
  ⟨(chartParam e hS t).val,
    disk_chart_maps_frontier_to_sphere e
      (hS (point_mem p q t)) (hfr (point_mem p q t))⟩

theorem suppliedSphereArc_continuous
    {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S)
    (hfr : segment ℝ p q ⊆ frontier S) :
    Continuous (suppliedSphereArc e hS hfr) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (chartParam_continuous e hS)

theorem suppliedSphereArc_injective
    {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S)
    (hfr : segment ℝ p q ⊆ frontier S) (hpq : p ≠ q) :
    Function.Injective (suppliedSphereArc e hS hfr) := by
  intro s t h
  apply chartParam_injective e hS hpq
  have hval := congrArg Subtype.val h
  exact Subtype.ext hval

theorem suppliedSphereArc_chart
    {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S)
    (hfr : segment ℝ p q ⊆ frontier S) (t : UnitInterval) :
    RadialBoundaryExtension.sphereDisk (suppliedSphereArc e hS hfr t) =
      chartParam e hS t := by
  apply Subtype.ext
  rfl

theorem suppliedArc_matching_circle
    {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S)
    (hfr : segment ℝ p q ⊆ frontier S) (hpq : p ≠ q) :
    ∃ b : RadialBoundaryExtension.Sphere ≃ₜ RadialBoundaryExtension.Sphere,
      ∀ t, RadialBoundaryExtension.sphereDisk (b (AlignedDiskCharts.edgePoint t)) =
        chartParam e hS t := by
  exact exists_matching_circle_homeomorph e hS
    (suppliedSphereArc_continuous e hS hfr)
    (suppliedSphereArc_injective e hS hfr hpq)
    (suppliedSphereArc_chart e hS hfr)

/-- Both circle normalizations are derived from the supplied disk charts.
The `AttachingCharts` result includes cross-collision control, so pasting
does not identify distinct points away from the shared seam. -/
theorem suppliedAttachingCharts_exists
    (r : BoundaryArcRequest) (eS : r.S ≃ₜ StandardDisk)
    (eT : r.T ≃ₜ StandardDisk) : Nonempty (AttachingCharts r.S r.T) := by
  obtain ⟨hfrS, hfrT⟩ := segment_subset_frontier eS eT r.p_ne_q r.sharedSegment
  obtain ⟨bS, hbS⟩ := suppliedArc_matching_circle eS
    (segment_subset_left r) hfrS r.p_ne_q
  obtain ⟨bT, hbT⟩ := suppliedArc_matching_circle eT
    (segment_subset_right r) hfrT r.p_ne_q
  exact ⟨AlignedDiskCharts.attachingCharts r eS eT bS bT hbS hbT⟩

theorem boundaryArcRequest_attachingCharts (r : BoundaryArcRequest) :
    Nonempty (AttachingCharts r.S r.T) := by
  obtain ⟨eS⟩ := r.leftDisk
  obtain ⟨eT⟩ := r.rightDisk
  exact suppliedAttachingCharts_exists r eS eT

theorem boundaryArcRequest_aligned_maps (r : BoundaryArcRequest) :
    ∃ f g : StandardDisk → ℝ × ℝ,
      ContinuousOn f diskLeft ∧ ContinuousOn g diskRight ∧
      Set.InjOn f diskLeft ∧ Set.InjOn g diskRight ∧
      Set.EqOn f g diskSeam ∧ f '' diskLeft = r.S ∧
      g '' diskRight = r.T ∧ f '' diskSeam = segment ℝ r.p r.q := by
  obtain ⟨c⟩ := boundaryArcRequest_attachingCharts r
  exact ⟨c.left, c.right, c.continuous_left, c.continuous_right,
    c.injective_left, c.injective_right, c.agree, c.image_left,
    c.image_right, c.image_seam.trans r.sharedSegment⟩

theorem boundaryArcRequest_aligned_union (r : BoundaryArcRequest) :
    Nonempty ((r.S ∪ r.T : Set (ℝ × ℝ)) ≃ₜ StandardDisk) := by
  obtain ⟨c⟩ := boundaryArcRequest_attachingCharts r
  exact ⟨c.homeomorph⟩

theorem suppliedBoundaryArcWitness_left_chart
    (r : BoundaryArcRequest) (eS : r.S ≃ₜ StandardDisk)
    (eT : r.T ≃ₜ StandardDisk) :
    (suppliedBoundaryArcWitness r eS eT).leftChart = eS := rfl

theorem suppliedBoundaryArcWitness_right_chart
    (r : BoundaryArcRequest) (eS : r.S ≃ₜ StandardDisk)
    (eT : r.T ≃ₜ StandardDisk) :
    (suppliedBoundaryArcWitness r eS eT).rightChart = eT := rfl

theorem suppliedBoundaryArcWitness_seam_agreement
    (r : BoundaryArcRequest) (eS : r.S ≃ₜ StandardDisk)
    (eT : r.T ≃ₜ StandardDisk) (t : UnitInterval) :
    (eS.symm ((suppliedBoundaryArcWitness r eS eT).leftParam t)).val =
      (eT.symm ((suppliedBoundaryArcWitness r eS eT).rightParam t)).val := by
  change (eS.symm (eS (intoSet (segment_subset_left r) t))).val =
    (eT.symm (eT (intoSet (segment_subset_right r) t))).val
  rw [eS.symm_apply_apply, eT.symm_apply_apply]
  rfl

/-! Removing a point from an open planar region.
The local input is a connected punctured neighbourhood. The separation
argument below proves that this local fact prevents a new global component.
-/

theorem preconnected_delete_point_of_neighbourhood
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {U N : Set X} {p : X} (hU : IsOpen U) (hc : IsPreconnected U)
    (hN : IsOpen N) (hp : p ∈ N) (hNU : N ⊆ U)
    (hpc : IsPreconnected (N \ {p})) :
    IsPreconnected (U \ {p}) := by
  classical
  intro A B hA hB hcover hUA hUB
  by_contra hmeet
  let L := (U ∩ A) \ {p}
  let R := (U ∩ B) \ {p}
  have hL : IsOpen L := (hU.inter hA).sdiff isClosed_singleton
  have hR : IsOpen R := (hU.inter hB).sdiff isClosed_singleton
  have hd : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hmeet ⟨x, ⟨hx.1.1, hx.2⟩, hx.1.2, hy.1.2⟩
  have hLR : U \ {p} ⊆ L ∪ R := by
    intro x hx
    rcases hcover hx with ha | hb
    · exact Or.inl ⟨⟨hx.1, ha⟩, hx.2⟩
    · exact Or.inr ⟨⟨hx.1, hb⟩, hx.2⟩
  have hlocal : N \ {p} ⊆ L ∪ R := by
    intro x hx
    exact hLR ⟨hNU hx.1, hx.2⟩
  have hside := hpc.subset_or_subset hL hR hd hlocal
  have hLn : L.Nonempty := by
    obtain ⟨x, hx, ha⟩ := hUA
    exact ⟨x, ⟨hx.1, ha⟩, hx.2⟩
  have hRn : R.Nonempty := by
    obtain ⟨x, hx, hb⟩ := hUB
    exact ⟨x, ⟨hx.1, hb⟩, hx.2⟩
  rcases hside with hnL | hnR
  · have hnR : Disjoint N R := by
      rw [Set.disjoint_left]
      intro x hx hr
      exact Set.disjoint_left.mp hd (hnL ⟨hx, hr.2⟩) hr
    have hcov : U ⊆ (L ∪ N) ∪ R := by
      intro x hx
      by_cases he : x = p
      · subst x
        exact Or.inl (Or.inr hp)
      · rcases hLR ⟨hx, he⟩ with hl | hr
        · exact Or.inl (Or.inl hl)
        · exact Or.inr hr
    obtain ⟨x, _, hl, hr⟩ := hc (L ∪ N) R (hL.union hN) hR hcov
      (by obtain ⟨x, hx⟩ := hLn; exact ⟨x, hx.1.1, Or.inl hx⟩)
      (by obtain ⟨x, hx⟩ := hRn; exact ⟨x, hx.1.1, hx⟩)
    rcases hl with hl | hn
    · exact Set.disjoint_left.mp hd hl hr
    · exact Set.disjoint_left.mp hnR hn hr
  · have hnL : Disjoint L N := by
      rw [Set.disjoint_left]
      intro x hl hx
      exact Set.disjoint_left.mp hd hl (hnR ⟨hx, hl.2⟩)
    have hcov : U ⊆ L ∪ (R ∪ N) := by
      intro x hx
      by_cases he : x = p
      · subst x
        exact Or.inr (Or.inr hp)
      · rcases hLR ⟨hx, he⟩ with hl | hr
        · exact Or.inl hl
        · exact Or.inr (Or.inl hr)
    obtain ⟨x, _, hl, hr⟩ := hc L (R ∪ N) hL (hR.union hN) hcov
      (by obtain ⟨x, hx⟩ := hLn; exact ⟨x, hx.1.1, hx⟩)
      (by obtain ⟨x, hx⟩ := hRn; exact ⟨x, hx.1.1, Or.inl hx⟩)
    rcases hr with hr | hn
    · exact Set.disjoint_left.mp hd hl hr
    · exact Set.disjoint_left.mp hnL hl hn

/-- Radial compression maps the punctured plane onto the punctured ball.
The formula is defined at zero as well, but zero is excluded from its source.
-/
noncomputable def puncturedBallCompression (p : ℝ × ℝ) (r : ℝ)
    (x : ℝ × ℝ) : ℝ × ℝ :=
  p + (r / (1 + ‖x‖)) • x

theorem puncturedBallCompression_continuous (p : ℝ × ℝ) (r : ℝ) :
    Continuous (puncturedBallCompression p r) := by
  unfold puncturedBallCompression
  have hden : Continuous (fun x : ℝ × ℝ => (1 : ℝ) + ‖x‖) :=
    continuous_const.add continuous_norm
  have hscal : Continuous (fun x : ℝ × ℝ => r / (1 + ‖x‖)) :=
    continuous_const.div hden (fun x => ne_of_gt (by positivity))
  exact continuous_const.add (hscal.smul continuous_id)

theorem puncturedBallCompression_range (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    puncturedBallCompression p r '' ({0}ᶜ : Set (ℝ × ℝ)) =
      Metric.ball p r \ {p} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := hx
    have hd : 0 < 1 + ‖x‖ := by positivity
    have hs : 0 < r / (1 + ‖x‖) := div_pos hr hd
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [puncturedBallCompression, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
      nlinarith
    · change p + (r / (1 + ‖x‖)) • x ≠ p
      intro h
      have hz : (r / (1 + ‖x‖)) • x = 0 := by
        exact add_left_cancel (h.trans (add_zero p).symm)
      exact hx0 ((smul_eq_zero.mp hz).resolve_left hs.ne')
  · rintro ⟨hy, hyp⟩
    have ht : ‖y - p‖ < r := by simpa [dist_eq_norm] using hy
    have hn : 0 ≤ ‖y - p‖ := norm_nonneg _
    have hd : 0 < r - ‖y - p‖ := sub_pos.mpr ht
    let x : ℝ × ℝ := (r - ‖y - p‖)⁻¹ • (y - p)
    have hnorm : ‖x‖ = ‖y - p‖ / (r - ‖y - p‖) := by
      simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos hd,
        abs_inv, div_eq_mul_inv, mul_comm]
    have hx0 : x ≠ 0 := by
      intro hx
      have hz := (smul_eq_zero.mp hx).resolve_left (inv_ne_zero hd.ne')
      exact hyp (sub_eq_zero.mp hz)
    refine ⟨x, hx0, ?_⟩
    unfold puncturedBallCompression
    rw [hnorm]
    dsimp [x]
    rw [smul_smul]
    have hcoef : r / (1 + ‖y - p‖ / (r - ‖y - p‖)) *
        (r - ‖y - p‖)⁻¹ = 1 := by
      field_simp
      <;> ring
    rw [hcoef, one_smul]
    exact add_sub_cancel p y

theorem planar_puncturedBall_pathConnected (p : ℝ × ℝ) {r : ℝ}
    (hr : 0 < r) : IsPathConnected (Metric.ball p r \ {p}) := by
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [rank_prod, Module.rank_self]
    norm_num
  have hc := isPathConnected_compl_singleton_of_one_lt_rank hrank
    (0 : ℝ × ℝ)
  have himage := hc.image (puncturedBallCompression_continuous p r)
  rw [puncturedBallCompression_range p hr] at himage
  exact himage

theorem planar_open_connected_delete_point {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hc : IsConnected U) (p : ℝ × ℝ) :
    IsConnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
    have hpc := planar_puncturedBall_pathConnected p hr
    refine ⟨?_, preconnected_delete_point_of_neighbourhood hU hc.2
      Metric.isOpen_ball (Metric.mem_ball_self hr) hball hpc.isConnected.2⟩
    obtain ⟨x, hx⟩ := hpc.nonempty
    exact ⟨x, hball hx.1, hx.2⟩
  · have he : U \ {p} = U := by
      ext x
      simp only [Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · exact And.left
      · intro hx
        exact ⟨hx, fun h => hp (h ▸ hx)⟩
    rw [he]
    exact hc

theorem planar_open_pathConnected_delete_point {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hc : IsConnected U) (p : ℝ × ℝ) :
    IsPathConnected (U \ {p}) := by
  exact (hU.sdiff isClosed_singleton).isConnected_iff_isPathConnected.mp
    (planar_open_connected_delete_point hU hc p)

/-! ## Planar transfer assembly: the sphere point-removal step, then the full planar transfer

/-! **Plain-language purpose of this block.**
This block supplies sphere homology. The strategy is to cover a sphere by contractible pieces and
use Mayer–Vietoris, reducing higher-dimensional sphere homology recursively to the previous
dimension.
-/

The remaining piece is genuinely topological, not algebraic: transporting `sphereEmbeddedCircleComplementHomology` from the
sphere `Ω` to the plane `ℝ × ℝ` via the stereographic chart `sphereMinusPointHomeo`
requires showing that deleting the single point at infinity from the open set
`Ω ∖ (embedded circle)` does not change its number of path components.  This section
builds that step directly on `Ω`, using a *second* stereographic chart (centred at a point
away from infinity) to turn "small neighbourhood of `∞` in `Ω`" into an ordinary small
ball in a normed space, where `planar_puncturedBall_pathConnected`'s technique applies
verbatim. -/


/-- Generic form of `planar_puncturedBall_pathConnected`: works for any normed real
vector space of rank `> 1`, not just `ℝ × ℝ`.  Used below with `E := ES 2`. -/
theorem generic_puncturedBall_pathConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) (p : E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball p r \ {p}) := by
  have hc := isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : E)
  have hcont : Continuous (fun x : E => p + (r / (1 + ‖x‖)) • x) := by
    have hden : Continuous (fun x : E => (1 : ℝ) + ‖x‖) :=
      continuous_const.add continuous_norm
    have hscal : Continuous (fun x : E => r / (1 + ‖x‖)) :=
      continuous_const.div hden (fun x => ne_of_gt (by positivity))
    exact continuous_const.add (hscal.smul continuous_id)
  have hrange : (fun x : E => p + (r / (1 + ‖x‖)) • x) '' ({0}ᶜ : Set E) =
      Metric.ball p r \ {p} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := hx
      have hd : 0 < 1 + ‖x‖ := by positivity
      have hs : 0 < r / (1 + ‖x‖) := div_pos hr hd
      constructor
      · rw [Metric.mem_ball, dist_eq_norm]
        simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
        nlinarith
      · change p + (r / (1 + ‖x‖)) • x ≠ p
        intro h
        have hz : (r / (1 + ‖x‖)) • x = 0 := add_left_cancel (h.trans (add_zero p).symm)
        exact hx0 ((smul_eq_zero.mp hz).resolve_left hs.ne')
    · rintro ⟨hy, hyp⟩
      have ht : ‖y - p‖ < r := by simpa [dist_eq_norm] using hy
      have hn : 0 ≤ ‖y - p‖ := norm_nonneg _
      have hd : 0 < r - ‖y - p‖ := sub_pos.mpr ht
      let x : E := (r - ‖y - p‖)⁻¹ • (y - p)
      have hnorm : ‖x‖ = ‖y - p‖ / (r - ‖y - p‖) := by
        simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos hd,
          div_eq_mul_inv, mul_comm]
      have hx0 : x ≠ 0 := by
        intro hx
        have hz := (smul_eq_zero.mp hx).resolve_left (inv_ne_zero hd.ne')
        exact hyp (sub_eq_zero.mp hz)
      refine ⟨x, hx0, ?_⟩
      dsimp only
      rw [hnorm]
      show p + (r / (1 + ‖y - p‖ / (r - ‖y - p‖))) • ((r - ‖y - p‖)⁻¹ • (y - p)) = y
      rw [smul_smul]
      have hcoef : r / (1 + ‖y - p‖ / (r - ‖y - p‖)) * (r - ‖y - p‖)⁻¹ = 1 := by
        field_simp
        ring
      rw [hcoef, one_smul]
      exact add_sub_cancel p y
  have himage := hc.image hcont
  rwa [hrange] at himage

theorem es2_rank_gt_one : 1 < Module.rank ℝ (ES 2) := by
  have hfr : Module.finrank ℝ (ES 2) = 2 := by simp
  rw [← Module.finrank_eq_rank, hfr]
  norm_num

theorem es2_puncturedBall_pathConnected (p : ES 2) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball p r \ {p}) :=
  generic_puncturedBall_pathConnected es2_rank_gt_one p hr

/-- A punctured metric ball around a point of `Ω` in the ES2 chart centred at `q`,
radius `r`, is path-connected and avoids `q`. -/
theorem sphere_exists_punctured_pathConnected_nbhd_of_radius
    (v q : Ω) (hvq : v ≠ q) {r : ℝ} (hr : 0 < r) :
    ∃ N : Set Ω, IsOpen N ∧ v ∈ N ∧ q ∉ N ∧ IsPathConnected (N \ {v}) := by
  classical
  set eB : ↥(({q}ᶜ) : Set Ω) ≃ₜ ES 2 := sphereMinusPointHomeo 2 q with heB
  set v' : ↥(({q}ᶜ) : Set Ω) := ⟨v, by simpa using hvq⟩ with hv'
  refine ⟨Subtype.val '' (eB ⁻¹' Metric.ball (eB v') r), ?_, ?_, ?_, ?_⟩
  · have hopen1 : IsOpen (({q}ᶜ) : Set Ω) := isOpen_compl_singleton
    have hopen2 : IsOpen (eB ⁻¹' Metric.ball (eB v') r) :=
      Metric.isOpen_ball.preimage eB.continuous
    exact hopen1.isOpenMap_subtype_val _ hopen2
  · exact ⟨v', by simp [hr], rfl⟩
  · rintro ⟨x, hx, hxq⟩
    exact x.property hxq
  · have hpc := es2_puncturedBall_pathConnected (eB v') hr
    have heqset : (eB ⁻¹' Metric.ball (eB v') r) \ {v'} =
        eB.symm '' (Metric.ball (eB v') r \ {eB v'}) := by
      ext z
      simp only [Set.mem_diff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨hz, hzv⟩
        refine ⟨eB z, ⟨hz, ?_⟩, eB.symm_apply_apply z⟩
        intro h
        exact hzv (eB.injective h)
      · rintro ⟨w, ⟨hw, hwv⟩, rfl⟩
        refine ⟨by simpa using hw, ?_⟩
        intro h
        exact hwv (by rw [← h, eB.apply_symm_apply])
    have hpc' : IsPathConnected ((eB ⁻¹' Metric.ball (eB v') r) \ {v'}) := by
      rw [heqset]
      exact hpc.image eB.symm.continuous
    have heq : (Subtype.val '' (eB ⁻¹' Metric.ball (eB v') r)) \ {v} =
        Subtype.val '' ((eB ⁻¹' Metric.ball (eB v') r) \ {v'}) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hxv⟩
        exact ⟨y, ⟨hy, fun h => hxv (Set.mem_singleton_iff.mpr (by rw [h, hv']))⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyv⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun h => hyv (Subtype.ext h)⟩
    rw [heq]
    exact hpc'.image continuous_subtype_val

theorem sphere_exists_punctured_pathConnected_nbhd
    (v q : Ω) (hvq : v ≠ q) :
    ∃ N : Set Ω, IsOpen N ∧ v ∈ N ∧ q ∉ N ∧ IsPathConnected (N \ {v}) :=
  sphere_exists_punctured_pathConnected_nbhd_of_radius v q hvq (by norm_num : (0:ℝ) < 1)

/-- The same punctured neighbourhood, additionally chosen small enough to avoid any
given compact set not containing `v`, using a second-chart pole `q` chosen outside `C`
as well.  (The caller supplies `q ∉ C`; any `q` works, e.g. any point of the nonempty
open set `Cᶜ`.) -/
theorem sphere_exists_punctured_pathConnected_nbhd_avoiding
    (v q : Ω) (hvq : v ≠ q) (C : Set Ω) (hC : IsCompact C) (hvC : v ∉ C) (hqC : q ∉ C) :
    ∃ N : Set Ω, IsOpen N ∧ v ∈ N ∧ N ∩ C = ∅ ∧ IsPathConnected (N \ {v}) ∧
      IsPathConnected N := by
  classical
  set eB : ↥(({q}ᶜ) : Set Ω) ≃ₜ ES 2 := sphereMinusPointHomeo 2 q with heB
  set v' : ↥(({q}ᶜ) : Set Ω) := ⟨v, by simpa using hvq⟩ with hv'
  set Cq : Set ↥(({q}ᶜ) : Set Ω) := {x | (x : Ω) ∈ C} with hCq
  have hCqclosed : IsClosed Cq := hC.isClosed.preimage continuous_subtype_val
  have hCqimg : IsClosed (eB '' Cq) := by
    have heq : eB '' Cq = eB.symm ⁻¹' Cq := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨eB.symm x, hx, eB.apply_symm_apply x⟩
    rw [heq]
    exact hCqclosed.preimage eB.symm.continuous
  have hv'notin : eB v' ∉ eB '' Cq := by
    rintro ⟨y, hy, hey⟩
    have hyv' : y = v' := eB.injective hey
    have hval : y.val = v := by rw [hyv', hv']
    exact hvC (hval ▸ hy)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hCqimg.isOpen_compl (eB v')
    (Set.mem_compl hv'notin)
  -- reuse the radius-`r` construction, but keep the explicit shape of `N` in scope
  refine ⟨Subtype.val '' (eB ⁻¹' Metric.ball (eB v') r), ?_, ?_, ?_, ?_, ?_⟩
  · have hopen1 : IsOpen (({q}ᶜ) : Set Ω) := isOpen_compl_singleton
    have hopen2 : IsOpen (eB ⁻¹' Metric.ball (eB v') r) :=
      Metric.isOpen_ball.preimage eB.continuous
    exact hopen1.isOpenMap_subtype_val _ hopen2
  · exact ⟨v', by simp [hr], rfl⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨y, hy, hyx⟩, hxC⟩
    have hyball : eB y ∈ Metric.ball (eB v') r := by
      have hy' : y ∈ eB ⁻¹' Metric.ball (eB v') r := hy
      simpa using hy'
    have hyC : eB y ∈ eB '' Cq := ⟨y, by simp only [hCq, Set.mem_setOf_eq, hyx]; exact hxC, rfl⟩
    exact absurd (hrsub hyball) (by simpa using hyC)
  · have hpc := es2_puncturedBall_pathConnected (eB v') hr
    have heqset : (eB ⁻¹' Metric.ball (eB v') r) \ {v'} =
        eB.symm '' (Metric.ball (eB v') r \ {eB v'}) := by
      ext z
      simp only [Set.mem_diff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨hz, hzv⟩
        refine ⟨eB z, ⟨hz, ?_⟩, eB.symm_apply_apply z⟩
        intro h
        exact hzv (eB.injective h)
      · rintro ⟨w, ⟨hw, hwv⟩, rfl⟩
        refine ⟨by simpa using hw, ?_⟩
        intro h
        exact hwv (by rw [← h, eB.apply_symm_apply])
    have hpc' : IsPathConnected ((eB ⁻¹' Metric.ball (eB v') r) \ {v'}) := by
      rw [heqset]
      exact hpc.image eB.symm.continuous
    have heq : (Subtype.val '' (eB ⁻¹' Metric.ball (eB v') r)) \ {v} =
        Subtype.val '' ((eB ⁻¹' Metric.ball (eB v') r) \ {v'}) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hxv⟩
        exact ⟨y, ⟨hy, fun h => hxv (Set.mem_singleton_iff.mpr (by rw [h, hv']))⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyv⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun h => hyv (Subtype.ext h)⟩
    rw [heq]
    exact hpc'.image continuous_subtype_val
  · have hball : IsPathConnected (Metric.ball (eB v') r) := Metric.isPathConnected_ball hr
    have himg : IsPathConnected (eB ⁻¹' Metric.ball (eB v') r) :=
      by
        have := hball.image eB.symm.continuous
        have heq : eB.symm '' Metric.ball (eB v') r = eB ⁻¹' Metric.ball (eB v') r := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩
            simpa using hw
          · intro hz
            exact ⟨eB z, hz, eB.symm_apply_apply z⟩
        rwa [heq] at this
    exact himg.image continuous_subtype_val

/-! ## Reduced-H₀ algebra, converse direction: the missing converse of `exactlyTwoZerothHomotopyClasses_of_reducedZero_equiv_Z` -/


/-- If a type has exactly two elements `a ≠ b`, every finitely-supported integer function on
it is the obvious combination of the two basis vectors. -/
theorem finsupp_eq_of_two_elements {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (hall : ∀ c : ι, c = a ∨ c = b) (f : ι →₀ ℤ) :
    f = Finsupp.single a (f a) + Finsupp.single b (f b) := by
  classical
  ext c
  rcases hall c with rfl | rfl
  · simp [Finsupp.single_apply, hab.symm]
  · simp [Finsupp.single_apply, hab]

/-- Converse of `exactlyTwoZerothHomotopyClasses_of_reducedZero_equiv_Z`: a type with exactly
two elements has augmentation-kernel `≅ ℤ`. -/
theorem twoElementFinsuppAugmentationKernel_equiv_int
    {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) (hall : ∀ c : ι, c = a ∨ c = b) :
    Nonempty (LinearMap.ker (finsuppAugmentation ι) ≃ₗ[ℤ] ℤ) := by
  classical
  set v0 : ι →₀ ℤ := Finsupp.single a (1 : ℤ) - Finsupp.single b (1 : ℤ) with hv0def
  refine ⟨(LinearEquiv.ofBijective
    (LinearMap.codRestrict (LinearMap.ker (finsuppAugmentation ι))
      (LinearMap.toSpanSingleton ℤ (ι →₀ ℤ) v0) ?_) ?_).symm⟩
  · intro k
    show finsuppAugmentation ι (k • v0) = 0
    rw [map_smul]
    have h0 : finsuppAugmentation ι v0 = 0 := by
      simp [hv0def, finsuppAugmentation, map_sub, Finsupp.lsum_single]
    simp [h0]
  · constructor
    · intro k1 k2 hk
      have hk' : k1 • v0 = k2 • v0 := Subtype.ext_iff.mp hk
      have hval := congrArg (fun f : ι →₀ ℤ => f a) hk'
      simpa [hv0def, Finsupp.single_apply, hab.symm] using hval
    · rintro ⟨f, hf⟩
      have hfeq := finsupp_eq_of_two_elements hab hall f
      have hfa : f a + f b = 0 := by
        have hf0 : finsuppAugmentation ι f = 0 := hf
        rw [hfeq, map_add] at hf0
        simpa [finsuppAugmentation, Finsupp.lsum_single] using hf0
      refine ⟨f a, ?_⟩
      apply Subtype.ext
      show (f a) • v0 = f
      have hfb : f b = - f a := by linarith
      rw [hfeq]
      apply Finsupp.ext
      intro c
      rcases hall c with rfl | rfl
      · simp [hv0def, Finsupp.single_apply, hab, hab.symm]
      · simp [hv0def, Finsupp.single_apply, hfb, hab, hab.symm]

/-- Full converse: `HasExactlyTwoZerothHomotopyClasses Y → reducedZero Y ≅ ℤ`. -/
theorem reducedZero_equiv_int_of_exactlyTwoZerothHomotopyClasses
    {Y : Type*} [TopologicalSpace Y] (h : HasExactlyTwoZerothHomotopyClasses Y) :
    Nonempty (reducedZero Y ≃ₗ[ℤ] ℤ) := by
  classical
  obtain ⟨a, b, hab, hall⟩ := h
  obtain ⟨eKer⟩ := twoElementFinsuppAugmentationKernel_equiv_int hab hall
  obtain ⟨eBridge⟩ := reducedZeroToPi0AugmentationBridge_holds Y
  exact ⟨eBridge.trans eKer⟩

/-! ## Point-deletion topology core: deleting a point preserves exactly-two-components,
given a small path-connected punctured neighbourhood witness. -/

/-- Abstract, reusable version of the point-removal component-count argument, parametrised
by an explicit local witness (a small path-connected punctured neighbourhood of `p`).
Instantiated on `Ω` via `sphere_exists_punctured_pathConnected_nbhd_avoiding`. -/
theorem hasExactlyTwo_of_delete_point
    {X : Type*} [TopologicalSpace X] [T1Space X] [LocallyPathConnectedSpace X]
    (p : X) (h : HasExactlyTwoZerothHomotopyClasses X)
    (N : Set X) (hNo : IsOpen N) (hNp : p ∈ N) (hNpc : IsPathConnected (N \ {p}))
    (hNfull : IsPathConnected N) :
    HasExactlyTwoZerothHomotopyClasses ({x : X | x ≠ p} : Set X) := by
  classical
  obtain ⟨a, b, hab, hall⟩ := h
  set Ap : ZerothHomotopy X := ZerothHomotopy.mk p with hApdef
  -- split into "the other class" `bOther`
  obtain ⟨bOther, hbOtherNe, hallOther⟩ :
      ∃ b0 : ZerothHomotopy X, Ap ≠ b0 ∧ ∀ c, c = Ap ∨ c = b0 := by
    rcases hall Ap with h1 | h1
    · refine ⟨b, by rw [h1]; exact hab, fun c => ?_⟩
      rcases hall c with hc | hc
      · exact Or.inl (hc.trans h1.symm)
      · exact Or.inr hc
    · refine ⟨a, by rw [h1]; exact hab.symm, fun c => ?_⟩
      rcases hall c with hc | hc
      · exact Or.inr hc
      · exact Or.inl (hc.trans h1.symm)
  obtain ⟨xb, hxbmk⟩ := ZerothHomotopy.mk_surjective bOther
  set Y : Set X := {x : X | x ≠ p} with hYdef
  have hxbY : xb ∈ Y := by
    intro hxbp
    apply hbOtherNe
    rw [← hxbmk, hxbp]
  -- `p` need not be excluded from `N`'s role as a local witness of the *ambient* space;
  -- the whole argument works entirely inside `X`, using path components of `X`.
  haveI : LocallyPathConnectedSpace X := ‹_›
  set U : Set X := pathComponent p with hUdef
  have hUopen : IsOpen U := IsOpen.pathComponent p
  have hUconn : IsPreconnected U := isPathConnected_pathComponent.isConnected.2
  have hNsubU : N ⊆ U := hNfull.subset_pathComponent hNp
  have hUdel : IsPreconnected (U \ {p}) :=
    preconnected_delete_point_of_neighbourhood hUopen hUconn hNo hNp hNsubU hNpc.isConnected.2
  have hUdelNonempty : (U \ {p}).Nonempty := by
    obtain ⟨x, hx⟩ := hNpc.nonempty
    exact ⟨x, hNsubU hx.1, hx.2⟩
  have hUdelOpen : IsOpen (U \ {p}) := hUopen.sdiff isClosed_singleton
  have hUdelPC : IsPathConnected (U \ {p}) :=
    hUdelOpen.isConnected_iff_isPathConnected.mp ⟨hUdelNonempty, hUdel⟩
  -- `z`: a fixed witness point in `U \ {p}`, representing `p`'s class once `p` is removed.
  obtain ⟨z, hzU, hzp⟩ := hUdelPC.nonempty
  have hzAp : ZerothHomotopy.mk z = Ap := (Quotient.sound (mem_pathComponent_iff.mp hzU)).symm
  have hpnotxb : p ∉ pathComponent xb := by
    rw [mem_pathComponent_iff]
    intro hJoined
    have hmk : ZerothHomotopy.mk xb = ZerothHomotopy.mk p := Quotient.sound hJoined
    rw [hxbmk] at hmk
    exact hbOtherNe hmk.symm
  have hxbcompSubY : pathComponent xb ⊆ Y := by
    intro y hy hyp
    exact hpnotxb (hyp ▸ hy)
  refine ⟨ZerothHomotopy.mk (⟨z, hzp⟩ : Y), ZerothHomotopy.mk (⟨xb, hxbY⟩ : Y), ?_, ?_⟩
  · intro hcontra
    have hJ : Joined (⟨z, hzp⟩ : Y) (⟨xb, hxbY⟩ : Y) := Quotient.exact hcontra
    have hJX : Joined z xb := hJ.map continuous_subtype_val
    have hmkeq : ZerothHomotopy.mk z = ZerothHomotopy.mk xb := Quotient.sound hJX
    rw [hxbmk, hzAp] at hmkeq
    exact hbOtherNe hmkeq
  · intro c
    induction c using ZerothHomotopy.rec with
    | mk w =>
      obtain ⟨wv, hwp⟩ := w
      rcases hallOther (ZerothHomotopy.mk wv) with hcw | hcw
      · -- `wv` is in `p`'s class: reroute through `U \ {p}`, which is path-connected.
        have hwU : wv ∈ U := by
          have hmk : ZerothHomotopy.mk wv = ZerothHomotopy.mk p := hcw.trans hApdef
          rw [hUdef, mem_pathComponent_iff]
          exact (Quotient.exact hmk).symm
        have hJoinedIn : JoinedIn (U \ {p}) wv z :=
          hUdelPC.joinedIn wv ⟨hwU, hwp⟩ z ⟨hzU, hzp⟩
        have hJoinedInY : JoinedIn Y wv z := hJoinedIn.mono (fun x hx => hx.2)
        exact Or.inl (Quotient.sound hJoinedInY.joined_subtype)
      · -- `wv` is in `bOther`'s class: reroute through `pathComponent xb`, avoiding `p`.
        have hwcomp : wv ∈ pathComponent xb := by
          have hmk : ZerothHomotopy.mk wv = ZerothHomotopy.mk xb := hcw.trans hxbmk.symm
          rw [mem_pathComponent_iff]
          exact (Quotient.exact hmk).symm
        have hJoinedIn : JoinedIn (pathComponent xb) wv xb :=
          isPathConnected_pathComponent.joinedIn wv hwcomp xb (mem_pathComponent_self xb)
        have hJoinedInY : JoinedIn Y wv xb := hJoinedIn.mono hxbcompSubY
        exact Or.inr (Quotient.sound hJoinedInY.joined_subtype)

/-! ## Zeroth-homotopy transport under homeomorphism: `HasExactlyTwoZerothHomotopyClasses` transports along a homeomorphism -/

theorem hasExactlyTwoZerothHomotopyClasses_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : HasExactlyTwoZerothHomotopyClasses X) :
    HasExactlyTwoZerothHomotopyClasses Y := by
  classical
  obtain ⟨a, b, hab, hall⟩ := h
  set F : ZerothHomotopy X → ZerothHomotopy Y :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (e x))
      (fun {_ _} p => ZerothHomotopy.sound (p.map e.continuous)) with hFdef
  set G : ZerothHomotopy Y → ZerothHomotopy X :=
    ZerothHomotopy.lift (fun y => ZerothHomotopy.mk (e.symm y))
      (fun {_ _} p => ZerothHomotopy.sound (p.map e.symm.continuous)) with hGdef
  have hFG : ∀ c, F (G c) = c := by
    intro c
    induction c using ZerothHomotopy.rec with
    | mk y =>
      show F (ZerothHomotopy.mk (e.symm y)) = ZerothHomotopy.mk y
      rw [hFdef, ZerothHomotopy.lift_mk]
      exact congrArg ZerothHomotopy.mk (e.apply_symm_apply y)
  have hGF : ∀ c, G (F c) = c := by
    intro c
    induction c using ZerothHomotopy.rec with
    | mk x =>
      show G (ZerothHomotopy.mk (e x)) = ZerothHomotopy.mk x
      rw [hGdef, ZerothHomotopy.lift_mk]
      exact congrArg ZerothHomotopy.mk (e.symm_apply_apply x)
  refine ⟨F a, F b, ?_, ?_⟩
  · intro hcontra
    apply hab
    have hGeq := congrArg G hcontra
    rwa [hGF, hGF] at hGeq
  · intro c
    rcases hall (G c) with hc | hc
    · left; rw [← hFG c, hc]
    · right; rw [← hFG c, hc]

/-! ## Planar Jordan-curve reduced-H₀ assembly -/

open NormSphereTransport

theorem planarJordanCurveComplementReducedH0RankOne (h : C(↥(Sph 1), ℝ × ℝ)) (hinj : Function.Injective h) :
    ComplementReducedH0RankOne (Set.range h) := by
  classical
  set infty : Ω := northPole 2 with hinftydef
  set eA : ↥(({infty}ᶜ) : Set Ω) ≃ₜ ES 2 := sphereMinusPointHomeo 2 infty with heAdef
  set ι : ES 2 ≃ₜ ↥(({infty}ᶜ) : Set Ω) := eA.symm with hιdef
  set hΩraw : ↥(Sph 1) → Ω := fun t => (ι (planeCoordinates.symm (h t)) : Ω) with hΩrawdef
  have hΩcont : Continuous hΩraw :=
    continuous_subtype_val.comp
      (ι.continuous.comp (planeCoordinates.symm.continuous.comp h.continuous))
  set hΩ : C(↥(Sph 1), Ω) := ⟨hΩraw, hΩcont⟩ with hΩdef
  have hΩinj : Function.Injective hΩ := by
    intro s t hst
    have hval : (ι (planeCoordinates.symm (h s)) : Ω)
        = (ι (planeCoordinates.symm (h t)) : Ω) := hst
    have hsub := Subtype.ext hval
    exact hinj (planeCoordinates.symm.injective (ι.injective hsub))
  set K' : Set Ω := Set.range hΩ with hK'def
  have hinftyK' : infty ∉ K' := by
    rintro ⟨t, ht⟩
    exact (ι (planeCoordinates.symm (h t))).property ht
  have hK'compact : IsCompact K' := isCompact_range hΩ.continuous
  obtain ⟨eM5⟩ := sphereEmbeddedCircleComplementHomology hΩ hΩinj
  set A : Type := ↥((K'ᶜ) : Set Ω) with hAdef
  set infty' : A := ⟨infty, hinftyK'⟩ with hinftydef'
  haveI : Nonempty A := ⟨infty'⟩
  obtain ⟨eRedA⟩ : Nonempty (reducedZero A ≃ₗ[ℤ] ℤ) :=
    reducedZero_equiv_int_of_homology0_equiv_prod_int eM5
  have hTwoA : HasExactlyTwoZerothHomotopyClasses A :=
    exactlyTwoZerothHomotopyClasses_of_reducedZero_equiv_Z ⟨eRedA⟩
  -- pick a second point `q ≠ infty`, `q ∉ K'`, representing the *other* class
  have hTwoA' := hTwoA
  obtain ⟨aC, bC, habC, hallC⟩ := hTwoA'
  set Ainfty : ZerothHomotopy A := ZerothHomotopy.mk infty' with hAinftydef
  obtain ⟨bOther, hbOtherNe, hallOther⟩ :
      ∃ b0 : ZerothHomotopy A, Ainfty ≠ b0 ∧ ∀ c, c = Ainfty ∨ c = b0 := by
    rcases hallC Ainfty with h1 | h1
    · refine ⟨bC, by rw [h1]; exact habC, fun c => ?_⟩
      rcases hallC c with hc | hc
      · exact Or.inl (hc.trans h1.symm)
      · exact Or.inr hc
    · refine ⟨aC, by rw [h1]; exact habC.symm, fun c => ?_⟩
      rcases hallC c with hc | hc
      · exact Or.inr hc
      · exact Or.inl (hc.trans h1.symm)
  obtain ⟨xbA, hxbAmk⟩ := ZerothHomotopy.mk_surjective bOther
  set q : Ω := xbA.val with hqdef
  have hinftyq : infty ≠ q := by
    intro heq
    apply hbOtherNe
    have hxbeq : xbA = infty' := Subtype.ext heq.symm
    rw [← hxbAmk, hxbeq]
  have hqK' : q ∉ K' := xbA.property
  -- build the local witness on `Ω`, transport it into `A`
  obtain ⟨N, hNo, hNv, hNC, hNpunc, hNfull⟩ :=
    sphere_exists_punctured_pathConnected_nbhd_avoiding infty q hinftyq K' hK'compact
      hinftyK' hqK'
  have hNsubKc : N ⊆ (K'ᶜ : Set Ω) := by
    intro x hx hxK'
    have hmem : x ∈ N ∩ K' := ⟨hx, hxK'⟩
    rw [hNC] at hmem
    exact hmem
  set N_A : Set A := Subtype.val ⁻¹' N with hN_Adef
  have hN_Aopen : IsOpen N_A := hNo.preimage continuous_subtype_val
  have hN_Ainfty : infty' ∈ N_A := hNv
  have hN_Apunc : IsPathConnected (N_A \ {infty'}) := by
    have heqset : (Subtype.val ⁻¹' (N \ {infty}) : Set A) = N_A \ {infty'} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_diff, Set.mem_singleton_iff, hN_Adef]
      constructor
      · rintro ⟨hxN, hxne⟩; exact ⟨hxN, fun hh => hxne (congrArg Subtype.val hh)⟩
      · rintro ⟨hxN, hxne⟩; exact ⟨hxN, fun hh => hxne (Subtype.ext hh)⟩
    rw [← heqset]
    exact hNpunc.preimage_coe (fun x hx => hNsubKc hx.1)
  have hN_Afull : IsPathConnected N_A := hNfull.preimage_coe hNsubKc
  haveI hΩlpc : LocallyPathConnectedSpace Ω := sphere_locallyPathConnected
  haveI hAlpc : LocallyPathConnectedSpace A :=
    hK'compact.isClosed.isOpen_compl.locallyPathConnectedSpace
  have hTwoY : HasExactlyTwoZerothHomotopyClasses ({x : A | x ≠ infty'} : Set A) :=
    hasExactlyTwo_of_delete_point infty' hTwoA N_A hN_Aopen hN_Ainfty hN_Apunc hN_Afull
  -- identify `{x : A | x ≠ infty'}` with `planarComplement (range h)` explicitly
  set Y : Set A := {x : A | x ≠ infty'} with hYdef
  set flattenY : ↥Y ≃ₜ ↥(((K'ᶜ : Set Ω) ∩ ({infty}ᶜ : Set Ω))) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, fun hh => x.property (Subtype.ext hh)⟩
      invFun := fun w => ⟨⟨w.val, w.property.1⟩, fun hh => w.property.2 (congrArg Subtype.val hh)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ } with hflattenYdef
  set natInter : ↥(((K'ᶜ : Set Ω) ∩ ({infty}ᶜ : Set Ω))) ≃ₜ
      ↥({z : ↥(({infty}ᶜ) : Set Ω) | z.val ∈ (K'ᶜ : Set Ω)}) :=
    { toFun := fun w => ⟨⟨w.val, w.property.2⟩, w.property.1⟩
      invFun := fun z => ⟨z.val.val, z.property, z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
    with hnatInterdef
  have h_iff : ∀ z : ↥(({infty}ᶜ) : Set Ω),
      z.val ∈ (K'ᶜ : Set Ω) ↔ planeCoordinates (eA z) ∉ Set.range h := by
    intro z
    constructor
    · intro hz hcontra
      obtain ⟨t, ht⟩ := hcontra
      apply hz
      refine ⟨t, ?_⟩
      show (ι (planeCoordinates.symm (h t)) : Ω) = z.val
      rw [ht, planeCoordinates.symm_apply_apply, hιdef]
      show (eA.symm (eA z) : Ω) = z.val
      rw [eA.symm_apply_apply]
    · intro hz hzK'
      obtain ⟨t, ht⟩ := hzK'
      apply hz
      refine ⟨t, ?_⟩
      have hvaleq : (ι (planeCoordinates.symm (h t)) : Ω) = z.val := ht
      have hsub : ι (planeCoordinates.symm (h t)) = z := Subtype.ext hvaleq
      have heA : eA (ι (planeCoordinates.symm (h t))) = eA z := congrArg eA hsub
      rw [hιdef] at heA
      show h t = planeCoordinates (eA z)
      rw [← heA, eA.apply_symm_apply, planeCoordinates.apply_symm_apply]
  set chartEquiv : ↥({z : ↥(({infty}ᶜ) : Set Ω) | z.val ∈ (K'ᶜ : Set Ω)}) ≃ₜ
      ↥({y : ES 2 | planeCoordinates y ∉ Set.range h}) := eA.subtype h_iff with hchartEquivdef
  set finalEquiv : ↥({y : ES 2 | planeCoordinates y ∉ Set.range h}) ≃ₜ
      ↥(planarComplement (Set.range h)) :=
    planeCoordinates.toHomeomorph.subtype (fun y => Iff.rfl) with hfinalEquivdef
  set fullEquiv : ↥Y ≃ₜ ↥(planarComplement (Set.range h)) :=
    ((flattenY.trans natInter).trans chartEquiv).trans finalEquiv with hfullEquivdef
  have hTwoPlanar : HasExactlyTwoZerothHomotopyClasses ↥(planarComplement (Set.range h)) :=
    hasExactlyTwoZerothHomotopyClasses_of_homeomorph fullEquiv hTwoY
  exact reducedZero_equiv_int_of_exactlyTwoZerothHomotopyClasses hTwoPlanar


end Sources.DiskUnionSeparation
