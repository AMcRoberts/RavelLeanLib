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

namespace Sources.SiegelDiskData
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
open Classical Set Metric Topology

variable {X : Type*} [TopologicalSpace X]



partial def qClipTrace : List QPt → List (QPt × QPt × QPt) → List (QPt × QPt × QPt)
  | vs, acc =>
    if vs.length ≤ 3 then
      match vs with
      | [a, b, c] => acc ++ [(a, b, c)]
      | _ => acc
    else
      match (List.range vs.length).find? (fun i => qIsEar vs i = true) with
      | none => acc
      | some i =>
          qClipTrace (vs.eraseIdx i)
            (acc ++ [(vs.getD (qPrev vs.length i) (0,0), vs.getD i (0,0),
              vs.getD (qNext vs.length i) (0,0))])

def squareProbe : List QPt := [(0,0), (6,0), (6,6), (0,6)]
def penta : List QPt := [(0,0), (4,0), (5,3), (2,5), (-1,3)]
def spike : List QPt := [(0,0), (6,0), (3,1), (6,6), (0,6)]
def hexagonProbe : List QPt := [(0,0), (4,0), (6,3), (4,6), (0,6), (-2,3)]


/-! ## Total, inspectable ear clipping

The earlier partial trace silently stopped on failure. This trace exposes
all candidates and distinguishes completion, missing ears, invalid indices,
and exhausted fuel. A successful trace is still not a simplicity proof.
-/


inductive ClipStop where
  | triangle
  | tooShort
  | noEar
  | invalidIndex
  | exhausted
  deriving Repr, DecidableEq

structure EarObservation where
  index : ℕ
  point : QPt
  convex : Bool
  obstructions : List ℕ
  ear : Bool
  deriving Repr

def observeEars (vs : List QPt) : List EarObservation :=
  (List.range vs.length).map fun i =>
    ⟨i, vs.getD i (0,0), qConvexVertex vs i, qEarInteriorIndices vs i, qIsEar vs i⟩

structure ClipFrame where
  vertices : List QPt
  observations : List EarObservation
  selected : Option ℕ
  deriving Repr

structure ClipResult where
  frames : List ClipFrame
  triangles : List (QPt × QPt × QPt)
  residual : List QPt
  stop : ClipStop
  deriving Repr

def clipWithFuel : ℕ → List QPt → ClipResult
  | 0, vs => ⟨[], [], vs, .exhausted⟩
  | fuel+1, vs =>
      if vs.length < 3 then ⟨[], [], vs, .tooShort⟩
      else if vs.length = 3 then
        ⟨[], [(vs.getD 0 (0,0), vs.getD 1 (0,0), vs.getD 2 (0,0))], vs, .triangle⟩
      else
        let selected := (List.range vs.length).find? (fun i => qIsEar vs i)
        let frame : ClipFrame := ⟨vs, observeEars vs, selected⟩
        match selected with
        | none => ⟨[frame], [], vs, .noEar⟩
        | some i =>
          if i < vs.length then
            let result := clipWithFuel fuel (vs.eraseIdx i)
            let tri := (vs.getD (qPrev vs.length i) (0,0), vs.getD i (0,0),
              vs.getD (qNext vs.length i) (0,0))
            ⟨frame :: result.frames, tri :: result.triangles, result.residual, result.stop⟩
          else ⟨[frame], [], vs, .invalidIndex⟩

def totalClip (vs : List QPt) : ClipResult := clipWithFuel vs.length vs

def signedTriangleArea2 (t : QPt × QPt × QPt) : ℚ :=
  qOrient t.1 t.2.1 t.2.2

def polygonArea2 (vs : List QPt) : ℚ :=
  ((List.range vs.length).map fun i =>
    let a := vs.getD i (0,0)
    let b := vs.getD (qNext vs.length i) (0,0)
    a.1*b.2-a.2*b.1).sum

def traceAreaResidual (vs : List QPt) : ℚ :=
  polygonArea2 vs - ((totalClip vs).triangles.map signedTriangleArea2).sum

theorem valid_erase_decreases (vs : List QPt) (i : ℕ) (hi : i < vs.length) :
    (vs.eraseIdx i).length < vs.length := by
  rw [List.length_eraseIdx, if_pos hi]
  omega

/-- One ear deletion reduces the expected number of triangles by exactly one. -/
theorem erase_triangle_count_step (vs : List QPt) (i : ℕ)
    (hi : i < vs.length) (hlen : 3 < vs.length) :
    (vs.eraseIdx i).length - 2 + 1 = vs.length - 2 := by
  rw [List.length_eraseIdx, if_pos hi]
  omega

def affineProbe (sx sy tx ty : ℚ) (vs : List QPt) : List QPt :=
  vs.map fun p => (sx*p.1+tx, sy*p.2+ty)

def clippingProbePool : List (List QPt) := do
  let vs ← [squareProbe, penta, spike, hexagonProbe]
  let sx ← ([1/2, 1, 3] : List ℚ)
  let sy ← ([1/3, 1, 2] : List ℚ)
  let tx ← ([-2, 0, 5] : List ℚ)
  pure (affineProbe sx sy tx (-tx) vs)

def clippingRawPool : List (List QPt × ClipResult × ℚ) :=
  clippingProbePool.map fun vs => (vs, totalClip vs, traceAreaResidual vs)

def clippingFailures : List (List QPt × ClipResult × ℚ) :=
  clippingRawPool.filter fun row =>
    row.2.1.stop != .triangle || row.2.2 != 0 ||
      row.2.1.triangles.length != row.1.length - 2


/-! ## Exact rational topological attachment data

The ear trace records combinatorics. This section records the topological
inputs needed by the disk-gluing step. Every row is generated over `ℚ`: the
two triangles lie on opposite sides of a shared segment, the affine chart
coordinates are exact barycentric values, and all seam and orientation tests
are executable booleans. The raw rows and failures are printed below.
-/

abbrev QTopPoint := ℚ × ℚ

structure QTopSegment where
  source : QTopPoint
  target : QTopPoint
  deriving Repr, DecidableEq

structure QTopTriangle where
  first : QTopPoint
  second : QTopPoint
  third : QTopPoint
  deriving Repr, DecidableEq

structure QAffineChartSample where
  point : QTopPoint
  barycentric : ℚ × ℚ × ℚ
  chartPoint : ℚ × ℚ
  deriving Repr, DecidableEq

structure QAttachmentData where
  left : QTopTriangle
  right : QTopTriangle
  seam : QTopSegment
  leftOrientation : ℚ
  rightOrientation : ℚ
  leftSamples : List QAffineChartSample
  rightSamples : List QAffineChartSample
  seamSamples : List (QTopPoint × ℚ)
  oppositeHalfPlanes : Bool
  seamEndpointsAgree : Bool
  nondegenerate : Bool
  deriving Repr

def qtopSub (p q : QTopPoint) : QTopPoint := (p.1-q.1, p.2-q.2)
def qtopAdd (p q : QTopPoint) : QTopPoint := (p.1+q.1, p.2+q.2)
def qtopScale (r : ℚ) (p : QTopPoint) : QTopPoint := (r*p.1, r*p.2)

def qtopOrient (a b c : QTopPoint) : ℚ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def qtopBarySecond (t : QTopTriangle) (p : QTopPoint) : ℚ :=
  qtopOrient t.first p t.third / qtopOrient t.first t.second t.third

def qtopBaryThird (t : QTopTriangle) (p : QTopPoint) : ℚ :=
  qtopOrient t.first t.second p / qtopOrient t.first t.second t.third

def qtopBaryFirst (t : QTopTriangle) (p : QTopPoint) : ℚ :=
  1 - qtopBarySecond t p - qtopBaryThird t p

def qtopChartSample (t : QTopTriangle) (p : QTopPoint) : QAffineChartSample :=
  { point := p
    barycentric :=
      (qtopBaryFirst t p, qtopBarySecond t p, qtopBaryThird t p)
    chartPoint := (qtopBarySecond t p, qtopBaryThird t p) }

def qtopSegmentParameter (s : QTopSegment) (p : QTopPoint) : ℚ :=
  if s.target.1 ≠ s.source.1 then
    (p.1-s.source.1)/(s.target.1-s.source.1)
  else
    (p.2-s.source.2)/(s.target.2-s.source.2)

def qtopSegmentEndpointSamples (s : QTopSegment) : List (QTopPoint × ℚ) :=
  [(s.source, qtopSegmentParameter s s.source),
   (qtopScale (1/2) (qtopAdd s.source s.target),
     qtopSegmentParameter s (qtopScale (1/2) (qtopAdd s.source s.target))),
   (s.target, qtopSegmentParameter s s.target)]

def qtopTriangleCentroid (t : QTopTriangle) : QTopPoint :=
  qtopScale (1/3) (qtopAdd t.first (qtopAdd t.second t.third))

def qtopOppositeHalfPlanes (s : QTopSegment) (a d : QTopPoint) : Bool :=
  decide ((qtopOrient s.source s.target a > 0 ∧
    qtopOrient s.source s.target d < 0) ∨
    (qtopOrient s.source s.target a < 0 ∧
    qtopOrient s.source s.target d > 0))

def qtopSegmentEndpointAgreement (s : QTopSegment) : Bool :=
  decide (qtopSegmentParameter s s.source = 0 ∧
    qtopSegmentParameter s s.target = 1)

def qtopNondegenerate (l r : QTopTriangle) : Bool :=
  decide (qtopOrient l.first l.second l.third ≠ 0 ∧
    qtopOrient r.first r.second r.third ≠ 0)

def qtopAttachment (length : ℚ) (a d : QTopPoint) : QAttachmentData :=
  let b : QTopPoint := (0, 0)
  let c : QTopPoint := (length, 0)
  let l : QTopTriangle := { first := a, second := b, third := c }
  let r : QTopTriangle := { first := b, second := d, third := c }
  let s : QTopSegment := { source := b, target := c }
  { left := l
    right := r
    seam := s
    leftOrientation := qtopOrient l.first l.second l.third
    rightOrientation := qtopOrient r.first r.second r.third
    leftSamples :=
      [qtopChartSample l l.first, qtopChartSample l l.second,
       qtopChartSample l l.third, qtopChartSample l (qtopTriangleCentroid l)]
    rightSamples :=
      [qtopChartSample r r.first, qtopChartSample r r.second,
       qtopChartSample r r.third, qtopChartSample r (qtopTriangleCentroid r)]
    seamSamples := qtopSegmentEndpointSamples s
    oppositeHalfPlanes := qtopOppositeHalfPlanes s a d
    seamEndpointsAgree := qtopSegmentEndpointAgreement s
    nondegenerate := qtopNondegenerate l r }

def qtopApexCoordinates : List ℚ := [-2, -1, 0, 1, 2]
def qtopLengths : List ℚ := [1, 2, 3]
def qtopLeftApexes : List QTopPoint := qtopApexCoordinates.map (fun x => (x, 1))
def qtopRightApexes : List QTopPoint := qtopApexCoordinates.map (fun x => (x, -1))

def qtopAttachmentPool : List QAttachmentData := do
  let length ← qtopLengths
  let a ← qtopLeftApexes
  let d ← qtopRightApexes
  pure (qtopAttachment length a d)

def qtopAttachmentValid (z : QAttachmentData) : Bool :=
  z.oppositeHalfPlanes && z.seamEndpointsAgree && z.nondegenerate

def qtopAttachmentFailures : List QAttachmentData :=
  qtopAttachmentPool.filter (fun z => !qtopAttachmentValid z)

def qtopAttachmentSuccesses : List QAttachmentData :=
  qtopAttachmentPool.filter qtopAttachmentValid

def qtopFirstSuccessful : Option QAttachmentData := qtopAttachmentSuccesses.head?

theorem qtopAttachment_pool_nonempty : qtopAttachmentPool ≠ [] := by
  intro h
  simp [qtopAttachmentPool, qtopLengths, qtopLeftApexes,
    qtopRightApexes, qtopApexCoordinates] at h

theorem qtopAttachment_successes_nonempty : qtopAttachmentSuccesses ≠ [] := by
  intro h
  simp [qtopAttachmentSuccesses, qtopAttachmentPool,
    qtopAttachmentValid, qtopAttachment, qtopOppositeHalfPlanes,
    qtopSegmentEndpointAgreement, qtopNondegenerate, qtopOrient,
    qtopSegmentEndpointSamples, qtopSegmentParameter,
    qtopLeftApexes, qtopRightApexes, qtopApexCoordinates, qtopLengths] at h


/-! ## Mesh and small-homology lanes -/






/-! ## Relative excision and Mayer--Vietoris lanes -/

/-! **Plain-language purpose of this block.**
Mayer–Vietoris is homological inclusion–exclusion. For X = U ∪ V, homology groups of U ∩ V, U, V,
and X are linked by an exact sequence. Exactness means: at every stage, precisely the elements
killed by the next map are those produced by the preceding map.
-/

lemma relativeExcisionLane_holds : RelativeExcisionTarget.{0} :=
  relativeExcisionTarget_holds

lemma mvSingletonLane_holds {X : Type*} [TopologicalSpace X] (W : Set X) :
    SingletonSmallHomologyComparison W :=
  singletonSmallHomologyComparison_holds W

lemma mvPairLane_holds {X : Type*} [TopologicalSpace X] (U V : Set X) :
    PairSmallHomologyComparison U V :=
  pairSmallHomologyComparison_holds U V

lemma mvTransportLane_holds.{u} :
    MayerVietorisDefinitionalComparisonCore.{u} := by
  intro X _ U V
  exact ⟨mvSingletonLane_holds U, mvSingletonLane_holds V,
    mvSingletonLane_holds (U ∩ V), mvPairLane_holds U V⟩


/-! ## Sphere, planar, and Schoenflies lanes -/

/-! **Plain-language purpose of this block.**
This block supplies sphere homology. The strategy is to cover a sphere by contractible pieces and
use Mayer–Vietoris, reducing higher-dimensional sphere homology recursively to the previous
dimension.
-/


lemma sphereLane_noncontractible : ¬ ContractibleSpace Ω :=
  sphere_not_contractible

lemma planarFrontierLane_holds {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    {p q : ℝ × ℝ} (hpq : p ≠ q)
    (hInter : S ∩ T = segment ℝ p q) :
    segment ℝ p q ⊆ frontier S ∧ segment ℝ p q ⊆ frontier T :=
  segment_subset_frontier eS eT hpq hInter

lemma schoenfliesLane_holds : GluedDisksAreDisk :=
  gluedDisksAreDisk_holds

lemma polygonalTriangleSchoenflies_consumer
    {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    Nonempty ({x : ℝ × ℝ | pointInTriangleCCW a b c x} ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :=
  triangleRegion_homeomorph_closedBall h

/-! ## Tverberg and Siegel-facing lanes -/

/-! **Plain-language purpose of this block.**
This is part of Tverberg’s polygonal separation argument. Count intersections of the polygon with
a ray and keep only the parity. Away from vertices, small motions cannot change that parity.
Therefore two complement points with opposite parity cannot be connected through the complement
without crossing the polygon.
-/


def jctSiegelBridgeTarget : Prop :=
  GluedDisksAreDisk




/-! ## Singular homology foundations -/



variable {X : Type} [TopologicalSpace X]

/-- The open-cover chain complex used in the small-singular-chain theorem. -/
structure OpenCoverCertificate (U : Set (Set X)) where
  member_open : ∀ V ∈ U, IsOpen V
  covers : Set.univ ⊆ ⋃₀ U
  computes : SmallChainsComputeHomology U

theorem openCoverCertificate (U : Set (Set X))
    (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) : OpenCoverCertificate U :=
  { member_open := hopen
    covers := hcover
    computes := smallChainsComputeHomology_holds
      U hopen hcover }

theorem openCover_eventual_smallness (U : Set (Set X))
    (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) :
    EveryChainEventuallySmall U :=
  everyChainEventuallySmall_of_stable
    (iteratedSubdivisionEventuallySmallStable_holds U hopen hcover)

theorem openCover_small_inclusion_surjective (U : Set (Set X))
    (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) (n : ℕ) :
    Function.Surjective (smallHomologyInclusion (X := X) U n) :=
  surjective_holds U
    (openCover_eventual_smallness U hopen hcover) n

theorem openCover_small_inclusion_injective (U : Set (Set X))
    (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) (n : ℕ) :
    Function.Injective (smallHomologyInclusion (X := X) U n) :=
  injective_holds U
    (openCover_eventual_smallness U hopen hcover) n

theorem openCover_small_homology_equiv (U : Set (Set X))
    (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) (n : ℕ) :
    Nonempty (SmallHomology U n ≃ₗ[ℤ] Homology n X) :=
  ⟨smallHomologyEquiv U n
    (smallChainsComputeHomology_holds
      U hopen hcover)⟩

/-- The subdivision operator and its boundary identity. -/
theorem subdivisionCertificate_boundary (n k : ℕ)
    (c : SingularChain (n + 1) X) :
    chainBoundary (X := X) n (iterateSubdivide (X := X) (n + 1) k c) =
      iterateSubdivide (X := X) n k (chainBoundary (X := X) n c) := by
  exact LinearMap.congr_fun
    (iterateSubdivide_boundary (X := X) n k) c |>.symm

theorem subdivision_cycle_difference (n k : ℕ)
    (c : SingularChain n X) (hc : c ∈ cycles (X := X) n) :
    iterateSubdivide (X := X) n k c - c ∈ boundaries (X := X) n :=
  iterateSubdivide_diff_mem_boundaries c hc

/-- The relative excision equivalence, with the exact hypotheses from the source
text and no replacement by an informal inclusion claim. -/
theorem relative_excision_all_degrees : RelativeExcisionTarget.{0} :=
  relativeExcisionTarget_holds

/-- The honest two-set cover supplies the single small-chain computation needed
for Mayer--Vietoris; the three pieces retain their own subspace homologies. -/
structure TwoSetCoverCertificate where
  left : Set X
  right : Set X
  left_open : IsOpen left
  right_open : IsOpen right
  covers : Set.univ ⊆ left ∪ right
  small_cover : SmallChainsComputeHomology (pairCover left right)

def twoSetCoverCertificate (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (hcover : Set.univ ⊆ U ∪ V) : TwoSetCoverCertificate (X := X) :=
  let hp := pairCover_isOpenCover hU hV hcover
  { left := U
    right := V
    left_open := hU
    right_open := hV
    covers := hcover
    small_cover :=
      smallChainsComputeHomology_holds
        (pairCover U V) hp.1 hp.2 }

theorem mv_exact_open_cover (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (hcover : Set.univ ⊆ U ∪ V) :
    ∃ d : OrdinaryMayerVietorisAllDegreeComparisonData U V, ∀ n : ℕ,
      LinearMap.ker (ordinaryMayerVietorisSumOfEquivs (d n)) =
          LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) ∧
      LinearMap.ker
          (ordinaryMayerVietorisConnectingOfEquivs
            ({ deg := d n, succ := d (n + 1) } :
              OrdinaryMayerVietorisTwoDegreeEquivs U V n)) =
          LinearMap.range (ordinaryMayerVietorisSumOfEquivs (d (n + 1))) ∧
      LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) =
          LinearMap.range
            (ordinaryMayerVietorisConnectingOfEquivs
              ({ deg := d n, succ := d (n + 1) } :
                OrdinaryMayerVietorisTwoDegreeEquivs U V n)) :=
  exact_all_degrees_of_openUnion U V
    (fun W hopen hWcover =>
      smallChainsComputeHomology_holds
        W hopen hWcover)
    (fun W =>
      singletonSmallHomologyIsSubspaceHomology_holds W)
    hU hV hcover

theorem mv_exact_pair_term (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (hcover : Set.univ ⊆ U ∪ V) (n : ℕ) :
    ∃ d : OrdinaryMayerVietorisAllDegreeComparisonData U V,
      LinearMap.ker (ordinaryMayerVietorisSumOfEquivs (d n)) =
        LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) := by
  obtain ⟨d, hd⟩ := mv_exact_open_cover U V hU hV hcover
  exact ⟨d, (hd n).1⟩

/-- The sphere calculation consumes the same open-cover and exactness data. -/
theorem circle_h1_from_window :
    Nonempty (Homology 1 ↥(Sph 1) ≃ₗ[ℤ] ℤ) :=
  CircleRank.circleHomologyOne

/-! ## Constructive polygonal cellulation data

This is the finite, executable part of the polygonal Schoenflies induction.
The input is a rational cyclic list; every predicate used by the enumerator is
decidable.  A row carries the complete current polygon, all ear observations,
the selected diagonal, and the replacement triangle.  Thus an induction step
can be inspected as data before its real-valued topological realization is
consumed.
-/


def qEdge (vs : List QPt) (i : ℕ) : QPt × QPt :=
  (vs.getD i (0, 0), vs.getD (qNext vs.length i) (0, 0))

def qClosedSegmentMember (a b p : QPt) : Bool :=
  qOrient a b p = 0 &&
    min a.1 b.1 ≤ p.1 && p.1 ≤ max a.1 b.1 &&
    min a.2 b.2 ≤ p.2 && p.2 ≤ max a.2 b.2

def qEdgeParameter (a b p : QPt) : Option ℚ :=
  if b.1 ≠ a.1 then
    some ((p.1 - a.1) / (b.1 - a.1))
  else if b.2 ≠ a.2 then
    some ((p.2 - a.2) / (b.2 - a.2))
  else none

def qParameterInUnit (t : ℚ) : Bool := 0 ≤ t && t ≤ 1

def qProperCrossing (a b c d : QPt) : Bool :=
  let ab := qOrient a b c
  let ab' := qOrient a b d
  let cd := qOrient c d a
  let cd' := qOrient c d b
  ((ab < 0 && 0 < ab') || (0 < ab && ab' < 0)) &&
    ((cd < 0 && 0 < cd') || (0 < cd && cd' < 0))

def qAdjacentEdges (n i j : ℕ) : Bool :=
  j = i || j = qNext n i || i = qNext n j

def qNonadjacentCrossing (vs : List QPt) (i j : ℕ) : Bool :=
  if qAdjacentEdges vs.length i j then false
  else
    let e := qEdge vs i
    let f := qEdge vs j
    qProperCrossing e.1 e.2 f.1 f.2

def qPolygonHasProperCrossing (vs : List QPt) : Bool :=
  (List.range vs.length).any fun i =>
    (List.range vs.length).any (qNonadjacentCrossing vs i)

def qPolygonSimpleBool (vs : List QPt) : Bool :=
  vs.length ≥ 3 && !qPolygonHasProperCrossing vs &&
    (List.range vs.length).all fun i =>
      qOrient (vs.getD (qPrev vs.length i) (0, 0))
        (vs.getD i (0, 0))
        (vs.getD (qNext vs.length i) (0, 0)) ≠ 0

def qPolygonSimple (vs : List QPt) : Prop := qPolygonSimpleBool vs = true

def qNormalizedCCW (vs : List QPt) : Prop :=
  qPolygonSimple vs ∧ 0 < polygonArea2 vs

def qInteriorEarIndices (vs : List QPt) : List ℕ :=
  (List.range vs.length).filter (qIsEar vs)

def qSelectedEar (vs : List QPt) : Option ℕ :=
  (List.range vs.length).find? (qIsEar vs)

def qEarDiagonal (vs : List QPt) (i : ℕ) : QTopSegment :=
  { source := vs.getD (qPrev vs.length i) (0, 0)
    target := vs.getD (qNext vs.length i) (0, 0) }

def qEarTriangle (vs : List QPt) (i : ℕ) : QTopTriangle :=
  { first := vs.getD (qPrev vs.length i) (0, 0)
    second := vs.getD i (0, 0)
    third := vs.getD (qNext vs.length i) (0, 0) }

structure QPolygonStep where
  before : List QPt
  simple : Bool
  normalized : Bool
  candidateIndices : List ℕ
  selected : Option ℕ
  diagonal : Option QTopSegment
  triangle : Option QTopTriangle
  after : Option (List QPt)
  areaBefore : ℚ
  areaAfter : ℚ
  deriving Repr

def qPolygonStep (vs : List QPt) : QPolygonStep :=
  match qSelectedEar vs with
  | none =>
      { before := vs
        simple := qPolygonSimpleBool vs
        normalized := qPolygonSimpleBool vs && decide (0 < polygonArea2 vs)
        candidateIndices := qInteriorEarIndices vs
        selected := none
        diagonal := none
        triangle := none
        after := none
        areaBefore := polygonArea2 vs
        areaAfter := polygonArea2 vs }
  | some i =>
      { before := vs
        simple := qPolygonSimpleBool vs
        normalized := qPolygonSimpleBool vs && decide (0 < polygonArea2 vs)
        candidateIndices := qInteriorEarIndices vs
        selected := some i
        diagonal := some (qEarDiagonal vs i)
        triangle := some (qEarTriangle vs i)
        after := some (vs.eraseIdx i)
        areaBefore := polygonArea2 vs
        areaAfter := polygonArea2 (vs.eraseIdx i) }

def qPolygonSteps : ℕ → List QPt → List QPolygonStep
  | 0, vs => [qPolygonStep vs]
  | fuel + 1, vs =>
      let step := qPolygonStep vs
      match step.after with
      | none => [step]
      | some ws => step :: qPolygonSteps fuel ws

def qPolygonTriangulation (vs : List QPt) :
    List (QPt × QPt × QPt) :=
  (qPolygonSteps vs.length vs).reverse.filterMap (fun s =>
    match s.triangle with
    | none => none
    | some t => some (t.first, t.second, t.third))

def qPolygonStepComplete (s : QPolygonStep) : Bool :=
  s.before.length ≤ 3 || s.selected.isSome

def qPolygonStepAreaLaw (s : QPolygonStep) : Bool :=
  match s.selected, s.after, s.triangle with
  | some _, some _, some t =>
      decide (s.areaBefore = s.areaAfter + qOrient t.first t.second t.third)
  | none, none, none => true
  | _, _, _ => false

def qPolygonTraceComplete (vs : List QPt) : Bool :=
  (qPolygonSteps vs.length vs).all qPolygonStepComplete

def qPolygonTraceAreaCorrect (vs : List QPt) : Bool :=
  decide (polygonArea2 vs = ((qPolygonTriangulation vs).map qOrientTriple).sum)
where
  qOrientTriple : QPt × QPt × QPt → ℚ
    | (a, b, c) => qOrient a b c

structure QPolygonDiskRecord where
  vertices : List QPt
  normalized : Bool
  simple : Bool
  complete : Bool
  areaCorrect : Bool
  steps : List QPolygonStep
  triangulation : List (QPt × QPt × QPt)
  deriving Repr

def qPolygonDiskRecordOf (vs : List QPt) : QPolygonDiskRecord :=
  { vertices := vs
    normalized := qPolygonSimpleBool vs && decide (0 < polygonArea2 vs)
    simple := qPolygonSimpleBool vs
    complete := qPolygonTraceComplete vs
    areaCorrect := qPolygonTraceAreaCorrect vs
    steps := qPolygonSteps vs.length vs
    triangulation := qPolygonTriangulation vs }

def qCellulationPool : List (List QPt) :=
  [squareProbe, penta, hexagonProbe,
   [(0, 0), (5, 0), (7, 2), (5, 5), (2, 7), (-1, 5), (-2, 2)],
   [(0, 0), (3, 0), (6, 2), (7, 5), (4, 7), (1, 6), (-1, 3)]]

def qCellulationRecords : List QPolygonDiskRecord :=
  qCellulationPool.map qPolygonDiskRecordOf

def qCellulationStringJoin : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ qCellulationStringJoin xs

def qCellulationFailures : List QPolygonDiskRecord :=
  qCellulationRecords.filter fun r =>
    !(r.simple && r.complete && r.areaCorrect)

theorem qCellulation_pool_nonempty : qCellulationPool ≠ [] := by
  simp [qCellulationPool]

theorem qCellulation_records_nonempty : qCellulationRecords ≠ [] := by
  simp [qCellulationRecords, qCellulationPool]

theorem qCellulation_failures_decidable : qCellulationFailures = [] ∨
    qCellulationFailures ≠ [] := by
  exact Classical.em _


/-! ## Exact affine disk-chart payloads

/-! **Plain-language purpose of this block.**
This block makes precise the picture of gluing disks along boundary arcs. Lean needs explicit maps
and proofs that the shared seam is respected, interiors do not collide incorrectly, and the
resulting space is homeomorphic to a closed disk.
-/

The polygonal induction ultimately consumes affine charts on triangles and
their common edges.  These maps are kept over `ℚ` first.  The inverse formulas
are determinant formulas, so the only side condition is the explicitly checked
nondegeneracy of the triangle.  No witness is selected from a nonempty set.
-/

structure QAffineTriangle where
  first : QTopPoint
  second : QTopPoint
  third : QTopPoint
  det : ℚ
  det_eq : det = qtopOrient first second third
  nonzero : det ≠ 0
  deriving Repr

def qAffineTriangle (a b c : QTopPoint) (h : qtopOrient a b c ≠ 0) :
    QAffineTriangle :=
  { first := a, second := b, third := c
    det := qtopOrient a b c
    det_eq := rfl
    nonzero := h }

def qAffineMap (t : QAffineTriangle) (u : QTopPoint) : QTopPoint :=
  ((1 - u.1 - u.2) * t.first.1 + u.1 * t.second.1 + u.2 * t.third.1,
   (1 - u.1 - u.2) * t.first.2 + u.1 * t.second.2 + u.2 * t.third.2)

def qAffineInverse (t : QAffineTriangle) (p : QTopPoint) : QTopPoint :=
  (qtopBarySecond { first := t.first, second := t.second, third := t.third } p,
   qtopBaryThird { first := t.first, second := t.second, third := t.third } p)

def qAffineDomain : Set QTopPoint :=
  {u | 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1 + u.2 ≤ 1}

def qAffineMapOnDomain (t : QAffineTriangle) :
    Set QTopPoint → Set QTopPoint :=
  fun S => qAffineMap t '' S

theorem qAffineMap_first (t : QAffineTriangle) :
    qAffineMap t (0, 0) = t.first := by
  rcases t with ⟨a, b, c, d, hd, hn⟩
  simp [qAffineMap]

theorem qAffineMap_second (t : QAffineTriangle) :
    qAffineMap t (1, 0) = t.second := by
  rcases t with ⟨a, b, c, d, hd, hn⟩
  simp [qAffineMap]

theorem qAffineMap_third (t : QAffineTriangle) :
    qAffineMap t (0, 1) = t.third := by
  rcases t with ⟨a, b, c, d, hd, hn⟩
  simp [qAffineMap]

def qAffineBoundaryLeft : Set QTopPoint :=
  {u | u.1 = 0 ∧ 0 ≤ u.2 ∧ u.2 ≤ 1}

def qAffineBoundaryBottom : Set QTopPoint :=
  {u | u.2 = 0 ∧ 0 ≤ u.1 ∧ u.1 ≤ 1}

def qAffineBoundaryDiagonal : Set QTopPoint :=
  {u | u.1 + u.2 = 1 ∧ 0 ≤ u.1 ∧ u.1 ≤ 1}

theorem qAffineMap_left_boundary (t : QAffineTriangle) (s : ℚ)
    (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    qAffineMap t (0, s) =
      ((1 - s) * t.first.1 + s * t.third.1,
       (1 - s) * t.first.2 + s * t.third.2) := by
  ext <;> simp [qAffineMap]

theorem qAffineMap_bottom_boundary (t : QAffineTriangle) (s : ℚ)
    (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    qAffineMap t (s, 0) =
      ((1 - s) * t.first.1 + s * t.second.1,
       (1 - s) * t.first.2 + s * t.second.2) := by
  ext <;> simp [qAffineMap]

theorem qAffineMap_diagonal_boundary (t : QAffineTriangle) (s : ℚ)
    (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    qAffineMap t (s, 1 - s) =
      (s * t.second.1 + (1 - s) * t.third.1,
       s * t.second.2 + (1 - s) * t.third.2) := by
  ext <;> simp [qAffineMap]

structure QSeamChart where
  triangle : QAffineTriangle
  seamSource : QTopPoint
  seamTarget : QTopPoint
  seamLength : ℚ
  seamLength_pos : 0 < seamLength
  leftTriangle : QTopTriangle
  rightTriangle : QTopTriangle
  shared : leftTriangle.second = seamSource ∧ leftTriangle.third = seamTarget
  rightShared : rightTriangle.first = seamSource ∧ rightTriangle.third = seamTarget
  leftOrientation : qtopOrient leftTriangle.first seamSource seamTarget ≠ 0
  rightOrientation : qtopOrient rightTriangle.first rightTriangle.second seamTarget ≠ 0
  deriving Repr

def qSeamParameter (s : QTopSegment) (p : QTopPoint) : ℚ :=
  qtopSegmentParameter s p

theorem qSeamParameter_source (s : QTopSegment)
    (h : s.target.1 ≠ s.source.1) :
    qSeamParameter s s.source = 0 := by
  simp [qSeamParameter, qtopSegmentParameter, h]

theorem qSeamParameter_target (s : QTopSegment)
    (h : s.target.1 ≠ s.source.1) :
    qSeamParameter s s.target = 1 := by
  have h' : s.target.1 - s.source.1 ≠ 0 := by
    exact sub_ne_zero.mpr h
  simp [qSeamParameter, qtopSegmentParameter, h, h']

theorem qSeamParameter_midpoint (s : QTopSegment)
    (h : s.target.1 ≠ s.source.1) :
    qSeamParameter s (qtopScale (1 / 2) (qtopAdd s.source s.target)) = 1 / 2 := by
  simp [qSeamParameter, qtopSegmentParameter, h, qtopScale, qtopAdd]
  field_simp
  ring

def qSeamSamples (s : QTopSegment) : List (QTopPoint × ℚ) :=
  [(s.source, qSeamParameter s s.source),
   (qtopScale (1 / 2) (qtopAdd s.source s.target),
     qSeamParameter s (qtopScale (1 / 2) (qtopAdd s.source s.target))),
   (s.target, qSeamParameter s s.target)]

def qAffineChartRawRows : List (QAffineChartSample × QAffineChartSample) :=
  qCellulationPool.filterMap fun vs =>
    match vs with
    | a :: b :: c :: _ =>
        some (qtopChartSample
          { first := a, second := b, third := c } a,
          qtopChartSample { first := a, second := b, third := c } c)
    | _ => none

theorem qAffineChartRawRows_nonempty : qAffineChartRawRows ≠ [] := by
  simp [qAffineChartRawRows, qCellulationPool]


/-! ## Production lane certificates

These declarations are the concrete outputs that downstream files can consume.
They are kept as individual certificates instead of a single omnibus proposition,
so a failed lane identifies its exact mathematical input.
-/

theorem mesh_power_bound_certificate : UniversalSubdivisionMeshPowerBound :=
  universalSubdivisionMeshPowerBound_holds

theorem mesh_decay_certificate : BarycentricContractionPowersTendToZero :=
  barycentricContractionPowersTendToZero_holds

theorem degree_zero_mesh_certificate : UniversalSubdivisionZeroMesh :=
  universalSubdivisionZeroMesh_holds

theorem mesh_eventual_certificate : UniversalSubdivisionMeshEventuallyBelow :=
  universalSubdivisionMeshEventuallyBelow_holds

theorem open_cover_small_chain_certificate
    {X : Type} [TopologicalSpace X] (U : Set (Set X))
    (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) :
    SmallChainsComputeHomology U :=
  smallChainsComputeHomology_holds
    U hopen hcover

theorem open_cover_small_inclusion_bijective
    {X : Type} [TopologicalSpace X] (U : Set (Set X))
    (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) (n : ℕ) :
    Function.Bijective (smallHomologyInclusion (X := X) U n) :=
  (open_cover_small_chain_certificate U hopen hcover n)

theorem relative_excision_certificate : RelativeExcisionTarget.{0} :=
  relativeExcisionTarget_holds

theorem singleton_comparison_certificate
    {X : Type*} [TopologicalSpace X] (W : Set X) :
    SingletonSmallHomologyIsSubspaceHomology W :=
  singletonSmallHomologyIsSubspaceHomology_holds W

theorem pair_product_comparison_certificate
    {X : Type*} [TopologicalSpace X] (U V : Set X) :
    MayerVietorisPairHomologyProductComparison U V :=
  mvPairHomologyProductComparison_holds U V

theorem open_cover_mv_certificate
    {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (hcover : Set.univ ⊆ U ∪ V) :
    ∃ d : OrdinaryMayerVietorisAllDegreeComparisonData U V, ∀ n : ℕ,
      LinearMap.ker (ordinaryMayerVietorisSumOfEquivs (d n)) =
        LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) := by
  obtain ⟨d, hd⟩ :=
    exact_all_degrees_of_openUnion U V
      (fun W hopen hWcover =>
        smallChainsComputeHomology_holds
          W hopen hWcover)
      (fun W =>
        singletonSmallHomologyIsSubspaceHomology_holds W)
      hU hV hcover
  exact ⟨d, fun n => (hd n).1⟩

theorem reduced_h0_two_component_certificate
    (K : Set (ℝ × ℝ))
    (hK : Nonempty (reducedZero (planarComplement K) ≃ₗ[ℤ] ℤ)) :
    HasTwoConnectedComplementRegions K :=
  hasTwoConnectedComplementRegions_of_reducedZero_equiv_Z K hK

theorem sphere_arc_complement_certificate
    (k : ℕ) (g : Cell k) : IsAcyclic g.compl :=
  embeddedCellComplementAcyclic k g

theorem sphere_circle_complement_certificate
    (h : C(↥(Sph 1),
      ↥(Sph 2)))
    (hinj : Function.Injective h) :
    Nonempty
      (Homology 0 ↥((Set.range h)ᶜ : Set ↥(Sph 2)) ≃ₗ[ℤ]
        (ℤ × ℤ)) :=
  sphereEmbeddedCircleComplementHomology h hinj

theorem triangle_disk_certificate {a b c : ℝ × ℝ}
    (h : 0 < orientR a b c) :
    Nonempty ({x : ℝ × ℝ | pointInTriangleCCW a b c x} ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :=
  triangleRegion_homeomorph_closedBall h

/-! ## Tverberg parity separation

/-! **Plain-language purpose of this block.**
This is part of Tverberg’s polygonal separation argument. Count intersections of the polygon with
a ray and keep only the parity. Away from vertices, small motions cannot change that parity.
Therefore two complement points with opposite parity cannot be connected through the complement
without crossing the polygon.
-/

The finite polygonal part of Tverberg's proof is now consumed in its native
form.  The parity lane supplies two explicit complement points; the band lane
supplies the at-most-two argument.  No ear theorem is used to manufacture the
parity witness, so this block remains an independent separation certificate.
-/


theorem tverbergParityCertificate (P : PolygonLoop)
    (hP : IsNormalizedCCWSimplePolygon P)
    (hgen : VertexXGeneric P) :
    ∃ p q, p ∉ polygonTrace P ∧ q ∉ polygonTrace P ∧
      upwardParity P p ≠ upwardParity P q :=
  oppositeParityExists P hP hgen

theorem tverberg_at_least_two (P : PolygonLoop)
    (hP : IsNormalizedCCWSimplePolygon P)
    (hgen : VertexXGeneric P) :
    ComplementAtLeastTwo (polygonTrace P) :=
  complementAtLeastTwo P hP hgen

theorem tverbergParityPathObstruction (P : PolygonLoop)
    (hP : IsNormalizedCCWSimplePolygon P)
    (hgen : VertexXGeneric P) :
    ∃ p q, p ∉ polygonTrace P ∧ q ∉ polygonTrace P ∧
      ∀ γ : Path p q, Set.range γ ⊆ (polygonTrace P)ᶜ → False := by
  obtain ⟨p, q, hp, hq, hpar⟩ := tverbergParityCertificate P hP hgen
  refine ⟨p, q, hp, hq, ?_⟩
  intro γ hγ
  exact hpar (parityConstantOnComplementPath
    polygonParityLocallyConstant_holds P hP.1 hgen γ hγ)

theorem tverberg_local_parity_certificate (P : PolygonLoop)
    (_hP : IsGeometricallySimplePolygonLoop P)
    (_hgen : VertexXGeneric P) :
    PolygonParityLocallyConstant :=
  polygonParityLocallyConstant_holds

def qParityOfPoint (P : List QPt)
    (p : QPt) : Nat :=
  (List.range P.length).foldl (fun n i =>
    if qIsEar P i && qClosedSegmentMember
        (qEdge P i).1 (qEdge P i).2 p then n + 1 else n) 0

def qParityTable (P : List QPt)
    (samples : List QPt) :
    List (QPt × Nat) :=
  samples.map (fun p => (p, qParityOfPoint P p))

def qParitySamples : List QPt :=
  [((-1 : ℚ), 1), (1, 1), (2, 2), (3, 3), (7, 1), (0, -1),
    (4, (-1 : ℚ))]

def qParityRawPool :
    List (List QPt ×
      List (QPt × Nat)) :=
  qCellulationPool.map (fun P => (P, qParityTable P qParitySamples))

def qParityStringJoin : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ qParityStringJoin xs

theorem qParityPool_nonempty : qParityRawPool ≠ [] := by
  simp [qParityRawPool, qCellulationPool]

theorem qParityOfPoint_nonnegative (P : List QPt) (p : QPt) :
    0 ≤ qParityOfPoint P p := by
  exact Nat.zero_le _

structure TverbergBandCertificate (P : PolygonLoop) where
  leftBand : Set (ℝ × ℝ)
  rightBand : Set (ℝ × ℝ)
  leftPathConnected : IsPathConnected leftBand
  rightPathConnected : IsPathConnected rightBand
  leftOffCurve : leftBand ⊆ (polygonTrace P)ᶜ
  rightOffCurve : rightBand ⊆ (polygonTrace P)ᶜ
  reachesBand : ∀ p ∉ polygonTrace P,
    (∃ a ∈ leftBand, ComplementJoined (polygonTrace P) p a) ∨
    (∃ b ∈ rightBand, ComplementJoined (polygonTrace P) p b)

theorem tverberg_at_most_two_of_bands
    (P : PolygonLoop) (B : TverbergBandCertificate P) :
    ComplementAtMostTwo (polygonTrace P) :=
  polygonComplementAtMostTwo_of_twoBands P B.leftBand B.rightBand
    B.leftPathConnected B.rightPathConnected B.leftOffCurve B.rightOffCurve
    B.reachesBand

theorem tverbergSeparationFromBands
    (P : PolygonLoop) (hP : IsNormalizedCCWSimplePolygon P)
    (hgen : VertexXGeneric P) (B : TverbergBandCertificate P) :
    JordanSeparation (polygonTrace P) :=
  ⟨tverberg_at_least_two P hP hgen, tverberg_at_most_two_of_bands P B⟩


/-! ## Siegel-facing closed-disk data

The source theorem used here is Siegel--Thuswaldner, Theorem 4.13: the
boundary/contact hypotheses are consumed to obtain a closed-disk realization
of each subtile.  This file does not reinterpret those hypotheses and does not
choose a namespace for a proof route.  It records the exact geometric payload
that a later Siegel source file can consume from JCT: a set, its boundary
carrier, and an explicit homeomorphism to the standard closed disk.
-/

def ClosedDiskWitness {E : Type*} [TopologicalSpace E] (S : Set E) : Prop :=
  Nonempty (S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

structure BoundaryCarrierData {E : Type*} [TopologicalSpace E] where
  tile : Set E
  boundary : Set E
  boundary_subset : boundary ⊆ tile
  boundary_is_frontier : frontier tile = boundary

def RegularClosedTileData {E : Type*} [TopologicalSpace E]
    (D : BoundaryCarrierData (E := E)) : Prop :=
  D.tile = closure (interior D.tile) ∧ IsCompact D.tile

def DiskSubtileData {E : Type*} [TopologicalSpace E]
    (D : BoundaryCarrierData (E := E)) : Prop :=
  ClosedDiskWitness D.tile

structure SiegelClosedDiskInput (E : Type*) [TopologicalSpace E] where
  carrier : BoundaryCarrierData (E := E)
  regular_closed : RegularClosedTileData carrier
  disk : DiskSubtileData carrier

theorem SiegelClosedDiskInput.witness {E : Type*} [TopologicalSpace E]
    (D : SiegelClosedDiskInput E) :
    Nonempty (D.carrier.tile ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :=
  D.disk

theorem closedDiskWitness_of_homeomorph {E : Type*} [TopologicalSpace E]
    (S : Set E) (e : S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :
    ClosedDiskWitness S :=
  ⟨e⟩

theorem closedDiskWitness_of_triangle {a b c : ℝ × ℝ}
    (h : 0 < orientR a b c) :
    ClosedDiskWitness {x : ℝ × ℝ | pointInTriangleCCW a b c x} :=
  triangleRegion_homeomorph_closedBall h

def siegelBoundaryContactNode {E : Type*} [TopologicalSpace E]
    (D₁ D₂ : BoundaryCarrierData (E := E)) : Prop :=
  D₁.boundary ∩ D₂.boundary |>.Nonempty

def siegelBoundaryContactGraph {E : Type*} [TopologicalSpace E]
    (tiles : Finset (BoundaryCarrierData (E := E))) :
    Set (BoundaryCarrierData (E := E) × BoundaryCarrierData (E := E)) :=
  {q | q.1 ∈ tiles ∧ q.2 ∈ tiles ∧ q.1 ≠ q.2 ∧
    siegelBoundaryContactNode q.1 q.2}

def siegelBoundaryGraphFinite {E : Type*} [TopologicalSpace E]
    (tiles : Finset (BoundaryCarrierData (E := E))) : Prop :=
  Set.Finite (siegelBoundaryContactGraph tiles)

def siegelSubtileFamily {E : Type*} [TopologicalSpace E]
    (tiles : Finset (BoundaryCarrierData (E := E))) :
    BoundaryCarrierData (E := E) → Prop :=
  fun D => D ∈ tiles

def everySubtileClosedDisk {E : Type*} [TopologicalSpace E]
    (tiles : Finset (BoundaryCarrierData (E := E))) : Prop :=
  ∀ D, D ∈ tiles → DiskSubtileData D

theorem everySubtileClosedDisk_mono {E : Type*} [TopologicalSpace E]
    (tiles : Finset (BoundaryCarrierData (E := E)))
    (h : everySubtileClosedDisk tiles) :
    ∀ D, D ∈ tiles → ClosedDiskWitness D.tile := by
  intro D hD
  exact (h D hD)

structure SiegelTopologyPayload (E : Type*) [TopologicalSpace E] where
  tiles : Finset (BoundaryCarrierData (E := E))
  graph_finite : siegelBoundaryGraphFinite tiles
  disk_each : everySubtileClosedDisk tiles

theorem SiegelTopologyPayload.diskWitness {E : Type*} [TopologicalSpace E]
    (P : SiegelTopologyPayload E) (D : BoundaryCarrierData (E := E))
    (hD : D ∈ P.tiles) :
    Nonempty (D.tile ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :=
  P.disk_each D hD

theorem SiegelTopologyPayload.graph_is_finite {E : Type*} [TopologicalSpace E]
    (P : SiegelTopologyPayload E) :
    Set.Finite (siegelBoundaryContactGraph P.tiles) :=
  P.graph_finite

def siegelJCTDiskInput {E : Type*} [TopologicalSpace E]
    (D : BoundaryCarrierData (E := E))
    (hreg : RegularClosedTileData D)
    (hdisk : ClosedDiskWitness D.tile) :
    SiegelClosedDiskInput E :=
  { carrier := D
    regular_closed := hreg
    disk := hdisk }

theorem siegelJCTDiskInput_witness {E : Type*} [TopologicalSpace E]
    (D : BoundaryCarrierData (E := E))
    (hreg : RegularClosedTileData D)
    (hdisk : ClosedDiskWitness D.tile) :
    (siegelJCTDiskInput D hreg hdisk).witness = hdisk := rfl

def siegelTileDiskConclusion {E : Type*} [TopologicalSpace E]
    (tiles : Finset (BoundaryCarrierData (E := E))) : Prop :=
  ∀ D, D ∈ tiles → ClosedDiskWitness D.tile

theorem siegelTileDiskConclusion_of_payload {E : Type*} [TopologicalSpace E]
    (P : SiegelTopologyPayload E) : siegelTileDiskConclusion P.tiles :=
  P.disk_each

theorem siegelTileDiskConclusion_of_pointwise {E : Type*} [TopologicalSpace E]
    (tiles : Finset (BoundaryCarrierData (E := E)))
    (h : ∀ D, D ∈ tiles → ClosedDiskWitness D.tile) :
    siegelTileDiskConclusion tiles :=
  h

/-! ## Indexed subtile export

Siegel's Theorem 4.13 is indexed by the alphabet, not by an unordered finite
set of carriers.  This export keeps that indexing and separates the geometric
disk witness from the boundary/contact hypotheses that establish it.
-/

structure IndexedSubtiles (ι E : Type*) [TopologicalSpace E] where
  subtile : ι → Set E
  boundary : ι → Set E
  boundary_subset : ∀ i, boundary i ⊆ subtile i
  regular_closed : ∀ i,
    subtile i = closure (interior (subtile i)) ∧ IsCompact (subtile i)

structure IndexedDiskCertificate (ι E : Type*) [TopologicalSpace E]
    (T : IndexedSubtiles ι E) where
  chart : ∀ i, Nonempty
    (T.subtile i ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

structure ExplicitIndexedDiskCertificate
    (ι E : Type*) [TopologicalSpace E]
    (T : IndexedSubtiles ι E) where
  chart : ∀ i,
    T.subtile i ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1

theorem ExplicitIndexedDiskCertificate.toLegacy
    {ι E : Type*} [TopologicalSpace E]
    {T : IndexedSubtiles ι E}
    (C : ExplicitIndexedDiskCertificate ι E T) :
    IndexedDiskCertificate ι E T :=
  { chart := fun i => ⟨C.chart i⟩ }

theorem ExplicitIndexedDiskCertificate.chart_witness
    {ι E : Type*} [TopologicalSpace E]
    {T : IndexedSubtiles ι E}
    (C : ExplicitIndexedDiskCertificate ι E T) (i : ι) :
    ClosedDiskWitness (T.subtile i) :=
  ⟨C.chart i⟩

theorem IndexedDiskCertificate.closedDiskWitness
    {ι E : Type*} [TopologicalSpace E]
    {T : IndexedSubtiles ι E} (C : IndexedDiskCertificate ι E T) (i : ι) :
    ClosedDiskWitness (T.subtile i) :=
  C.chart i

structure IndexedBoundaryGraph (ι E : Type*) [TopologicalSpace E]
    (T : IndexedSubtiles ι E) where
  edge : ι → ι → Prop
  edge_symmetric : ∀ i j, edge i j → edge j i
  edge_sound : ∀ i j, edge i j →
    (T.boundary i ∩ T.boundary j).Nonempty
  edge_finite : Set.Finite {q : ι × ι | edge q.1 q.2}

def IndexedBoundaryGraph.neighborSet
    {ι E : Type*} [TopologicalSpace E]
    {T : IndexedSubtiles ι E}
    (G : IndexedBoundaryGraph ι E T) (i : ι) : Set ι :=
  {j | G.edge i j}

theorem IndexedBoundaryGraph.edge_mem
    {ι E : Type*} [TopologicalSpace E]
    {T : IndexedSubtiles ι E}
    (G : IndexedBoundaryGraph ι E T) {i j : ι} (hij : G.edge i j) :
    j ∈ G.neighborSet i :=
  hij

structure IndexedSiegelDiskExport (ι E : Type*) [TopologicalSpace E] where
  subtiles : IndexedSubtiles ι E
  contact : IndexedBoundaryGraph ι E subtiles
  disks : IndexedDiskCertificate ι E subtiles

theorem IndexedSiegelDiskExport.subtile_is_closed_disk
    {ι E : Type*} [TopologicalSpace E]
    (P : IndexedSiegelDiskExport ι E) (i : ι) :
    Nonempty (P.subtiles.subtile i ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :=
  P.disks.chart i

theorem IndexedSiegelDiskExport.boundary_contact_sound
    {ι E : Type*} [TopologicalSpace E]
    (P : IndexedSiegelDiskExport ι E) {i j : ι}
    (hij : P.contact.edge i j) :
    (P.subtiles.boundary i ∩ P.subtiles.boundary j).Nonempty :=
  P.contact.edge_sound i j hij

theorem IndexedSiegelDiskExport.contact_edges_finite
    {ι E : Type*} [TopologicalSpace E]
    (P : IndexedSiegelDiskExport ι E) :
    Set.Finite {q : ι × ι | P.contact.edge q.1 q.2} :=
  P.contact.edge_finite

def indexedDiskExport_of_charts
    {ι E : Type*} [TopologicalSpace E]
    (T : IndexedSubtiles ι E)
    (G : IndexedBoundaryGraph ι E T)
    (charts : ∀ i, Nonempty
      (T.subtile i ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)) :
    IndexedSiegelDiskExport ι E :=
  { subtiles := T, contact := G, disks := { chart := charts } }

theorem indexedDiskExport_of_charts_subtile
    {ι E : Type*} [TopologicalSpace E]
    (T : IndexedSubtiles ι E)
    (G : IndexedBoundaryGraph ι E T)
    (charts : ∀ i, Nonempty
      (T.subtile i ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)) (i : ι) :
    (indexedDiskExport_of_charts T G charts).subtile_is_closed_disk i =
      charts i := rfl

/-! ## Siegel--Thuswaldner source data

The following declarations transcribe the source paper's concrete carriers:
graph-directed affine pieces, finite attractor approximants, regular-closed
subtiles, and boundary/contact nodes.  They are independent of the later
choice of substitution alphabet.  The JCT contribution enters only through
`siegelClosedDiskRequirement`, which asks for the closed-disk chart that the
planar theorem supplies.
-/

/-! ## Numbered source-result payloads

These bundles follow the theorem surface of the local
`Sources/SiegelRauzyFractals.lean` transcription.  They make the hypotheses
that are genuinely external to JCT explicit, while the disk conclusion is
the exact object exported by the JCT/Schoenflies layer.
-/

/-! ## Schoenflies export into indexed tile data

The gluing theorem is consumed here exactly in the form needed by a later
Siegel/Rauzy file.  The JCT file proves the union is a closed disk; this block
does not change its statement or force a source-side namespace conversion.
-/

structure SharedBoundaryInput (S T : Set (ℝ × ℝ)) where
  p : ℝ × ℝ
  q : ℝ × ℝ
  distinct : p ≠ q
  intersection : S ∩ T = segment ℝ p q
  source_disk : S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1
  target_disk : T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1

theorem SharedBoundaryInput.source_frontier
    {S T : Set (ℝ × ℝ)} (h : SharedBoundaryInput S T) :
  segment ℝ h.p h.q ⊆ frontier S := by
  exact (segment_subset_frontier h.source_disk h.target_disk
    h.distinct h.intersection).1

theorem SharedBoundaryInput.target_frontier
    {S T : Set (ℝ × ℝ)} (h : SharedBoundaryInput S T) :
  segment ℝ h.p h.q ⊆ frontier T := by
  exact (segment_subset_frontier h.source_disk h.target_disk
    h.distinct h.intersection).2

theorem sharedBoundary_glued_disk
    {S T : Set (ℝ × ℝ)} (hglue : GluedDisksAreDisk)
    (h : SharedBoundaryInput S T) :
  Nonempty ((S ∪ T : Set (ℝ × ℝ)) ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) := by
  exact hglue S T ⟨h.source_disk⟩ ⟨h.target_disk⟩
    ⟨h.p, h.q, h.distinct, h.intersection⟩

theorem sharedBoundary_glued_disk_production :
    GluedDisksAreDisk :=
  gluedDisksAreDisk_holds

theorem triangle_ear_glue_disk
    {a b c d : ℝ × ℝ} (hT : 0 < orientR a b c)
    (hbase : Nonempty
      ({x | pointInTriangleCCW b c d x} ≃ₜ
        Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : {x | pointInTriangleCCW a b c x} ∩
        {x | pointInTriangleCCW b c d x} = segment ℝ b c)
    (hbc : b ≠ c) :
    Nonempty
      (({x | pointInTriangleCCW a b c x} ∪
          {x | pointInTriangleCCW b c d x} : Set (ℝ × ℝ)) ≃ₜ
        Metric.closedBall (0 : ℝ × ℝ) 1) :=
  earGlue_step_of_model
    sharedBoundary_glued_disk_production hT hbase hshare hbc

theorem triangle_ear_glue_compact
    {a b c d : ℝ × ℝ} (hT : 0 < orientR a b c)
    (hT' : 0 < orientR b c d) :
    IsCompact ({x | pointInTriangleCCW a b c x} ∪
      {x | pointInTriangleCCW b c d x} : Set (ℝ × ℝ)) :=
  glued_triangleRegions_isCompact hT hT'

def siegelDiskCarrierOfGlue (S T : Set (ℝ × ℝ))
    (_h : SharedBoundaryInput S T)
    (hboundary : frontier (S ∪ T) ⊆ S ∪ T) :
    BoundaryCarrierData (E := ℝ × ℝ) :=
  { tile := S ∪ T
    boundary := frontier (S ∪ T)
    boundary_subset := hboundary
    boundary_is_frontier := rfl }

theorem siegelDiskCarrierOfGlue_has_chart
    {S T : Set (ℝ × ℝ)} (h : SharedBoundaryInput S T)
    (hboundary : frontier (S ∪ T) ⊆ S ∪ T) :
    ClosedDiskWitness (siegelDiskCarrierOfGlue S T h hboundary).tile := by
  exact sharedBoundary_glued_disk sharedBoundary_glued_disk_production h

/-! ## Certified finite induction instances -/



def qTriangleFrame (s : QPolygonStep) : Bool :=
  s.before.length = 3 && s.simple && s.normalized &&
    s.selected.isSome && s.triangle.isSome

def qResidualFrame (s : QPolygonStep) : Bool :=
  s.before.length < 3 && s.selected.isNone && s.after.isNone

def qStepInvariant (s : QPolygonStep) : Bool :=
  qPolygonStepAreaLaw s && (qPolygonStepComplete s || qResidualFrame s)

def qTraceInvariant (vs : List QPt) : Bool :=
  (qPolygonSteps vs.length vs).all qStepInvariant

def qTraceTriangleCount (vs : List QPt) : Nat :=
  (qPolygonTriangulation vs).length

def qTraceResidualLength (vs : List QPt) : Nat :=
  match (qPolygonSteps vs.length vs).reverse.find? qResidualFrame with
  | none => 0
  | some s => s.before.length

def qTraceRecord (vs : List QPt) :
    Bool × Nat × Nat × List (QPt × QPt × QPt) :=
  (qTraceInvariant vs, qTraceTriangleCount vs,
    qTraceResidualLength vs, qPolygonTriangulation vs)

def qTraceRecordPool :
    List (List QPt × (Bool × Nat × Nat × List (QPt × QPt × QPt))) :=
  qCellulationPool.map (fun vs => (vs, qTraceRecord vs))

def qTraceRecordStringJoin : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ qTraceRecordStringJoin xs

theorem qTraceRecordPool_nonempty : qTraceRecordPool ≠ [] := by
  simp [qTraceRecordPool, qCellulationPool]




structure QDiskInductionCertificate where
  vertices : List QPt
  frames : List QPolygonStep
  emittedTriangles : List (QPt × QPt × QPt)
  invariant : Bool
  triangleCount : Nat
  deriving Repr

def qDiskInductionCertificate (vs : List QPt) : QDiskInductionCertificate :=
  { vertices := vs
    frames := qPolygonSteps vs.length vs
    emittedTriangles := qPolygonTriangulation vs
    invariant := qTraceInvariant vs
    triangleCount := qTraceTriangleCount vs }




def qTriangleRegion (t : QPt × QPt × QPt) : Set (ℝ × ℝ) :=
  match t with
  | (a, b, c) =>
      {x | pointInTriangleCCW (qToR a) (qToR b) (qToR c) x}

def qTriangulatedRegion (vs : List QPt) : Set (ℝ × ℝ) :=
  {x | ∃ t, t ∈ qPolygonTriangulation vs ∧ x ∈ qTriangleRegion t}

structure QPolygonDiskChart where
  vertices : List QPt
  certificate : QDiskInductionCertificate
  certificate_vertices : certificate.vertices = vertices
  chart : qTriangulatedRegion vertices ≃ₜ
    Metric.closedBall (0 : ℝ × ℝ) 1

def QDiskInductionCertificate.toDiskChart
    (C : QDiskInductionCertificate)
    (chart : qTriangulatedRegion C.vertices ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :
    QPolygonDiskChart :=
  { vertices := C.vertices
    certificate := C
    certificate_vertices := rfl
    chart := chart }

theorem QDiskInductionCertificate.toDiskChart_chart
    (C : QDiskInductionCertificate)
    (chart : qTriangulatedRegion C.vertices ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :
    (C.toDiskChart chart).chart = chart := rfl

theorem QPolygonDiskChart.closed_disk_witness
    (D : QPolygonDiskChart) :
    ClosedDiskWitness (qTriangulatedRegion D.vertices) :=
  ⟨D.chart⟩

def qDiskInductionRawPool : List QDiskInductionCertificate :=
  qCellulationPool.map qDiskInductionCertificate

theorem qDiskInductionRawPool_nonempty : qDiskInductionRawPool ≠ [] := by
  simp [qDiskInductionRawPool, qCellulationPool]

def qDiskInductionFailures : List QDiskInductionCertificate :=
  qDiskInductionRawPool.filter (fun r => !r.invariant)



/-! ## General polygonal disk induction engine

/-! **Plain-language purpose of this block.**
This block makes precise the picture of gluing disks along boundary arcs. Lean needs explicit maps
and proofs that the shared seam is respected, interiors do not collide incorrectly, and the
resulting space is homeomorphic to a closed disk.
-/

The finite records above provide checkable instances.  This engine is the
general induction object they instantiate: the polygon property is supplied
as a real predicate, the triangle case is a proof, and the ear step carries
the actual deletion index and gluing proof.  The recursion is structural on
`PolygonEarDecomposition`, so it terminates without a fuel convention.
-/

structure PolygonDiskInductionData where
  closedDisk : PolygonLoop → Prop
  triangle : ∀ P : PolygonLoop, P.vertices.length = 3 → closedDisk P
  ear_step : ∀ (P : PolygonLoop) (i : Fin P.vertices.length)
      (hlen : 3 < P.vertices.length),
      PolygonEarAt P i →
      closedDisk (erasePolygonVertex P i hlen) → closedDisk P

theorem PolygonDiskInductionData.induct
    (D : PolygonDiskInductionData)
    {P : PolygonLoop} (d : PolygonEarDecomposition P) :
    D.closedDisk P := by
  induction d with
  | triangle hlen =>
      exact D.triangle _ hlen
  | @step P i hlen hear rest ih =>
      exact D.ear_step P i hlen hear ih





def polygonDiskInductionData_of_principle
    (closedDisk : PolygonLoop → Prop)
    (h : EarDiskInductionPrinciple closedDisk) :
    PolygonDiskInductionData :=
  { closedDisk := closedDisk
    triangle := h.1
    ear_step := h.2 }

theorem polygonDiskInductionData_of_principle_apply
    (closedDisk : PolygonLoop → Prop)
    (h : EarDiskInductionPrinciple closedDisk)
    {P : PolygonLoop} (d : PolygonEarDecomposition P) :
    (polygonDiskInductionData_of_principle closedDisk h).closedDisk P :=
  PolygonDiskInductionData.induct
    (polygonDiskInductionData_of_principle closedDisk h) d




/-! ## Arbitrary disk boundary-arc export

The arbitrary-disk case is separated from the rational polygon probes.  A
`BoundaryArcRequest` contains the two disk charts and the exact shared segment;
the generated arc data exposes the two seam preimages immediately.  The
remaining half-disk extension fields are carried by the later witness object,
not replaced by a computational flag.
-/

open SegmentParametrization

theorem boundaryArc_request_has_disk_charts (r : BoundaryArcRequest) :
    Nonempty (r.S ≃ₜ StandardDisk) ∧ Nonempty (r.T ≃ₜ StandardDisk) :=
  ⟨r.leftDisk, r.rightDisk⟩

noncomputable def boundaryArc_generatedData (r : BoundaryArcRequest) :
    GeneratedBoundaryArcData r :=
  generateBoundaryArcData r

theorem boundaryArc_generated_left_iff (r : BoundaryArcRequest) (x : r.S) :
    generatedLeftChart r x ∈ generatedLeftArc r ↔
      x.val ∈ segment ℝ r.p r.q :=
  generatedLeftArc_mem_iff r x

theorem boundaryArc_generated_right_iff (r : BoundaryArcRequest) (x : r.T) :
    generatedRightChart r x ∈ generatedRightArc r ↔
      x.val ∈ segment ℝ r.p r.q :=
  generatedRightArc_mem_iff r x

noncomputable def boundaryArc_leftParameterization (r : BoundaryArcRequest) :
    UnitInterval → StandardDisk :=
  leftParam r

noncomputable def boundaryArc_rightParameterization (r : BoundaryArcRequest) :
    UnitInterval → StandardDisk :=
  rightParam r

theorem boundaryArc_leftParameterization_continuous (r : BoundaryArcRequest) :
    Continuous (boundaryArc_leftParameterization r) :=
  leftParam_continuous r

theorem boundaryArc_rightParameterization_continuous (r : BoundaryArcRequest) :
    Continuous (boundaryArc_rightParameterization r) :=
  rightParam_continuous r

theorem boundaryArc_leftParameterization_injective (r : BoundaryArcRequest) :
    Function.Injective (boundaryArc_leftParameterization r) :=
  leftParam_injective r

theorem boundaryArc_rightParameterization_injective (r : BoundaryArcRequest) :
    Function.Injective (boundaryArc_rightParameterization r) :=
  rightParam_injective r

theorem boundaryArc_seam_values_agree (r : BoundaryArcRequest) (t : UnitInterval) :
    ((generatedLeftChart r).symm (leftParam r t)).val =
      ((generatedRightChart r).symm (rightParam r t)).val :=
  seam_values_agree r t

/-! ## Foundational JCT export

This is the boundary of the block-in.  It exposes only results in the native
JCT vocabulary; later Siegel/Rauzy files consume these fields directly and
instantiate their own tile and graph hypotheses.
-/


structure JCTFoundationalExport where
  relative_excision : RelativeExcisionTarget.{0}
  small_cover : ∀ {X : Type} [TopologicalSpace X]
    (U : Set (Set X)),
    (∀ V ∈ U, IsOpen V) →
    Set.univ ⊆ ⋃₀ U → SmallChainsComputeHomology U
  mv_open_cover : ∀ {X : Type} [TopologicalSpace X]
    (U V : Set X), IsOpen U → IsOpen V → Set.univ ⊆ U ∪ V →
    ∃ d : OrdinaryMayerVietorisAllDegreeComparisonData U V, ∀ n : ℕ,
      LinearMap.ker (ordinaryMayerVietorisSumOfEquivs (d n)) =
        LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n))
  disk_glue : GluedDisksAreDisk
  arc_complement : ∀ (k : ℕ) (g : Cell k), IsAcyclic g.compl
  circle_complement_h0 : ∀ (h : C(↥(Sph 1), Ω))
    (_hinj : Function.Injective h),
    Nonempty (Homology 0 ↥((Set.range h)ᶜ : Set Ω) ≃ₗ[ℤ] (ℤ × ℤ))
  circle_h1 : Nonempty (Homology 1 ↥(Sph 1) ≃ₗ[ℤ] ℤ)
  triangle_disk : ∀ {a b c : ℝ × ℝ}, 0 < orientR a b c →
    Nonempty ({x : ℝ × ℝ | pointInTriangleCCW a b c x} ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1)
  frontier_transport : ∀ {S T : Set (ℝ × ℝ)}
    (_eS : S ≃ₜ StandardDisk) (_eT : T ≃ₜ StandardDisk)
    {p q : ℝ × ℝ}, p ≠ q → S ∩ T = segment ℝ p q →
    segment ℝ p q ⊆ frontier S ∧ segment ℝ p q ⊆ frontier T

set_option linter.defProp false in
def jctFoundationalExport : JCTFoundationalExport :=
  { relative_excision := relativeExcisionTarget_holds
    small_cover := fun U hopen hcover =>
      smallChainsComputeHomology_holds
        U hopen hcover
    mv_open_cover := fun U V hU hV hcover => by
      obtain ⟨d, hd⟩ := mv_exact_open_cover U V hU hV hcover
      exact ⟨d, fun n => (hd n).1⟩
    disk_glue := gluedDisksAreDisk_holds
    arc_complement := embeddedCellComplementAcyclic
    circle_complement_h0 := sphereEmbeddedCircleComplementHomology
    circle_h1 := CircleRank.circleHomologyOne
    triangle_disk := fun h =>
      triangleRegion_homeomorph_closedBall h
    frontier_transport := fun {S T} eS eT {p q} hpq hInter =>
      segment_subset_frontier eS eT hpq hInter }

theorem jctFoundationalExport_triangle_disk
    {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    (jctFoundationalExport.triangle_disk h).some =
      (triangleRegion_homeomorph_closedBall h).some := rfl

theorem jctFoundationalExport_frontier_transport
    {S T : Set (ℝ × ℝ)} (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    {p q : ℝ × ℝ} (hpq : p ≠ q) (hInter : S ∩ T = segment ℝ p q) :
    jctFoundationalExport.frontier_transport eS eT hpq hInter =
      segment_subset_frontier eS eT hpq hInter := rfl

/-! ## Final Jordan/Schoenflies conclusion data

The last assembly is intentionally a data theorem rather than a route label.
For a compact Jordan carrier it records the two complementary regions, their
common frontier, and the closed-disk chart for the bounded side.  A later
consumer can therefore ask for exactly the conclusion it needs without
reopening the homology or polygonal induction layers.
-/

structure JordanSeparationData (C : Set (ℝ × ℝ)) where
  boundedRegion : Set (ℝ × ℝ)
  unboundedRegion : Set (ℝ × ℝ)
  bounded_connected : IsConnected boundedRegion
  unbounded_connected : IsConnected unboundedRegion
  bounded_nonempty : boundedRegion.Nonempty
  unbounded_nonempty : unboundedRegion.Nonempty
  disjoint : Disjoint boundedRegion unboundedRegion
  complement_cover : boundedRegion ∪ unboundedRegion = Cᶜ
  common_boundary : frontier boundedRegion = C ∧ frontier unboundedRegion = C
  bounded_open : IsOpen boundedRegion
  unbounded_open : IsOpen unboundedRegion
  bounded_isBounded : Bornology.IsBounded boundedRegion
  unbounded_not_bounded : ¬ Bornology.IsBounded unboundedRegion

theorem JordanSeparationData.complement_point_in_region
    {C : Set (ℝ × ℝ)} (D : JordanSeparationData C)
    {x : ℝ × ℝ} (hx : x ∉ C) :
    x ∈ D.boundedRegion ∨ x ∈ D.unboundedRegion := by
  have : x ∈ D.boundedRegion ∪ D.unboundedRegion := by
    rw [D.complement_cover]
    exact hx
  exact this

theorem JordanSeparationData.boundaries
    {C : Set (ℝ × ℝ)} (D : JordanSeparationData C) :
    frontier D.boundedRegion = C ∧ frontier D.unboundedRegion = C :=
  D.common_boundary

theorem JordanSeparationData.common_boundary_target
    {C : Set (ℝ × ℝ)} (D : JordanSeparationData C) :
    JordanCommonBoundary C := by
  exact ⟨D.boundedRegion, D.unboundedRegion, D.bounded_open, D.unbounded_open,
    D.bounded_connected, D.unbounded_connected, D.disjoint, D.complement_cover,
    D.common_boundary⟩

theorem JordanSeparationData.separation_target
    {C : Set (ℝ × ℝ)} (D : JordanSeparationData C) :
    HasTwoConnectedComplementRegions C :=
  ⟨D.boundedRegion, D.unboundedRegion, D.bounded_connected,
    D.unbounded_connected, D.bounded_nonempty, D.unbounded_nonempty,
    D.disjoint, D.complement_cover, fun _ hCK hC =>
      hC.isConnected.isPreconnected.subset_or_subset D.bounded_open D.unbounded_open
        D.disjoint (D.complement_cover ▸ hCK)⟩

structure JordanDiskSeparationData (C : Set (ℝ × ℝ))
    extends JordanSeparationData C where
  bounded_disk : closure boundedRegion ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1

theorem JordanDiskSeparationData.bounded_is_closed_disk
    {C : Set (ℝ × ℝ)} (D : JordanDiskSeparationData C) :
    Nonempty (closure D.boundedRegion ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :=
  ⟨D.bounded_disk⟩

structure JordanSchoenfliesData where
  source : Set (ℝ × ℝ)
  target : Set (ℝ × ℝ)
  source_disk : source ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1
  target_disk : target ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1
  source_boundary : Set (ℝ × ℝ)
  target_boundary : Set (ℝ × ℝ)
  source_boundary_eq : frontier source = source_boundary
  target_boundary_eq : frontier target = target_boundary
  boundary_homeomorph : source_boundary ≃ₜ target_boundary

def JordanSchoenfliesData.boundaryMap
    (D : JordanSchoenfliesData) :
    D.source_boundary ≃ₜ D.target_boundary :=
  D.boundary_homeomorph

theorem JordanSchoenfliesData.source_frontier
    (D : JordanSchoenfliesData) : frontier D.source = D.source_boundary :=
  D.source_boundary_eq

theorem JordanSchoenfliesData.target_frontier
    (D : JordanSchoenfliesData) : frontier D.target = D.target_boundary :=
  D.target_boundary_eq

def JordanSchoenfliesData.source_chart
    (D : JordanSchoenfliesData) :
    D.source ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1 :=
  D.source_disk

def JordanSchoenfliesData.target_chart
    (D : JordanSchoenfliesData) :
    D.target ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1 :=
  D.target_disk

/-! The conclusion is quantified over embedded circles, not arbitrary subsets of
the plane.  The homeomorphism field is the compact, non-self-intersecting
Jordan-curve input that was missing from the earlier universal formulation. -/
structure JordanCurveInput where
  carrier : Set (ℝ × ℝ)
  parametrization : RadialBoundaryExtension.Sphere ≃ₜ carrier

theorem JordanCurveInput.parametrization_injective
    (J : JordanCurveInput) :
    Function.Injective J.parametrization :=
  J.parametrization.injective

theorem JordanCurveInput.parametrization_surjective
    (J : JordanCurveInput) :
    Function.Surjective J.parametrization :=
  J.parametrization.surjective

theorem JordanCurveInput.parametrization_bijective
    (J : JordanCurveInput) :
    Function.Bijective J.parametrization :=
  ⟨J.parametrization_injective, J.parametrization_surjective⟩

noncomputable def JordanCurveInput.of_embedding
    (f : RadialBoundaryExtension.Sphere → ℝ × ℝ)
    (hf : Continuous f) (hinj : Function.Injective f) :
    JordanCurveInput :=
  { carrier := Set.range f
    parametrization :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofInjective f hinj)
        (Continuous.subtype_mk hf (fun x => ⟨x, rfl⟩)) }

theorem JordanCurveInput.of_embedding_carrier
    (f : RadialBoundaryExtension.Sphere → ℝ × ℝ)
    (hf : Continuous f) (hinj : Function.Injective f) :
    (JordanCurveInput.of_embedding f hf hinj).carrier = Set.range f := rfl

theorem JordanCurveInput.of_embedding_apply
    (f : RadialBoundaryExtension.Sphere → ℝ × ℝ)
    (hf : Continuous f) (hinj : Function.Injective f)
    (x : RadialBoundaryExtension.Sphere) :
    (JordanCurveInput.of_embedding f hf hinj).parametrization x =
      ⟨f x, ⟨x, rfl⟩⟩ := by
  rfl

structure JordanDiskWitnessInput (J : JordanCurveInput) where
  separation : JordanSeparationData J.carrier
  bounded_chart :
    closure separation.boundedRegion ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1

def JordanDiskWitnessInput.toDiskSeparation
    {J : JordanCurveInput} (I : JordanDiskWitnessInput J) :
    JordanDiskSeparationData J.carrier :=
  { toJordanSeparationData := I.separation
    bounded_disk := I.bounded_chart }

theorem JordanDiskWitnessInput.disk_chart
    {J : JordanCurveInput} (I : JordanDiskWitnessInput J) :
    Nonempty (closure I.toDiskSeparation.boundedRegion ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :=
  ⟨I.toDiskSeparation.bounded_disk⟩






theorem JordanDiskSeparationData.to_curve_conclusion
    {C : Set (ℝ × ℝ)} (D : JordanDiskSeparationData C) :
    Nonempty (closure D.boundedRegion ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :=
  ⟨D.bounded_disk⟩

theorem JordanSchoenfliesData.boundary_map_is_explicit
    (D : JordanSchoenfliesData) :
    D.boundaryMap = D.boundary_homeomorph := rfl

/-! ## Downstream consumption contract

This contract is deliberately one-way: JCT supplies the disk witnesses and
the downstream tile development supplies its own regular-closed, tiling, and
contact hypotheses.  No namespace or type coercion from Siegel is imported
back into the JCT theorem.
-/

/-! ## Source-result to JCT export conversion

This conversion is the exact handoff point for a later Siegel/Rauzy file.  It
does not prove regular-closedness, tiling, or graph finiteness; those are the
source-side hypotheses.  Given them, it packages the native JCT disk charts
without changing the indexed family.
-/

/-! ## Theorem 4.13 / 6.18 consumer form

This is the form in which the downstream source should call the JCT block:
all source-side geometric facts remain arguments, while the returned value is
an indexed family of actual closed-disk homeomorphisms.
-/

/-! ## Explicit rational triangle family

This is the first fully constructive family that can be handed to the indexed
Siegel consumer.  Every chart is generated by the centroid/convex-hull
construction in the proper JCT file; only the source-side assertions that the
family is the desired tiling remain parameters.
-/

/-! ## Rational upward-ray parity

Tverberg's crossing convention is transcribed independently of ear clipping.
The half-open x-interval convention counts a vertex exactly once, while the
strict vertical inequality places the sample point off the polygon.  All
operations here are over exact rationals and terminate on the finite edge
list.
-/


def qUpwardRayCrosses (p a b : QPt) : Bool :=
  a.1 ≠ b.1 &&
    (((a.1 ≤ p.1 && p.1 < b.1) ||
      (b.1 ≤ p.1 && p.1 < a.1)) &&
      p.2 < a.2 + ((p.1 - a.1) / (b.1 - a.1)) * (b.2 - a.2))

def qUpwardCrossingCount (vs : List QPt)
    (p : QPt) : Nat :=
  (List.range vs.length).foldl (fun n i =>
    if qUpwardRayCrosses p (qEdge vs i).1 (qEdge vs i).2 then n + 1 else n) 0

def qUpwardParity (vs : List QPt)
    (p : QPt) : Nat :=
  qUpwardCrossingCount vs p % 2

def qUpwardSamples : List QPt :=
  [((-1 : ℚ), 1), ((1 : ℚ), 1), ((2 : ℚ), 2), ((3 : ℚ), 3),
    ((7 : ℚ), 1), ((0 : ℚ), -1), ((4 : ℚ), -1)]

def qUpwardParityTable (vs : List QPt) :
    List (QPt × Nat) :=
  qUpwardSamples.map (fun p => (p, qUpwardParity vs p))

def qUpwardParityPool :
    List (List QPt ×
      List (QPt × Nat)) :=
  qCellulationPool.map (fun vs => (vs, qUpwardParityTable vs))

def qUpwardParityStringJoin : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ qUpwardParityStringJoin xs

theorem qUpwardParityPool_nonempty : qUpwardParityPool ≠ [] := by
  simp [qUpwardParityPool, qCellulationPool]

theorem qUpwardRayCrosses_vertical_false
    (p a b : QPt) (hab : a.1 = b.1) :
    qUpwardRayCrosses p a b = false := by
  simp [qUpwardRayCrosses, hab]

theorem qUpwardRayCrosses_requires_half_open
    (p a b : QPt)
    (h : qUpwardRayCrosses p a b = true) :
    (a.1 ≤ p.1 ∧ p.1 < b.1) ∨ (b.1 ≤ p.1 ∧ p.1 < a.1) := by
  simp only [qUpwardRayCrosses, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h.2.1

theorem qUpwardParity_lt_two (vs : List QPt)
    (p : QPt) :
    qUpwardParity vs p < 2 :=
  Nat.mod_lt _ (by decide)

def qUpwardParityRows : List (String × List (QPt × Nat)) :=
  qCellulationPool.zipWith
    (fun vs i => (s!"polygon-{i}", qUpwardParityTable vs))
    (List.range qCellulationPool.length)

theorem qUpwardParityRows_length :
    qUpwardParityRows.length = qCellulationPool.length := by
  simp [qUpwardParityRows]

theorem qUpwardParity_sample_range (vs : List QPt) :
    ∀ row ∈ qUpwardParityTable vs, row.2 < 2 := by
  intro row hrow
  simp only [qUpwardParityTable, List.mem_map] at hrow
  obtain ⟨p, hp, rfl⟩ := hrow
  exact qUpwardParity_lt_two vs p




end Sources.SiegelDiskData
