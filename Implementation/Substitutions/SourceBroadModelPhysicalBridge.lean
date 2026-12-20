import Foundations.Substitutions.Geometry.IntervalTilingEnumeration
import Implementation.Substitutions.SourceBroadCompactModel
import Implementation.Substitutions.SourceTilingConfigurations
import Implementation.Substitutions.SourceModelTiling
import Implementation.Substitutions.SourceNeighborStored

/-!
# Broad compact model and physical tile geometry

The general Parry compact model uses the adelic-times-real quotient supplied by the actual
self-replicating tiling.  Its real coordinate is naturally measured in Perron units, while the
physical tiling layer normalizes the distinguished tile to length one.  The conversion factor is
`sourcePhysicalScale p`.

A representative `(z,s)` therefore determines the labelled physical endpoint set

`{((-pv p q + s) / sourcePhysicalScale p, b) | z - pγ p q ∈ ptile p b}`.

Adding a diagonal return vector only reindexes `q`, so this set descends to the quotient.  The
physical-time action advances the ambient Perron coordinate by `sourcePhysicalScale p * t`, and
hence becomes ordinary translation by `t` after conversion.

The bridge distinguishes two logically independent questions.  A supplied law is adequate for the
method when every row it admits is guaranteed to produce the checked source artifacts.  A concrete compact-model input is sufficient for
geometric realization when its row has multiplicity one and it has a regular representative.  An
accepted stored-or-searched neighbor certificate supplies the multiplicity statement without
forcing evaluation in this module.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations Foundations.Substitutions
open Implementation.Substitutions
open Implementation.Substitutions.SourceCoordinates
open Foundations.FiniteAdelicCarrier.Executable

/-- The Perron window width is the physical tile length times the one explicit conversion scale. -/
theorem omega_dual_eq_physicalScale_mul_tileLength (p : ParrySourceParam)
    (b : Fin p.scan.N) :
    (p.perronData () ()).omega_dual b = sourcePhysicalScale p * tileLength p b := by
  obtain ⟨c, hc, hv⟩ := source_value_scale_pos p
  have h0 := (p.expanding () ()).letter ⟨0, p.scan_pos⟩
  change (p.expanding () ()).value (wvec p ⟨0, p.scan_pos⟩) =
    (p.perronData () ()).omega_dual ⟨0, p.scan_pos⟩ at h0
  rw [hv, wvec_zero, qeval_qone p.pos, mul_one] at h0
  have hb := (p.expanding () ()).letter b
  change (p.expanding () ()).value (wvec p b) = (p.perronData () ()).omega_dual b at hb
  rw [hv] at hb
  change c * tileLength p b = (p.perronData () ()).omega_dual b at hb
  rw [h0] at hb
  exact hb.symm

/-- The normalized physical length is obtained from the Perron window by the explicit inverse
conversion factor. -/
theorem tileLength_eq_windowToPhysicalScale_mul_omega_dual (p : ParrySourceParam)
    (b : Fin p.scan.N) :
    tileLength p b = sourceWindowToPhysicalScale p * (p.perronData () ()).omega_dual b := by
  rw [omega_dual_eq_physicalScale_mul_tileLength]
  simp [sourceWindowToPhysicalScale, sourcePhysicalScale_ne_zero p]

/-- The explicit conversion factor sends the distinguished Perron window width to one physical
unit.  This is the normalization constant used by the whole bridge. -/
theorem sourceWindowToPhysicalScale_normalizes_zero (p : ParrySourceParam) :
    sourceWindowToPhysicalScale p *
        (p.perronData () ()).omega_dual ⟨0, p.scan_pos⟩ = 1 := by
  change (sourcePhysicalScale p)⁻¹ * sourcePhysicalScale p = 1
  exact inv_mul_cancel₀ (sourcePhysicalScale_ne_zero p)

/-- The labelled physical endpoint set attached to an ambient representative. -/
def sourceAmbientTileSet (p : ParrySourceParam) (x : SourceAmbient p) :
    Set (ℝ × Fin p.scan.N) :=
  {r | ∃ q : PQ p, x.1 - pγ p q ∈ ptile p r.2 ∧
    r.1 = (-pv p q + x.2) / sourcePhysicalScale p}

/-- Adding a diagonal return vector only reindexes the same physical tiles. -/
theorem sourceAmbientTileSet_add_diagonal (p : ParrySourceParam)
    (x : SourceAmbient p) (d : PQ p) :
    sourceAmbientTileSet p (x + sourceDiagonal p d) = sourceAmbientTileSet p x := by
  rcases x with ⟨z, s⟩
  ext r
  constructor
  · rintro ⟨q, htile, hr⟩
    refine ⟨q - d, ?_, ?_⟩
    · change z + pγ p d - pγ p q ∈ ptile p r.2 at htile
      change z - pγ p (q - d) ∈ ptile p r.2
      rw [map_sub]
      convert htile using 1 <;> abel
    · change r.1 = (-pv p q + (s + pv p d)) / sourcePhysicalScale p at hr
      change r.1 = (-pv p (q - d) + s) / sourcePhysicalScale p
      rw [map_sub]
      rw [hr]
      congr 1
      abel
  · rintro ⟨q, htile, hr⟩
    refine ⟨q + d, ?_, ?_⟩
    · change z - pγ p q ∈ ptile p r.2 at htile
      change z + pγ p d - pγ p (q + d) ∈ ptile p r.2
      rw [map_add]
      convert htile using 1 <;> abel
    · change r.1 = (-pv p q + s) / sourcePhysicalScale p at hr
      change r.1 = (-pv p (q + d) + (s + pv p d)) / sourcePhysicalScale p
      rw [map_add]
      rw [hr]
      congr 1
      abel

/-- Equivalent ambient representatives determine the same physical tile set. -/
theorem sourceAmbientTileSet_eq_of_sub_mem (p : ParrySourceParam)
    {x y : SourceAmbient p} (hxy : x - y ∈ sourceDiagonalLattice p) :
    sourceAmbientTileSet p x = sourceAmbientTileSet p y := by
  obtain ⟨d, hd⟩ := hxy
  have hrep : x = y + sourceDiagonal p d := by
    calc
      x = y + (x - y) := by abel
      _ = y + sourceDiagonal p d := by rw [← hd]
  rw [hrep, sourceAmbientTileSet_add_diagonal]

/-- The broad compact model has a canonical labelled physical tile-set realization. -/
noncomputable def sourceCompactModelTileSet (p : ParrySourceParam) :
    SourceCompactModel p → Set (ℝ × Fin p.scan.N) :=
  Quotient.lift (sourceAmbientTileSet p) (by
    intro x y hxy
    have hmk :
        QuotientAddGroup.mk' (sourceDiagonalLattice p) x =
          QuotientAddGroup.mk' (sourceDiagonalLattice p) y :=
      Quotient.sound hxy
    exact sourceAmbientTileSet_eq_of_sub_mem p
      (QuotientAddGroup.eq_iff_sub_mem.mp hmk))

@[simp] theorem sourceCompactModelTileSet_mk (p : ParrySourceParam) (x : SourceAmbient p) :
    sourceCompactModelTileSet p (QuotientAddGroup.mk' (sourceDiagonalLattice p) x) =
      sourceAmbientTileSet p x := rfl

/-- Translation of a labelled endpoint set. -/
def translateTileSet {B : Type*} (t : ℝ) (S : Set (ℝ × B)) : Set (ℝ × B) :=
  (fun r : ℝ × B => (r.1 + t, r.2)) '' S

/-- Adding physical time before normalization adds the same physical displacement after
normalization. -/
theorem source_normalized_endpoint_add_time (p : ParrySourceParam) (a t : ℝ) :
    (a + sourcePhysicalScale p * t) / sourcePhysicalScale p =
      a / sourcePhysicalScale p + t := by
  field_simp [sourcePhysicalScale_ne_zero p]

/-- Physical time translates every normalized endpoint and changes no label. -/
theorem sourceAmbientTileSet_time (p : ParrySourceParam) (x : SourceAmbient p) (t : ℝ) :
    sourceAmbientTileSet p ((0, sourcePhysicalScale p * t) + x) =
      translateTileSet t (sourceAmbientTileSet p x) := by
  rcases x with ⟨z, s⟩
  ext r
  constructor
  · rintro ⟨q, htile, hr⟩
    refine ⟨(r.1 - t, r.2), ?_, ?_⟩
    · refine ⟨q, ?_, ?_⟩
      · simpa using htile
      · change r.1 = (-pv p q + (sourcePhysicalScale p * t + s)) /
          sourcePhysicalScale p at hr
        have hshift :
            (-pv p q + (sourcePhysicalScale p * t + s)) / sourcePhysicalScale p =
              (-pv p q + s) / sourcePhysicalScale p + t := by
          calc
            (-pv p q + (sourcePhysicalScale p * t + s)) / sourcePhysicalScale p =
                ((-pv p q + s) + sourcePhysicalScale p * t) / sourcePhysicalScale p := by
                  congr 1
                  ring
            _ = (-pv p q + s) / sourcePhysicalScale p + t :=
              source_normalized_endpoint_add_time p (-pv p q + s) t
        rw [hr, hshift]
        ring
    · ext <;> simp
  · rintro ⟨u, ⟨q, htile, hu⟩, rfl⟩
    refine ⟨q, ?_, ?_⟩
    · simpa using htile
    · change u.1 + t = (-pv p q + (sourcePhysicalScale p * t + s)) /
        sourcePhysicalScale p
      have hshift :
          (-pv p q + (sourcePhysicalScale p * t + s)) / sourcePhysicalScale p =
            (-pv p q + s) / sourcePhysicalScale p + t := by
        calc
          (-pv p q + (sourcePhysicalScale p * t + s)) / sourcePhysicalScale p =
              ((-pv p q + s) + sourcePhysicalScale p * t) / sourcePhysicalScale p := by
                congr 1
                ring
          _ = (-pv p q + s) / sourcePhysicalScale p + t :=
            source_normalized_endpoint_add_time p (-pv p q + s) t
      rw [hshift, ← hu]

/-- The quotient flow is exactly physical translation of the canonical tile set. -/
theorem sourceCompactModelTileSet_flow (p : ParrySourceParam) (t : ℝ)
    (x : SourceCompactModel p) :
    sourceCompactModelTileSet p ((sourceCompactModelFlow p).act t x) =
      translateTileSet t (sourceCompactModelTileSet p x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro y
  change sourceAmbientTileSet p ((0, sourcePhysicalScale p * t) + y) =
    translateTileSet t (sourceAmbientTileSet p y)
  exact sourceAmbientTileSet_time p y t

/-- A labelled interval represented by a normalized physical endpoint. -/
def physicalTileInterval (p : ParrySourceParam) (r : ℝ × Fin p.scan.N) : Set ℝ :=
  Set.Ico r.1 (r.1 + tileLength p r.2)

/-- Physical geometry without an artificial integer mark or symbolic-history field. -/
structure PhysicalTileGeometry (p : ParrySourceParam) where
  tiles : Set (ℝ × Fin p.scan.N)
  cover : ∀ x : ℝ, ∃ r ∈ tiles, x ∈ physicalTileInterval p r
  disjoint : ∀ r ∈ tiles, ∀ r' ∈ tiles, r ≠ r' →
    Disjoint (physicalTileInterval p r) (physicalTileInterval p r')

/-- The existing geometric output supplies the generic interval-partition
interface directly. Its ordering laws can therefore be constructed without
assuming an already-indexed physical configuration. -/
def PhysicalTileGeometry.intervalPartition (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) :
    Foundations.Substitutions.Geometry.LabelledIntervalPartition (Fin p.scan.N) (tileLength p) where
  tiles := geometry.tiles
  length_pos := tileLength_positive p
  cover := geometry.cover
  disjoint := geometry.disjoint

/-- Each produced geometric tile has an actual adjacent successor. -/
theorem PhysicalTileGeometry.successor_exists (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) (tile : ℝ × Fin p.scan.N)
    (present : tile ∈ geometry.tiles) :
    ∃ next ∈ geometry.tiles, next.1 = tile.1 + tileLength p tile.2 :=
  (geometry.intervalPartition p).successor_exists tile present

/-- A zero-owning geometric tile anchors the indexing. Only the integer mark
is added; the unmarked labelled endpoint set remains exactly the original set. -/
noncomputable def PhysicalTileGeometry.indexOrigin (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) : (geometry.intervalPartition p).Tile :=
  ⟨(geometry.cover 0).choose, (geometry.cover 0).choose_spec.1⟩

noncomputable def PhysicalTileGeometry.indexedEndpoint (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) : ℤ → ℝ :=
  (geometry.intervalPartition p).endpointAt (geometry.indexOrigin p)

noncomputable def PhysicalTileGeometry.indexedLabel (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) : ℤ → Fin p.scan.N :=
  (geometry.intervalPartition p).labelAt (geometry.indexOrigin p)

theorem PhysicalTileGeometry.indexedEndpoint_strictMono (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) : StrictMono (geometry.indexedEndpoint p) :=
  (geometry.intervalPartition p).endpointAt_strictMono (geometry.indexOrigin p)

theorem PhysicalTileGeometry.indexedEndpoint_step (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) (index : ℤ) :
    geometry.indexedEndpoint p (index+1) =
      geometry.indexedEndpoint p index + tileLength p (geometry.indexedLabel p index) :=
  (geometry.intervalPartition p).endpointAt_step (geometry.indexOrigin p) index

theorem PhysicalTileGeometry.indexedEndpoint_covers (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) (point : ℝ) :
    ∃ index : ℤ, geometry.indexedEndpoint p index ≤ point ∧
      point < geometry.indexedEndpoint p (index+1) :=
  (geometry.intervalPartition p).endpointAt_covers (geometry.indexOrigin p) point

/-- Indexing preserves all labelled geometry, not just the selected origin or a prefix. -/
theorem PhysicalTileGeometry.indexedTileSet (p : ParrySourceParam)
    (geometry : PhysicalTileGeometry p) :
    Set.range (fun index => (geometry.indexedEndpoint p index, geometry.indexedLabel p index)) =
      geometry.tiles := by
  ext tile
  constructor
  · rintro ⟨index, rfl⟩
    exact ((geometry.intervalPartition p).tileAt (geometry.indexOrigin p) index).property
  · intro present
    obtain ⟨index, same⟩ := (geometry.intervalPartition p).tileAt_surjective
      (geometry.indexOrigin p) ⟨tile, present⟩
    refine ⟨index, ?_⟩
    exact congrArg Subtype.val same

@[ext] theorem PhysicalTileGeometry.ext {p : ParrySourceParam}
    {G H : PhysicalTileGeometry p} (h : G.tiles = H.tiles) : G = H := by
  cases G
  cases H
  cases h
  rfl

/-- A regular degree-one ambient representative produces a genuine normalized tiling of `ℝ`. -/
noncomputable def sourceAmbientTileGeometry (p : ParrySourceParam) (hm : pmult p = 1)
    (x : SourceAmbient p) (hx : x.1 ∈ sourceRegular p) : PhysicalTileGeometry p where
  tiles := sourceAmbientTileSet p x
  cover := by
    intro h
    have hc : 0 < sourcePhysicalScale p := sourcePhysicalScale_pos p
    obtain ⟨r, hrtiles, hrint⟩ := (source_model_tiling p hm x.1 hx).1
      (sourcePhysicalScale p * h - x.2)
    obtain ⟨q, b⟩ := r
    change x.1 - pγ p q ∈ ptile p b at hrtiles
    change -pv p q ≤ sourcePhysicalScale p * h - x.2 ∧
      sourcePhysicalScale p * h - x.2 <
        -pv p q + (p.perronData () ()).omega_dual b at hrint
    let a : ℝ := (-pv p q + x.2) / sourcePhysicalScale p
    refine ⟨(a, b), ?_, ?_⟩
    · exact ⟨q, hrtiles, rfl⟩
    · change a ≤ h ∧ h < a + tileLength p b
      have ha : a * sourcePhysicalScale p = -pv p q + x.2 := by
        dsimp [a]
        field_simp [hc.ne']
      rw [omega_dual_eq_physicalScale_mul_tileLength p b] at hrint
      constructor <;> nlinarith
  disjoint := by
    intro r hr r' hr' hne
    obtain ⟨q, hq, hrend⟩ := hr
    obtain ⟨q', hq', hr'end⟩ := hr'
    have hpairs : (q, r.2) ≠ (q', r'.2) := by
      intro hpair
      have hqeq : q = q' := congrArg (fun w : PQ p × Fin p.scan.N => w.1) hpair
      have hbeq : r.2 = r'.2 := congrArg (fun w : PQ p × Fin p.scan.N => w.2) hpair
      apply hne
      apply Prod.ext
      · rw [hrend, hr'end, hqeq]
      · exact hbeq
    have hmodel := (source_model_tiling p hm x.1 hx).2 (q, r.2) hq (q', r'.2) hq' hpairs
    rw [Set.disjoint_left]
    rw [Set.disjoint_left] at hmodel
    intro h hh hh'
    have hc : 0 < sourcePhysicalScale p := sourcePhysicalScale_pos p
    have hs : sourcePhysicalScale p * h - x.2 ∈ (sourceTiling p).modelInterval (q, r.2) := by
      change -pv p q ≤ sourcePhysicalScale p * h - x.2 ∧
        sourcePhysicalScale p * h - x.2 <
          -pv p q + (p.perronData () ()).omega_dual r.2
      change r.1 ≤ h ∧ h < r.1 + tileLength p r.2 at hh
      rw [hrend] at hh
      rw [omega_dual_eq_physicalScale_mul_tileLength p r.2]
      have hrscale : r.1 * sourcePhysicalScale p = -pv p q + x.2 := by
        rw [hrend]
        field_simp [hc.ne']
      constructor <;> nlinarith
    have hs' : sourcePhysicalScale p * h - x.2 ∈ (sourceTiling p).modelInterval (q', r'.2) := by
      change -pv p q' ≤ sourcePhysicalScale p * h - x.2 ∧
        sourcePhysicalScale p * h - x.2 <
          -pv p q' + (p.perronData () ()).omega_dual r'.2
      change r'.1 ≤ h ∧ h < r'.1 + tileLength p r'.2 at hh'
      rw [hr'end] at hh'
      rw [omega_dual_eq_physicalScale_mul_tileLength p r'.2]
      have hrscale : r'.1 * sourcePhysicalScale p = -pv p q' + x.2 := by
        rw [hr'end]
        field_simp [hc.ne']
      constructor <;> nlinarith
    exact hmodel hs hs'

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
open Foundations.FiniteAdelicCarrier.Executable

/-- The supplied law validates the bridge method uniformly when every admitted row is guaranteed
to produce the checked source artifacts consumed by the downstream method. -/
def BroadBridgeMethodAdequate (provided : Law) : Prop :=
  ParrySourceParam.Covers provided

/-- Explicit data consumed by the bridge.  The point and real offset are ordinary data; the
remaining fields certify that the row and point lie in the domain on which the geometric theorem
applies. -/
structure BroadBridgeInput (p : ParrySourceParam) where
  multiplicityOne : pmult p = 1
  regularPoint : PT p
  offset : ℝ
  regular : regularPoint ∈ sourceRegular p

/-- The compact-model state represented by explicit bridge input. -/
noncomputable def BroadBridgeInput.compactPoint (p : ParrySourceParam) (x : BroadBridgeInput p) :
    SourceCompactModel p :=
  QuotientAddGroup.mk' (sourceDiagonalLattice p) (x.regularPoint, x.offset)

/-- Concrete values are sufficient exactly when an explicit bridge input represents the requested
compact point.  This proposition states solvability; the computational bridge itself takes the
explicit `BroadBridgeInput` rather than eliminating this proposition into data. -/
def BroadBridgeInputSufficient (p : ParrySourceParam) (x : SourceCompactModel p) : Prop :=
  ∃ input : BroadBridgeInput p, input.compactPoint p = x

/-- The method-level statement is genuinely universal over every relation admitted by the supplied
law; it does not assert that any particular runtime values have already produced the needed row. -/
theorem broadBridgeMethodAdequate_iff (provided : Law) :
    BroadBridgeMethodAdequate provided ↔
      ∀ rel, provided rel → ParrySourceParam.SourceLaw rel := Iff.rfl

/-- The private semantic law validates the bridge because its completeness theorem produces the
checked source artifacts.  This theorem is proof-level only; the public bridge API remains phrased
in terms of checked source coverage. -/
theorem broadBridgeMethodAdequate_internal :
    BroadBridgeMethodAdequate GreedyMethod.InternalLaw :=
  internalLaw_sourceCoverage

/-- A checked neighbor-cache result produces explicit bridge input without evaluating or printing
that cache in this module. -/
def broadBridgeInputOfNeighborAccepted (p : ParrySourceParam)
    (D : NeighborData p) (hD : neighborAccepted p = some D)
    (z : PT p) (hz : z ∈ sourceRegular p) (s : ℝ) : BroadBridgeInput p where
  multiplicityOne := neighborAccepted_multiplicity_one p D hD
  regularPoint := z
  offset := s
  regular := hz

/-- The explicit cache-backed input certifies instance-level sufficiency for its represented compact
point. -/
theorem broadBridgeInputSufficient_of_neighborAccepted (p : ParrySourceParam)
    (D : NeighborData p) (hD : neighborAccepted p = some D)
    (z : PT p) (hz : z ∈ sourceRegular p) (s : ℝ) :
    BroadBridgeInputSufficient p
      (QuotientAddGroup.mk' (sourceDiagonalLattice p) (z, s)) := by
  refine ⟨broadBridgeInputOfNeighborAccepted p D hD z hz s, ?_⟩
  rfl

/-- The actual geometric state computed from explicit bridge input. -/
noncomputable def broadModelPhysicalGeometry (p : ParrySourceParam) (x : BroadBridgeInput p) :
    PhysicalTileGeometry p :=
  sourceAmbientTileGeometry p x.multiplicityOne (x.regularPoint, x.offset) x.regular

@[simp] theorem broadModelPhysicalGeometry_tiles (p : ParrySourceParam)
    (x : BroadBridgeInput p) :
    (broadModelPhysicalGeometry p x).tiles = sourceCompactModelTileSet p (x.compactPoint p) := rfl

/-- Explicit bridge input transported by physical time. -/
noncomputable def BroadBridgeInput.flow (p : ParrySourceParam) (x : BroadBridgeInput p) (t : ℝ) :
    BroadBridgeInput p where
  multiplicityOne := x.multiplicityOne
  regularPoint := x.regularPoint
  offset := sourcePhysicalScale p * t + x.offset
  regular := x.regular

/-- Transporting explicit bridge input represents the compact-model flow exactly. -/
theorem BroadBridgeInput.compactPoint_flow (p : ParrySourceParam)
    (x : BroadBridgeInput p) (t : ℝ) :
    (x.flow p t).compactPoint p = (sourceCompactModelFlow p).act t (x.compactPoint p) := by
  change QuotientAddGroup.mk' (sourceDiagonalLattice p)
      (x.regularPoint, sourcePhysicalScale p * t + x.offset) =
    QuotientAddGroup.mk' (sourceDiagonalLattice p)
      ((0, sourcePhysicalScale p * t) + (x.regularPoint, x.offset))
  congr 1
  ext <;> simp

/-- Translation of a geometric tiling, retaining its cover and disjointness proofs. -/
noncomputable def translatePhysicalTileGeometry (p : ParrySourceParam) (t : ℝ)
    (G : PhysicalTileGeometry p) : PhysicalTileGeometry p where
  tiles := translateTileSet t G.tiles
  cover := by
    intro x
    obtain ⟨r, hr, hx⟩ := G.cover (x - t)
    refine ⟨(r.1 + t, r.2), ⟨r, hr, rfl⟩, ?_⟩
    change r.1 + t ≤ x ∧ x < r.1 + t + tileLength p r.2
    change r.1 ≤ x - t ∧ x - t < r.1 + tileLength p r.2 at hx
    constructor <;> linarith
  disjoint := by
    intro r hr r' hr' hne
    obtain ⟨a, ha, har⟩ := hr
    obtain ⟨a', ha', har'⟩ := hr'
    subst r
    subst r'
    have hne' : a ≠ a' := by
      intro haa
      apply hne
      subst a'
      rfl
    have hd := G.disjoint a ha a' ha' hne'
    rw [Set.disjoint_left] at hd ⊢
    intro y hy hy'
    have hya : y - t ∈ physicalTileInterval p a := by
      change a.1 ≤ y - t ∧ y - t < a.1 + tileLength p a.2
      change a.1 + t ≤ y ∧ y < a.1 + t + tileLength p a.2 at hy
      constructor <;> linarith
    have hya' : y - t ∈ physicalTileInterval p a' := by
      change a'.1 ≤ y - t ∧ y - t < a'.1 + tileLength p a'.2
      change a'.1 + t ≤ y ∧ y < a'.1 + t + tileLength p a'.2 at hy'
      constructor <;> linarith
    exact hd hya hya'

/-- The constructive model-to-physical map intertwines the two time actions exactly. -/
theorem broadModelPhysicalGeometry_flow (p : ParrySourceParam)
    (x : BroadBridgeInput p) (t : ℝ) :
    broadModelPhysicalGeometry p (x.flow p t) =
      translatePhysicalTileGeometry p t (broadModelPhysicalGeometry p x) := by
  apply PhysicalTileGeometry.ext
  change sourceAmbientTileSet p
      (x.regularPoint, sourcePhysicalScale p * t + x.offset) =
    translateTileSet t (sourceAmbientTileSet p (x.regularPoint, x.offset))
  have h := sourceAmbientTileSet_time p (x.regularPoint, x.offset) t
  simpa using h

/-- The explicit regular degree-one states on which the compact model produces genuine physical
tilings. -/
abbrev BroadBridgeState (p : ParrySourceParam) := BroadBridgeInput p

/-- Two explicit bridge states are physically indistinguishable exactly when they produce the same
labelled endpoint set. -/
def broadPhysicalSetoid (p : ParrySourceParam) : Setoid (BroadBridgeState p) where
  r x y := sourceCompactModelTileSet p (x.compactPoint p) =
    sourceCompactModelTileSet p (y.compactPoint p)
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The physical hull obtained by removing precisely the redundancy invisible to tile geometry. -/
def BroadPhysicalHull (p : ParrySourceParam) := Quotient (broadPhysicalSetoid p)

@[ext] theorem BroadBridgeInput.ext {p : ParrySourceParam} {x y : BroadBridgeInput p}
    (hz : x.regularPoint = y.regularPoint) (hs : x.offset = y.offset) : x = y := by
  cases x with
  | mk hm z s hzreg =>
    cases y with
    | mk hm' z' s' hzreg' =>
      dsimp at hz hs
      subst z'
      subst s'
      rfl

/-- Physical time on explicit bridge states. -/
noncomputable def broadBridgeStateFlow (p : ParrySourceParam) : RealFlow (BroadBridgeState p) where
  act t x := x.flow p t
  zero_act := by
    intro x
    apply BroadBridgeInput.ext
    · rfl
    · simp [BroadBridgeInput.flow]
  add_act := by
    intro s t x
    apply BroadBridgeInput.ext
    · rfl
    · simp [BroadBridgeInput.flow, mul_add, add_assoc]

/-- Physical translation descends through physical indistinguishability. -/
noncomputable def broadPhysicalTranslate (p : ParrySourceParam) (t : ℝ) :
    BroadPhysicalHull p → BroadPhysicalHull p :=
  Quotient.map ((broadBridgeStateFlow p).act t) (by
    intro x y hxy
    change sourceCompactModelTileSet p ((x.flow p t).compactPoint p) =
      sourceCompactModelTileSet p ((y.flow p t).compactPoint p)
    rw [BroadBridgeInput.compactPoint_flow, BroadBridgeInput.compactPoint_flow,
      sourceCompactModelTileSet_flow, sourceCompactModelTileSet_flow, hxy])

/-- The unmarked physical hull carries the exact real translation flow. -/
noncomputable def broadPhysicalHullFlow (p : ParrySourceParam) : RealFlow (BroadPhysicalHull p) where
  act := broadPhysicalTranslate p
  zero_act := by
    intro x
    induction x using Quotient.inductionOn with
    | h x =>
      change Quotient.mk _ ((broadBridgeStateFlow p).act 0 x) = Quotient.mk _ x
      rw [(broadBridgeStateFlow p).zero_act]
  add_act := by
    intro s t x
    induction x using Quotient.inductionOn with
    | h x =>
      change Quotient.mk _ ((broadBridgeStateFlow p).act (s + t) x) =
        Quotient.mk _ ((broadBridgeStateFlow p).act s ((broadBridgeStateFlow p).act t x))
      rw [(broadBridgeStateFlow p).add_act]

/-- The physical hull's labelled endpoint set. -/
noncomputable def broadPhysicalHullTileSet (p : ParrySourceParam) :
    BroadPhysicalHull p → Set (ℝ × Fin p.scan.N) :=
  Quotient.lift (fun x : BroadBridgeState p => sourceCompactModelTileSet p (x.compactPoint p)) (by
    intro x y hxy
    exact hxy)

@[simp] theorem broadPhysicalHullTileSet_mk (p : ParrySourceParam) (x : BroadBridgeState p) :
    broadPhysicalHullTileSet p (Quotient.mk _ x) =
      sourceCompactModelTileSet p (x.compactPoint p) := rfl

/-- Equality in the physical hull is exactly equality of physical labelled tile sets. -/
theorem broadPhysicalHullTileSet_injective (p : ParrySourceParam) :
    Function.Injective (broadPhysicalHullTileSet p) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact Quotient.sound hxy

/-- The physical hull has an actual geometric tiling realization, not merely a proposition saying
one exists. -/
noncomputable def broadPhysicalHullGeometry (p : ParrySourceParam) :
    BroadPhysicalHull p → PhysicalTileGeometry p :=
  Quotient.lift (fun x : BroadBridgeState p => broadModelPhysicalGeometry p x) (by
    intro x y hxy
    apply PhysicalTileGeometry.ext
    rw [broadModelPhysicalGeometry_tiles, broadModelPhysicalGeometry_tiles]
    exact hxy)

@[simp] theorem broadPhysicalHullGeometry_tiles (p : ParrySourceParam) (x : BroadPhysicalHull p) :
    (broadPhysicalHullGeometry p x).tiles = broadPhysicalHullTileSet p x := by
  induction x using Quotient.inductionOn with
  | h x =>
    exact broadModelPhysicalGeometry_tiles p x

/-- The geometric realization is faithful: it loses no physical state. -/
theorem broadPhysicalHullGeometry_injective (p : ParrySourceParam) :
    Function.Injective (broadPhysicalHullGeometry p) := by
  intro x y hxy
  apply broadPhysicalHullTileSet_injective p
  have htiles := congrArg PhysicalTileGeometry.tiles hxy
  simpa [broadPhysicalHullGeometry_tiles] using htiles

/-- The actual physical flow is ordinary translation of the constructed tile geometry. -/
theorem broadPhysicalHullGeometry_flow (p : ParrySourceParam) (t : ℝ)
    (x : BroadPhysicalHull p) :
    broadPhysicalHullGeometry p ((broadPhysicalHullFlow p).act t x) =
      translatePhysicalTileGeometry p t (broadPhysicalHullGeometry p x) := by
  induction x using Quotient.inductionOn with
  | h x =>
    change broadModelPhysicalGeometry p (x.flow p t) =
      translatePhysicalTileGeometry p t (broadModelPhysicalGeometry p x)
    exact broadModelPhysicalGeometry_flow p x t

/-- The physical geometry state is the quotient itself; its actual labelled tiling is supplied by
`broadPhysicalHullGeometry`.  This keeps the inverse computational instead of recovering a source
state from a proposition-valued range witness. -/
abbrev BroadPhysicalGeometry (p : ParrySourceParam) := BroadPhysicalHull p

/-- Computational identification of the physical hull with the physical-geometry state. -/
def broadPhysicalGeometryEquiv (p : ParrySourceParam) :
    BroadPhysicalHull p ≃ BroadPhysicalGeometry p :=
  Equiv.refl _

/-- Reconstruction is the inverse of the explicit equivalence, with no choice. -/
def reconstructBroadPhysicalHull (p : ParrySourceParam) :
    BroadPhysicalGeometry p → BroadPhysicalHull p :=
  id

@[simp] theorem reconstructBroadPhysicalHull_realization (p : ParrySourceParam)
    (x : BroadPhysicalHull p) :
    reconstructBroadPhysicalHull p (broadPhysicalGeometryEquiv p x) = x := rfl

@[simp] theorem broadPhysicalGeometry_reconstruct (p : ParrySourceParam)
    (G : BroadPhysicalGeometry p) :
    broadPhysicalGeometryEquiv p (reconstructBroadPhysicalHull p G) = G := rfl

/-- The real translation flow on physical-geometry states. -/
noncomputable def broadPhysicalGeometryFlow (p : ParrySourceParam) :
    RealFlow (BroadPhysicalGeometry p) :=
  broadPhysicalHullFlow p

/-- At every physical time, the explicit equivalence is a first-class dynamical conjugacy. -/
def broadPhysicalConjugacy (p : ParrySourceParam) (t : ℝ) :
    DynamicalConjugacy
      ((broadPhysicalHullFlow p).act t)
      ((broadPhysicalGeometryFlow p).act t) where
  equiv := broadPhysicalGeometryEquiv p
  intertwine := by
    intro x
    rfl

/-- The physical flow realizes literal translation by the requested displacement. -/
theorem broadPhysicalGeometryFlow_eq_translate (p : ParrySourceParam) (t : ℝ)
    (G : BroadPhysicalGeometry p) :
    broadPhysicalHullGeometry p ((broadPhysicalGeometryFlow p).act t G) =
      translatePhysicalTileGeometry p t (broadPhysicalHullGeometry p G) :=
  broadPhysicalHullGeometry_flow p t G

/-- The concrete quotient map from explicit bridge states to physical states. -/
def broadModelToPhysicalHull (p : ParrySourceParam) : BroadBridgeState p → BroadPhysicalHull p :=
  Quotient.mk _

@[simp] theorem broadModelToPhysicalHull_geometry (p : ParrySourceParam) (x : BroadBridgeState p) :
    broadPhysicalHullGeometry p (broadModelToPhysicalHull p x) =
      broadModelPhysicalGeometry p x := rfl

/-- The model-to-physical quotient map is exactly equivariant. -/
theorem broadModelToPhysicalHull_flow (p : ParrySourceParam) (x : BroadBridgeState p) (t : ℝ) :
    broadModelToPhysicalHull p ((broadBridgeStateFlow p).act t x) =
      (broadPhysicalHullFlow p).act t (broadModelToPhysicalHull p x) := rfl

/-- The faithful unindexed tile-set realization of the existing physical-tiling quotient. -/
def physicalTileSet (p : ParrySourceParam) :
    PhysicalTiling p → Set (ℝ × Fin p.scan.N) :=
  Quotient.lift (tileSet p) (by
    intro C D h
    exact h)

@[simp] theorem physicalTileSet_mk (p : ParrySourceParam) (C : TilingConfiguration p) :
    physicalTileSet p (Quotient.mk _ C) = tileSet p C := rfl

/-- `PhysicalTiling` has no information beyond its labelled endpoint set. -/
theorem physicalTileSet_injective (p : ParrySourceParam) :
    Function.Injective (physicalTileSet p) := by
  intro C D h
  induction C using Quotient.inductionOn with
  | h C =>
    induction D using Quotient.inductionOn with
    | h D =>
      exact Quotient.sound h

/-- Physical translation is literal endpoint translation after forgetting the index. -/
theorem physicalTileSet_flow (p : ParrySourceParam) (t : ℝ) (C : PhysicalTiling p) :
    physicalTileSet p ((physicalTilingFlow p).act t C) =
      translateTileSet t (physicalTileSet p C) := by
  induction C using Quotient.inductionOn with
  | h C =>
    change tileSet p (translateConfiguration p t C) = translateTileSet t (tileSet p C)
    exact tileSet_translate p C t

/-- Exact statement that a broad-model point is represented by an existing indexed legal physical
tiling.  This is stronger than geometric realizability and records the symbolic-language layer. -/
def BroadModelRealizable (p : ParrySourceParam) (x : SourceCompactModel p) : Prop :=
  ∃ C : PhysicalTiling p, physicalTileSet p C = sourceCompactModelTileSet p x

/-- Indexed-legal realizability is preserved by the matching real flows. -/
theorem BroadModelRealizable.flow (p : ParrySourceParam) {x : SourceCompactModel p}
    (hx : BroadModelRealizable p x) (t : ℝ) :
    BroadModelRealizable p ((sourceCompactModelFlow p).act t x) := by
  obtain ⟨C, hC⟩ := hx
  refine ⟨(physicalTilingFlow p).act t C, ?_⟩
  rw [physicalTileSet_flow, sourceCompactModelTileSet_flow, hC]

/-- Explicit indexed-legal realization data.  The physical tiling is ordinary data carried by the
package; the certification equality is proof-only. -/
structure BroadModelPhysicalRealization (p : ParrySourceParam) where
  model : SourceCompactModel p
  physical : PhysicalTiling p
  realizes : physicalTileSet p physical = sourceCompactModelTileSet p model

/-- An explicit realization always proves the proposition-level solvability statement. -/
theorem BroadModelPhysicalRealization.realizable (p : ParrySourceParam)
    (x : BroadModelPhysicalRealization p) : BroadModelRealizable p x.model := by
  exact ⟨x.physical, x.realizes⟩

/-- The model-to-physical state is the explicit physical component, not a witness recovered from a
proposition. -/
def broadModelToPhysical (p : ParrySourceParam)
    (x : BroadModelPhysicalRealization p) : PhysicalTiling p :=
  x.physical

@[simp] theorem broadModelToPhysical_tileSet (p : ParrySourceParam)
    (x : BroadModelPhysicalRealization p) :
    physicalTileSet p (broadModelToPhysical p x) = sourceCompactModelTileSet p x.model :=
  x.realizes

/-- Explicit realization data transported by physical time. -/
noncomputable def BroadModelPhysicalRealization.flow (p : ParrySourceParam)
    (x : BroadModelPhysicalRealization p) (t : ℝ) : BroadModelPhysicalRealization p where
  model := (sourceCompactModelFlow p).act t x.model
  physical := (physicalTilingFlow p).act t x.physical
  realizes := by
    rw [physicalTileSet_flow, sourceCompactModelTileSet_flow, x.realizes]

/-- The indexed-legal model-to-physical map intertwines physical time exactly. -/
theorem broadModelToPhysical_flow (p : ParrySourceParam)
    (x : BroadModelPhysicalRealization p) (t : ℝ) :
    broadModelToPhysical p (x.flow p t) =
      (physicalTilingFlow p).act t (broadModelToPhysical p x) := rfl

end Implementation.Substitutions.SourceCoordinates
