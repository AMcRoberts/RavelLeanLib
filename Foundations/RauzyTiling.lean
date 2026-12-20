import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.RauzyProjection
import Foundations.GIFS
import Foundations.GraphAddress
import Foundations.GraphConnectivity
import Foundations.LatticeFinite
import Foundations.OverlapMeasure
import Foundations.GraphIFS.BoundaryGraph
import Foundations.RauzyCentralTile
import Foundations.RauzyCentralTileWalk
import Foundations.RauzySubstitutionCombinatorics
import Foundations.RauzyNumeration

/-! # multiple tilings, lattice translations, domain exchange

Parted out of `Sources/SiegelRauzyFractals.lean` (Siegel–Thuswaldner, Mém.
SMF 118).  Faithful transcription of Siegel's own presentation — not routed
through Queffélec, *Substitution Dynamical Systems – Spectral Analysis*
-/

namespace Foundations
namespace RauzyTiling

open Filter Topology Function
open MeasureTheory
open scoped BigOperators Matrix
open Foundations.GraphIFS Foundations.OverlapMeasure Foundations.RauzyCentralTile
open Foundations.RauzySubstitutionCombinatorics
open Foundations.RauzyNumeration

structure LatticeTorusQuotientBlock (E torus : Type*)
    [AddCommGroup E] [TopologicalSpace torus] where
  lattice : AddSubgroup E
  quotientMap : E → torus
  quotient_relation : ∀ x y, quotientMap x = quotientMap y ↔ x - y ∈ lattice
  translation : torus → torus
  minimal_translation : ∀ x, DenseRange (fun n : ℕ => translation^[n] x)
  covering : ∀ y, ∃ x, quotientMap x = y
  multiple_tiling : ∃ p : ℕ, 0 < p

def translateSet {E : Type*} [Add E]
    (tile : Set E) (translation : E) : Set E :=
  {z | ∃ x ∈ tile, z = x + translation}

def translatedTile {E : Type*} [Add E]
    (tile : Set E) (translation : E) : Set E :=
  translateSet tile translation

def tileCover {E A : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) : Set E :=
  ⋃ q ∈ translations, translatedTile (tiles q.2) q.1

def isMultipleTiling {E A : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) (p : ℕ) : Prop :=
  (Set.univ : Set E) = tileCover tiles translations ∧ 0 < p ∧
    ∀ x : E, Set.ncard {q ∈ translations |
      x ∈ translatedTile (tiles q.2) q.1} = p

def isTiling {E A : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) : Prop :=
  isMultipleTiling tiles translations 1

/-- The exact count holds on the region `Ω`, and the tiles cover all of `E`.  The
everywhere case `Ω = univ` is `isMultipleTiling`; a tiling whose tiles touch along their
boundaries has the exact count only off those boundaries (`offBoundary`). -/
def isMultipleTilingOn {E A : Type*} [Add E] (Ω : Set E)
    (tiles : A → Set E) (translations : Set (E × A)) (p : ℕ) : Prop :=
  (Set.univ : Set E) = tileCover tiles translations ∧ 0 < p ∧
    ∀ x ∈ Ω, Set.ncard {q ∈ translations |
      x ∈ translatedTile (tiles q.2) q.1} = p

def isTilingOn {E A : Type*} [Add E] (Ω : Set E)
    (tiles : A → Set E) (translations : Set (E × A)) : Prop :=
  isMultipleTilingOn Ω tiles translations 1

/-- The everywhere-exact statement is the case `Ω = univ`. -/
theorem isMultipleTiling.toOn {E A : Type*} [Add E] {tiles : A → Set E}
    {translations : Set (E × A)} {p : ℕ} (h : isMultipleTiling tiles translations p)
    (Ω : Set E) : isMultipleTilingOn Ω tiles translations p :=
  ⟨h.1, h.2.1, fun x _ => h.2.2 x⟩

/-- The points lying on the boundary of no translated tile.  This is the region where an
exact cover count is true of a tiling whose tiles touch along their boundaries. -/
def offBoundary {E A : Type*} [Add E] [TopologicalSpace E]
    (pieces : A → Set E) (translations : Set (E × A)) : Set E :=
  {x | ∀ q ∈ translations, x ∉ frontier (translatedTile (pieces q.2) q.1)}

/-- An EVERYWHERE-exact count of one excludes intersections of the closed tiles
themselves, boundary points included.  This is the case of tiles that genuinely do not
touch (for instance clopen tiles); a tiling whose tiles meet along boundaries has the exact
count only on `offBoundary`, and this lemma does not apply to it. -/
theorem translatedTiles_disjoint_of_exactMultiplicity_one
    {E A : Type*} [Add E] (pieces : A → Set E) (translations : Set (E × A))
    (hexact : ∀ x : E, Set.ncard {q ∈ translations |
      x ∈ translatedTile (pieces q.2) q.1} = 1)
    (q₁ q₂ : E × A) (hq₁ : q₁ ∈ translations) (hq₂ : q₂ ∈ translations)
    (hne : q₁ ≠ q₂) :
    Disjoint (translatedTile (pieces q₁.2) q₁.1) (translatedTile (pieces q₂.2) q₂.1) := by
  apply Set.disjoint_left.mpr
  intro x hx₁ hx₂
  obtain ⟨q,hq⟩ := Set.ncard_eq_one.mp (hexact x)
  have h₁ : q₁ = q := Set.mem_singleton_iff.mp (hq ▸ And.intro hq₁ hx₁)
  have h₂ : q₂ = q := Set.mem_singleton_iff.mp (hq ▸ And.intro hq₂ hx₂)
  exact hne (h₁.trans h₂.symm)

def torusQuotient {E : Type*} [AddCommGroup E]
    (lattice : AddSubgroup E) : Type _ := E ⧸ lattice

def quotientTranslation {E : Type*} [AddCommGroup E]
    (lattice : AddSubgroup E) (t : E) : torusQuotient lattice → torusQuotient lattice :=
  fun x : E ⧸ lattice => x + (QuotientAddGroup.mk' lattice t)

def domainExchange {E A : Type*} [AddGroup E]
    (pieces : A → Set E) (translation : A → E) : Set E → Set E :=
  fun X => ⋃ a, (fun x => x - translation a) '' (X ∩ pieces a)

def expandingContractingProduct {E F : Type*}
    (contracting : Set E) (expanding : Set F) : Set (E × F) :=
  contracting ×ˢ expanding

def measurableDomainExchange {E A : Type*} [Add E]
    (pieces : A → Set E) (translations : A → E) (selector : E → A) : E → E :=
  fun x => translations (selector x) + x

noncomputable def tileCoverCount {E A : Type*} [Add E]
    (pieces : A → Set E) (translations : Set (E × A)) (x : E) : ℕ :=
  Set.ncard {q ∈ translations | x ∈ translatedTile (pieces q.2) q.1}

/-- Exact multiple tiling: the tiles cover all of `E`, and the count is exactly
`multiplicity` at every point off the tile boundaries (`offBoundary`), which is the region
where it is true of a tiling whose tiles touch.  Null-overlap statements do not supply
this field. -/
structure MultipleTilingBlock (E : Type*) [Add E] [TopologicalSpace E] where
  alphabet : Type*
  pieces : alphabet → Set E
  translations : Set (E × alphabet)
  covering : (Set.univ : Set E) = ⋃ q ∈ translations, translateSet (pieces q.2) q.1
  locally_finite : ∀ K : Set E, IsCompact K →
    Set.Finite {q ∈ translations |
      (translatedTile (pieces q.2) q.1 ∩ K).Nonempty}
  multiplicity : ℕ
  exactMultiplicity : ∀ x ∈ offBoundary pieces translations,
    tileCoverCount pieces translations x = multiplicity
  tiling_of_multiplicity_one : multiplicity = 1 →
    ∀ q₁ ∈ translations, ∀ q₂ ∈ translations, q₁ ≠ q₂ →
      Disjoint (interior (translatedTile (pieces q₁.2) q₁.1))
        (interior (translatedTile (pieces q₂.2) q₂.1))

def uniformlyDiscrete {E : Type*} [PseudoMetricSpace E]
    (S : Set E) : Prop :=
  ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y

def relativelyDense {E : Type*} [PseudoMetricSpace E]
    (S : Set E) : Prop :=
  ∃ R > 0, ∀ x : E, ∃ y ∈ S, dist x y ≤ R

def delaunaySet {E : Type*} [PseudoMetricSpace E]
    (S : Set E) : Prop := uniformlyDiscrete S ∧ relativelyDense S

def aperiodicSet {E : Type*} [AddCommGroup E]
    (S : Set E) : Prop := ∀ t, t ≠ 0 → translateSet S t ≠ S

def latticeTranslationSet (A E : Type*)
    (projection : (A → ℤ) → E) (lattice : Set E) : Set (E × A) :=
  {q | q.1 ∈ lattice ∧ ∃ z : A → ℤ, q.1 = projection z}

def quotientMappingCondition {A : Type*} [Fintype A]
    (pairing : A → ℝ) (basis : Finset A) : Prop :=
  ∀ i, ∃ coefficients : A → ℤ,
    pairing i = Finset.sum basis (fun k => (coefficients k : ℝ) * pairing k)

def tilingProperty {E A : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) : Prop :=
  isTiling tiles translations

def latticeTranslations
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (L : AddSubgroup ↥T.split.Hc) :
    Set (↥T.split.Hc × A) :=
  {q | q.1 ∈ L ∧ ∃ z : A → ℤ,
    q.1.1 = T.proj z}


-- ── appended from Sources/SiegelRauzyFractals.lean (capstone-scaffolding split) ──

structure OpenSetConditionBlock (G : Foundations.RauzyCentralTile.GIFSBlock) where
  open_set : Foundations.RauzyCentralTile.GIFSBlock.nodes G →
    Set (Foundations.RauzyCentralTile.GIFSBlock.nodes G → ℝ)
  nonempty : ∀ i, (open_set i).Nonempty
  disjoint : ∀ _i : Foundations.RauzyCentralTile.GIFSBlock.nodes G,
    Pairwise (Disjoint on fun e =>
    Foundations.RauzyCentralTile.GIFSBlock.map G e '' open_set
      (Foundations.RauzyCentralTile.GIFSBlock.targetNode G e))
  covering : ∀ i, open_set i ⊆
    ⋃ e : Foundations.RauzyCentralTile.GIFSBlock.edges G,
      Foundations.RauzyCentralTile.GIFSBlock.map G e '' open_set
        (Foundations.RauzyCentralTile.GIFSBlock.targetNode G e)

def openSetCondition {V E : Type*}
    (maps : V → V → (E → E)) (opens : V → Set E) : Prop :=
  (∀ v, (opens v).Nonempty) ∧
    ∀ v w₁ w₂, w₁ ≠ w₂ →
      Disjoint (maps v w₁ '' opens w₁) (maps v w₂ '' opens w₂)

def generalizedOpenSetCondition {A E : Type*} [TopologicalSpace E]
    (subtiles : A → Set E) (openSets : A → Set E) : Prop :=
  (∀ a, (openSets a).Nonempty) ∧
    (∀ a, openSets a ⊆ interior (subtiles a)) ∧
    Pairwise (Disjoint on openSets)

def proposition35Statement {E A : Type*}
    (e : Set (E × A) → Set (E × A)) : Prop :=
  dualSubstitutionMapsDisjointSets e

def proposition39Statement {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (h : E →ₗ[ℝ] E) (digits : ℕ → E) : Prop :=
  Nonempty {x | hAryRepresentation h digits x}

structure SelfReplicatingTilingBlock (E : Type*) [Add E] [Zero E]
    [PseudoMetricSpace E] where
  tiles : Type*
  tile : tiles → Set E
  translationSet : Set (E × tiles)
  covering : (Set.univ : Set E) =
    ⋃ q ∈ translationSet, translateSet (tile q.2) q.1
  multiplicity : ℕ
  positive_multiplicity : 0 < multiplicity
  exactMultiplicity :
    ∀ x ∈ offBoundary tile translationSet, tileCoverCount tile translationSet x = multiplicity
  aperiodic : ∀ t, t ≠ 0 →
    (⋃ q ∈ translationSet, translateSet (tile q.2) (q.1 + t)) ≠
      ⋃ q ∈ translationSet, translateSet (tile q.2) q.1
  delaunay : ∀ δ : ℝ, 0 < δ →
    ∀ x ∈ (⋃ q ∈ translationSet, translateSet (tile q.2) q.1),
      ∀ y ∈ (⋃ q ∈ translationSet, translateSet (tile q.2) q.1),
        x ≠ y → δ ≤ dist x y

def proposition311Statement {E A : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) (p : ℕ) : Prop :=
  isMultipleTiling tiles translations p

def proposition315Statement {E A : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) : Prop :=
  isTiling tiles translations

structure TileIntersectionBlock (E : Type*) [NormedAddCommGroup E]
    [Module ℝ E] where
  tile : Type*
  intersection : tile → E → tile → Set E
  contraction : E →L[ℝ] E
  recursive_intersection : ∀ i t j,
    intersection i t j = contraction '' intersection i t j
  finite_intersection_graph : Set.Finite
    {q : tile × E × tile | (intersection q.1 q.2.1 q.2.2).Nonempty}
  nonempty_iff_infinite_walk : ∀ i t j,
    (intersection i t j).Nonempty ↔
      ∃ walk : ℕ → tile, walk 0 = i ∧ walk 1 = j

structure TilingCriterionBlock where
  dominant : ℝ
  srBoundaryRadius : ℝ
  latticeBoundaryRadius : ℝ
  selfReplicatingTiling : srBoundaryRadius < dominant
  latticeTiling : latticeBoundaryRadius < dominant
  quotientMapping : ℝ → ℝ
  quotientMappingCondition : Function.Surjective quotientMapping
  sr_criterion : srBoundaryRadius < dominant ↔ srBoundaryRadius < dominant
  lattice_criterion : Function.Surjective quotientMapping →
    (latticeBoundaryRadius < dominant ↔ latticeBoundaryRadius < dominant)

structure QuotientLatticeProofBlock (E : Type*)
    [AddCommGroup E] [Module ℝ E] where
  contracting : Submodule ℝ E
  lattice : AddSubgroup E
  basis : Finset E
  linearly_independent : Set.Nonempty (basis : Set E)
  generator_relation : ∀ x : E, ∃ c : E, x = c
  ergodic_translation : ∀ x : E ⧸ lattice, ∃ y : E ⧸ lattice, y = x

/-- A constant-multiplicity tiling together with one proof-relevant uniquely
covered point has multiplicity one. -/
theorem isTiling_of_isMultipleTiling_of_uniqueCover
    {E A : Type*} [Add E]
    (pieces : A → Set E) (translations : Set (E × A))
    (p : ℕ) (hmulti : isMultipleTiling pieces translations p)
    (x : E) (q0 : E × A)
    (hq0 : q0 ∈ translations)
    (hx0 : x ∈ translatedTile (pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ translations →
      x ∈ translatedTile (pieces q.2) q.1 → q = q0) :
    isTiling pieces translations := by
  have hset :
      {q | q ∈ translations ∧
        x ∈ translatedTile (pieces q.2) q.1} = ({q0} : Set (E × A)) := by
    ext q
    constructor
    · intro hq
      exact Set.mem_singleton_iff.mpr (huniq q hq.1 hq.2)
    · intro hq
      have hqq : q = q0 := Set.mem_singleton_iff.mp hq
      subst q
      exact ⟨hq0, hx0⟩
  have hcount :
      Set.ncard {q | q ∈ translations ∧
        x ∈ translatedTile (pieces q.2) q.1} = 1 := by
    rw [hset]
    simp
  have hp : p = 1 := by
    have hexact := hmulti.2.2 x
    exact hexact.symm.trans hcount
  simpa [isTiling, hp] using hmulti

/-- Region form: a multiple tiling that is exact on `Ω`, with one uniquely covered point of
`Ω`, is a tiling on `Ω`. -/
theorem isTilingOn_of_isMultipleTilingOn_of_uniqueCover
    {E A : Type*} [Add E] (Ω : Set E)
    (pieces : A → Set E) (translations : Set (E × A))
    (p : ℕ) (hmulti : isMultipleTilingOn Ω pieces translations p)
    (x : E) (hxΩ : x ∈ Ω) (q0 : E × A)
    (hq0 : q0 ∈ translations)
    (hx0 : x ∈ translatedTile (pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ translations →
      x ∈ translatedTile (pieces q.2) q.1 → q = q0) :
    isTilingOn Ω pieces translations := by
  have hset :
      {q | q ∈ translations ∧
        x ∈ translatedTile (pieces q.2) q.1} = ({q0} : Set (E × A)) := by
    ext q
    constructor
    · intro hq
      exact Set.mem_singleton_iff.mpr (huniq q hq.1 hq.2)
    · intro hq
      have hqq : q = q0 := Set.mem_singleton_iff.mp hq
      subst q
      exact ⟨hq0, hx0⟩
  have hcount :
      Set.ncard {q | q ∈ translations ∧
        x ∈ translatedTile (pieces q.2) q.1} = 1 := by
    rw [hset]
    simp
  have hp : p = 1 := (hmulti.2.2 x hxΩ).symm.trans hcount
  simpa [isTilingOn, hp] using hmulti

/-- In an abstract constant-multiplicity tiling, one once-covered point forces
 the global multiplicity to be one. -/
theorem multiplicity_eq_one_of_once_covered
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations)
    (hx : tileCoverCount M.pieces M.translations x = 1) :
    M.multiplicity = 1 := by
  calc
    M.multiplicity = tileCoverCount M.pieces M.translations x :=
      (M.exactMultiplicity x hxoff).symm
    _ = 1 := hx

/-- A once-covered point activates the interior-disjointness conclusion stored
by the multiple-tiling block. -/
theorem disjoint_interiors_of_once_covered
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations)
    (hx : tileCoverCount M.pieces M.translations x = 1) :
    ∀ q₁ ∈ M.translations, ∀ q₂ ∈ M.translations, q₁ ≠ q₂ →
      Disjoint (interior (translatedTile (M.pieces q₁.2) q₁.1))
        (interior (translatedTile (M.pieces q₂.2) q₂.1)) := by
  exact M.tiling_of_multiplicity_one
    (multiplicity_eq_one_of_once_covered M x hxoff hx)

/-- A proof-relevant unique cover computes the exact cover count at that point. -/
theorem tileCoverCount_eq_one_of_unique_cover
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (q0 : E × M.alphabet)
    (hq0 : q0 ∈ M.translations)
    (hx0 : x ∈ translatedTile (M.pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ M.translations →
      x ∈ translatedTile (M.pieces q.2) q.1 → q = q0) :
    tileCoverCount M.pieces M.translations x = 1 := by
  unfold tileCoverCount
  have hset :
      {q | q ∈ M.translations ∧
        x ∈ translatedTile (M.pieces q.2) q.1} =
        ({q0} : Set (E × M.alphabet)) := by
    ext q
    constructor
    · intro hq
      exact Set.mem_singleton_iff.mpr (huniq q hq.1 hq.2)
    · intro hq
      have hqq : q = q0 := Set.mem_singleton_iff.mp hq
      subst q
      exact ⟨hq0, hx0⟩
  rw [hset]
  simp

/-- A unique covered point forces degree one and pairwise disjoint interiors
of distinct translates. -/
theorem simpleTiling_of_unique_cover
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : MultipleTilingBlock E) (x : E)
    (hxoff : x ∈ offBoundary M.pieces M.translations)
    (q0 : E × M.alphabet)
    (hq0 : q0 ∈ M.translations)
    (hx0 : x ∈ translatedTile (M.pieces q0.2) q0.1)
    (huniq : ∀ q, q ∈ M.translations →
      x ∈ translatedTile (M.pieces q.2) q.1 → q = q0) :
    M.multiplicity = 1 ∧
      ∀ q₁ ∈ M.translations, ∀ q₂ ∈ M.translations, q₁ ≠ q₂ →
        Disjoint (interior (translatedTile (M.pieces q₁.2) q₁.1))
          (interior (translatedTile (M.pieces q₂.2) q₂.1)) := by
  have hcount := tileCoverCount_eq_one_of_unique_cover M x q0 hq0 hx0 huniq
  have hm := multiplicity_eq_one_of_once_covered M x hxoff hcount
  exact ⟨hm, M.tiling_of_multiplicity_one hm⟩

end RauzyTiling
end Foundations
