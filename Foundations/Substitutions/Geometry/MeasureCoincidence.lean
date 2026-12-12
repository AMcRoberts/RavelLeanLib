import Mathlib
import Foundations.Substitutions.Dynamics.BargeKwapiszCore
import Foundations.RauzySubstitutionCombinatorics
import Foundations.RauzyTiling
import Foundations.NaturalExtensionDynamics
open Foundations
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations.WordSubstitution
open MeasureTheory
open scoped BigOperators Topology

namespace Foundations.Substitutions.Geometry.MeasureCoincidence

/-- The exact-to-null interface is one-way: exact count one at every carrier
point excludes even boundary intersections, hence implies null intersections
for any measure. Null overlap alone does not establish exact tiling. -/
theorem null_intersection_of_exactMultiplicity_one
    {E A : Type*} [Add E] [MeasurableSpace E] (μ : Measure E)
    (pieces : A → Set E) (translations : Set (E × A))
    (hexact : ∀ x : E, Set.ncard {q ∈ translations |
      x ∈ Foundations.RauzyTiling.translatedTile (pieces q.2) q.1} = 1)
    (q₁ q₂ : E × A) (hq₁ : q₁ ∈ translations) (hq₂ : q₂ ∈ translations)
    (hne : q₁ ≠ q₂) :
    μ (Foundations.RauzyTiling.translatedTile (pieces q₁.2) q₁.1 ∩
      Foundations.RauzyTiling.translatedTile (pieces q₂.2) q₂.1) = 0 := by
  rw [Set.disjoint_iff_inter_eq_empty.mp
    (Foundations.RauzyTiling.translatedTiles_disjoint_of_exactMultiplicity_one
      pieces translations hexact q₁ q₂ hq₁ hq₂ hne)]
  exact measure_empty

/-! ## 32. Strong coincidence as a null-overlap refinement mechanism

The exact measure-topology computation uses strong coincidence in one very
specific way.  A coincidence witness aligns two central pieces inside two
one-step/refined pieces whose overlap is already Haar-null.  Translation and
inflation do not create positive measure from a null set, so the original
central overlap is null.  The definitions below isolate precisely that
structural implication, independently of how the refinement-nullity theorem is
obtained.
-/

namespace StrongCoincidenceGeometry

open MeasureTheory
open Foundations.WordSubstitution

variable {A E : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace E]

/-- A map reflects nullity if a null image can only have come from a null
source.  In the adelic Rauzy application the maps are the invertible affine
translation/dilation maps attached to a coincidence cylinder. -/
def NullReflecting (μ : Measure E) (f : E → E) : Prop :=
  ∀ s : Set E, μ (f '' s) = 0 → μ s = 0

/-- Nullity pulls back through a null-reflecting affine map whenever the image
is contained in a known null set. -/
theorem null_of_image_subset_null
    (μ : Measure E) {f : E → E} (hf : NullReflecting μ f)
    {s t : Set E} (hst : f '' s ⊆ t) (ht : μ t = 0) :
    μ s = 0 := by
  apply hf s
  exact measure_mono_null hst ht

/-- Geometric content attached to one displayed coincidence witness for two
central Rauzy pieces.  It records the common affine cylinder, the two refined
pieces inside that cylinder, and the already-established nullity of their
overlap.  No search or finite enumeration occurs in this structure. -/
structure AlignedRefinementWitness
    (μ : Measure E) (central : A → Set E) (left right : A) where
  affine : E → E
  leftRefined : Set E
  rightRefined : Set E
  nullReflecting_affine : NullReflecting μ affine
  alignedOverlap : affine '' (central left ∩ central right) ⊆
    leftRefined ∩ rightRefined
  refinedOverlap_null : μ (leftRefined ∩ rightRefined) = 0

omit [Fintype A] [DecidableEq A] in
/-- An aligned refinement witness forces the corresponding pair of central
subtiles to have null overlap. -/
theorem AlignedRefinementWitness.centralOverlap_null
    (μ : Measure E) (central : A → Set E) {left right : A}
    (W : AlignedRefinementWitness μ central left right) :
    μ (central left ∩ central right) = 0 := by
  exact null_of_image_subset_null μ W.nullReflecting_affine
    W.alignedOverlap W.refinedOverlap_null

/-- Geometric refinement data attached directly to ordered letter pairs.
The combinatorial strong-coincidence theorem is kept separate from this
semantic interpretation; no table or serialized witness object is part of the
geometric API. -/
structure CoincidenceRefinementGeometry
    (μ : MeasureTheory.Measure E) (central : A → Set E) where
  aligned : ∀ left right, left ≠ right →
    AlignedRefinementWitness μ central left right

omit [Fintype A] in
/-- Pairwise aligned null refinements force pairwise null central overlap. -/
theorem CoincidenceRefinementGeometry.central_pairwise_null
    (μ : MeasureTheory.Measure E) (central : A → Set E)
    (G : CoincidenceRefinementGeometry μ central) :
    ∀ left right, left ≠ right → μ (central left ∩ central right) = 0 := by
  intro left right hne
  exact (G.aligned left right hne).centralOverlap_null μ central

/-- In a topological Haar-type realization where every nonempty open set has
positive measure, null overlap of two Rauzy pieces rules out interior overlap. -/
theorem interiors_disjoint_of_measure_inter_zero
    [TopologicalSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure]
    {s t : Set E} (h : μ (s ∩ t) = 0) :
    Disjoint (interior s) (interior t) := by
  rw [Set.disjoint_left]
  intro x hxs hxt
  let u : Set E := interior s ∩ interior t
  have hu : u.Nonempty := ⟨x, hxs, hxt⟩
  have huOpen : IsOpen u := isOpen_interior.inter isOpen_interior
  have huSub : u ⊆ s ∩ t :=
    Set.inter_subset_inter interior_subset interior_subset
  have hzero : μ u = 0 := measure_mono_null huSub h
  exact (huOpen.measure_ne_zero μ hu) hzero

/-- Pairwise null refinement geometry gives pairwise disjoint interiors. -/
theorem CoincidenceRefinementGeometry.central_pairwise_disjoint_interiors
    [TopologicalSpace E] [OpensMeasurableSpace E]
    (μ : MeasureTheory.Measure E) [μ.IsOpenPosMeasure]
    (central : A → Set E)
    (G : CoincidenceRefinementGeometry μ central) :
    ∀ left right, left ≠ right →
      Disjoint (interior (central left)) (interior (central right)) := by
  intro left right hne
  exact interiors_disjoint_of_measure_inter_zero μ
    (CoincidenceRefinementGeometry.central_pairwise_null μ central G left right hne)

end StrongCoincidenceGeometry

/-! ## 32A. Measure-theoretic degree-one bridge

The direct Barge--Kwapisz degree argument needs a semantic bridge from
pairwise null overlap to uniqueness of coding almost everywhere.  The finite
logical core is independent of any particular adelic presentation, so it is
kept here in the flat Barge development.  Exact coincidence/refinement data
feeds `pairwise_inter_null`; geometric coverage feeds `hcovered`; no finite
classifier result appears in the conclusion.
-/

namespace DegreeOneMeasure

open MeasureTheory

/-- The finite set of labels whose pieces cover a point. -/
noncomputable def coveringIndices
    {ι X : Type*} (s : Finset ι) (T : ι → Set X) (x : X) : Finset ι := by
  classical
  exact s.filter (fun i => x ∈ T i)

/-- Pointwise multiplicity of a finite labelled cover. -/
noncomputable def pointCoverCount
    {ι X : Type*} (s : Finset ι) (T : ι → Set X) (x : X) : ℕ :=
  (coveringIndices s T x).card

@[simp] theorem mem_coveringIndices_iff
    {ι X : Type*} (s : Finset ι) (T : ι → Set X) (x : X) (i : ι) :
    i ∈ coveringIndices s T x ↔ i ∈ s ∧ x ∈ T i := by
  classical
  simp [coveringIndices]

/-- Coverage plus pointwise uniqueness computes multiplicity exactly one. -/
theorem pointCoverCount_eq_one_of_covered_unique
    {ι X : Type*} (s : Finset ι) (T : ι → Set X) (x : X)
    (hcovered : ∃ i, i ∈ s ∧ x ∈ T i)
    (hunique : ∀ i, i ∈ s → ∀ j, j ∈ s → x ∈ T i → x ∈ T j → i = j) :
    pointCoverCount s T x = 1 := by
  classical
  rcases hcovered with ⟨i, his, hix⟩
  have hset : coveringIndices s T x = {i} := by
    ext j
    rw [mem_coveringIndices_iff]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hjs, hjx⟩
      exact hunique j hjs i his hjx hix
    · intro hji
      subst j
      exact ⟨his, hix⟩
  simp [pointCoverCount, hset]

/-- Finite conjunction of almost-everywhere assertions.  This is the small
filter lemma needed to turn finitely many pairwise-null intersections into one
simultaneous uniqueness statement. -/
theorem ae_forall_finset
    {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (P : ι → X → Prop)
    (h : ∀ i, i ∈ s → ∀ᵐ x ∂μ, P i x) :
    ∀ᵐ x ∂μ, ∀ i, i ∈ s → P i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have haev : ∀ᵐ x ∂μ, P a x := h a (Finset.mem_insert_self a s)
      have htail : ∀ᵐ x ∂μ, ∀ i, i ∈ s → P i x := by
        apply ih
        intro i hi
        exact h i (Finset.mem_insert_of_mem hi)
      filter_upwards [haev, htail] with x hax htx
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hax
      · exact htx i hi

/-- A null pairwise intersection is exactly pairwise non-overlap almost
 everywhere. -/
theorem pairwise_ae_not_mem_both_of_inter_null
    {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : ι → Set X)
    (hnull : ∀ i j, i ≠ j → μ (T i ∩ T j) = 0) :
    ∀ i j, i ≠ j → ∀ᵐ x ∂μ, ¬ (x ∈ T i ∧ x ∈ T j) := by
  intro i j hij
  have hzero : μ (T i ∩ T j) = 0 := hnull i j hij
  simpa [Set.mem_inter_iff] using
    (MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hzero)

/-- For a finite family, pairwise a.e. non-overlap gives simultaneous a.e.
uniqueness of the covering label. -/
theorem ae_unique_cover_of_pairwise_ae_nonoverlap
    {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (T : ι → Set X)
    (hpair : ∀ i, i ∈ s → ∀ j, j ∈ s → i ≠ j →
      ∀ᵐ x ∂μ, ¬ (x ∈ T i ∧ x ∈ T j)) :
    ∀ᵐ x ∂μ,
      ∀ i, i ∈ s → ∀ j, j ∈ s → x ∈ T i → x ∈ T j → i = j := by
  have hgood_i : ∀ i, i ∈ s →
      ∀ᵐ x ∂μ, ∀ j, j ∈ s → i ≠ j → ¬ (x ∈ T i ∧ x ∈ T j) := by
    intro i hi
    apply ae_forall_finset μ s (fun j x => i ≠ j → ¬ (x ∈ T i ∧ x ∈ T j))
    intro j hj
    by_cases hij : i = j
    · filter_upwards [] with x
      intro hne
      exact (hne hij).elim
    · filter_upwards [hpair i hi j hj hij] with x hx
      intro _
      exact hx
  have hgood : ∀ᵐ x ∂μ, ∀ i, i ∈ s →
      ∀ j, j ∈ s → i ≠ j → ¬ (x ∈ T i ∧ x ∈ T j) := by
    apply ae_forall_finset μ s
      (fun i x => ∀ j, j ∈ s → i ≠ j → ¬ (x ∈ T i ∧ x ∈ T j))
    exact hgood_i
  filter_upwards [hgood] with x hx
  intro i hi j hj hxi hxj
  by_contra hij
  exact hx i hi j hj hij ⟨hxi, hxj⟩

/-- Pairwise a.e. non-overlap plus a.e. coverage implies multiplicity one
almost everywhere for a finite labelled family. -/
theorem ae_pointCoverCount_eq_one_of_pairwise_ae_nonoverlap
    {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (T : ι → Set X)
    (hcovered : ∀ᵐ x ∂μ, ∃ i, i ∈ s ∧ x ∈ T i)
    (hpair : ∀ i, i ∈ s → ∀ j, j ∈ s → i ≠ j →
      ∀ᵐ x ∂μ, ¬ (x ∈ T i ∧ x ∈ T j)) :
    ∀ᵐ x ∂μ, pointCoverCount s T x = 1 := by
  have hunique := ae_unique_cover_of_pairwise_ae_nonoverlap μ s T hpair
  filter_upwards [hcovered, hunique] with x hcov huniq
  exact pointCoverCount_eq_one_of_covered_unique s T x hcov huniq

/-- Pairwise null intersections plus a.e. coverage imply multiplicity one a.e.
for a finite labelled family. -/
theorem ae_pointCoverCount_eq_one_of_pairwise_inter_null
    {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (T : ι → Set X)
    (hcovered : ∀ᵐ x ∂μ, ∃ i, i ∈ s ∧ x ∈ T i)
    (hnull : ∀ i, i ∈ s → ∀ j, j ∈ s → i ≠ j →
      μ (T i ∩ T j) = 0) :
    ∀ᵐ x ∂μ, pointCoverCount s T x = 1 := by
  have hpair : ∀ i, i ∈ s → ∀ j, j ∈ s → i ≠ j →
      ∀ᵐ x ∂μ, ¬ (x ∈ T i ∧ x ∈ T j) := by
    intro i hi j hj hij
    simpa [Set.mem_inter_iff] using
      (MeasureTheory.measure_eq_zero_iff_ae_notMem.mp (hnull i hi j hj hij))
  have hunique := ae_unique_cover_of_pairwise_ae_nonoverlap μ s T hpair
  filter_upwards [hcovered, hunique] with x hcov huniq
  exact pointCoverCount_eq_one_of_covered_unique s T x hcov huniq

/-- Cover count for an arbitrary (possibly infinite) labelled family.  Local
finiteness will make the relevant index set finite in the Rauzy application. -/
noncomputable def setCoverCount
    {ι X : Type*} (T : ι → Set X) (x : X) : ℕ :=
  Set.ncard {i | x ∈ T i}

/-- A proof-relevant unique cover computes the arbitrary-family cover count as
one.  No finiteness hypothesis has to be supplied separately: the covering
index set is definitionally a singleton. -/
theorem setCoverCount_eq_one_of_unique_cover
    {ι X : Type*} (T : ι → Set X) (x : X) (i₀ : ι)
    (hx₀ : x ∈ T i₀)
    (hunique : ∀ i, x ∈ T i → i = i₀) :
    setCoverCount T x = 1 := by
  have hset : {i | x ∈ T i} = ({i₀} : Set ι) := by
    ext i
    constructor
    · intro hi
      exact Set.mem_singleton_iff.mpr (hunique i hi)
    · intro hi
      have hii : i = i₀ := Set.mem_singleton_iff.mp hi
      subst i
      exact hx₀
  simp [setCoverCount, hset]

/-- An exclusive region is pointwise degree one for the whole labelled family.
-/
theorem setCoverCount_eq_one_on_exclusive_region
    {ι X : Type*} (T : ι → Set X) (i₀ : ι) (U : Set X)
    (hUsub : U ⊆ T i₀)
    (hUdisj : ∀ i, i ≠ i₀ → Disjoint U (T i)) :
    ∀ x ∈ U, setCoverCount T x = 1 := by
  intro x hxU
  apply setCoverCount_eq_one_of_unique_cover T x i₀ (hUsub hxU)
  intro i hxi
  by_contra hne
  have hd := hUdisj i hne
  exact Set.disjoint_left.mp hd hxU hxi

/-- If a pointwise multiplicity is globally a.e. constant, while on a
positive-measure region it is a.e. one, then the constant is one. -/
theorem constant_ae_degree_eq_one_of_positive_measure_once_covered
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : Set X) (hUpos : μ U ≠ 0)
    (degree : X → ℕ) (d : ℕ)
    (hconst : ∀ᵐ x ∂μ, degree x = d)
    (honce : ∀ᵐ x ∂(μ.restrict U), degree x = 1) :
    d = 1 := by
  have hconstU : ∀ᵐ x ∂(μ.restrict U), degree x = d :=
    MeasureTheory.ae_restrict_of_ae hconst
  have hboth : ∀ᵐ x ∂(μ.restrict U), degree x = d ∧ degree x = 1 := by
    filter_upwards [hconstU, honce] with x hxd hx1
    exact ⟨hxd, hx1⟩
  have hne : (MeasureTheory.ae (μ.restrict U)).NeBot :=
    MeasureTheory.ae_restrict_neBot.mpr hUpos
  rcases (@Filter.Eventually.exists X
      (fun x => degree x = d ∧ degree x = 1)
      (MeasureTheory.ae (μ.restrict U)) hne hboth) with ⟨x, hxd, hx1⟩
  omega

/-- **Pairwise-null positive-region degree-one criterion.**  This is the exact
measure seam needed after strong coincidence has supplied null pair overlaps
and Condition-(F)/covering geometry has supplied a positive covered region. -/
theorem constant_degree_eq_one_of_pairwise_null_on_positive_region
    {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (U : Set X) (hUpos : μ U ≠ 0)
    (s : Finset ι) (T : ι → Set X) (d : ℕ)
    (hconst : ∀ᵐ x ∂μ, pointCoverCount s T x = d)
    (hcoveredU : ∀ᵐ x ∂(μ.restrict U), ∃ i, i ∈ s ∧ x ∈ T i)
    (hnull : ∀ i, i ∈ s → ∀ j, j ∈ s → i ≠ j →
      μ (T i ∩ T j) = 0) :
    d = 1 := by
  have hpairU : ∀ i, i ∈ s → ∀ j, j ∈ s → i ≠ j →
      ∀ᵐ x ∂(μ.restrict U), ¬ (x ∈ T i ∧ x ∈ T j) := by
    intro i hi j hj hij
    have hglobal : ∀ᵐ x ∂μ, ¬ (x ∈ T i ∧ x ∈ T j) := by
      simpa [Set.mem_inter_iff] using
        (MeasureTheory.measure_eq_zero_iff_ae_notMem.mp (hnull i hi j hj hij))
    exact MeasureTheory.ae_restrict_of_ae hglobal
  have honce : ∀ᵐ x ∂(μ.restrict U), pointCoverCount s T x = 1 :=
    ae_pointCoverCount_eq_one_of_pairwise_ae_nonoverlap
      (μ.restrict U) s T hcoveredU hpairU
  exact constant_ae_degree_eq_one_of_positive_measure_once_covered
    μ U hUpos (pointCoverCount s T) d hconst honce

end DegreeOneMeasure

/-! ## 32B. Exclusive inner regions from locally finite closed covers

The geometric Property-(F) route needs more than a unique label at one point:
it needs a genuine neighbourhood on which no competing translate can occur.
For a locally finite closed cover this is purely topological.  The construction
below is the exact semantic content of the ``exclusive inner point'' step: take
the intersection of the complements of every tile which misses the basepoint.
Local finiteness makes that intersection a neighbourhood, while coverage and
uniqueness force it into the distinguished tile.
-/

namespace ExclusiveInnerPoint

open Filter Topology MeasureTheory

/-- The canonical neighbourhood candidate obtained by deleting every closed
member of a cover which does not contain `x`. -/
def exclusiveNeighborhood {ι X : Type*}
    (T : ι → Set X) (x : X) : Set X :=
  ⋂ i, ⋂ (_h : x ∉ T i), (T i)ᶜ

/-- Local finiteness is exactly what makes the canonical exclusive set a
neighbourhood of its basepoint. -/
theorem exclusiveNeighborhood_mem_nhds
    {ι X : Type*} [TopologicalSpace X]
    (T : ι → Set X) (x : X)
    (hloc : LocallyFinite T) (hclosed : ∀ i, IsClosed (T i)) :
    exclusiveNeighborhood T x ∈ 𝓝 x := by
  exact hloc.iInter_compl_mem_nhds hclosed x

/-- If a locally finite family covers the whole space and `i₀` is the unique
member containing `x`, then the canonical exclusive neighbourhood lies inside
`T i₀`.  Thus pointwise exclusivity automatically upgrades to an inner-point
statement. -/
theorem exclusiveNeighborhood_subset_unique_tile
    {ι X : Type*} [TopologicalSpace X]
    (T : ι → Set X) (x : X) (i₀ : ι)
    (hcover : (⋃ i, T i) = Set.univ)
    (hunique : ∀ i, x ∈ T i → i = i₀) :
    exclusiveNeighborhood T x ⊆ T i₀ := by
  intro y hy
  have hycover : y ∈ ⋃ i, T i := by
    rw [hcover]
    exact Set.mem_univ y
  rcases Set.mem_iUnion.mp hycover with ⟨i, hyi⟩
  by_cases hxi : x ∈ T i
  · have hi : i = i₀ := hunique i hxi
    simpa [hi] using hyi
  · have hyiOuter : y ∈ ⋂ (_h : x ∉ T i), (T i)ᶜ :=
      Set.mem_iInter.mp hy i
    have hycomp : y ∈ (T i)ᶜ := Set.mem_iInter.mp hyiOuter hxi
    exact False.elim (hycomp hyi)

/-- **Exclusive point ⇒ exclusive inner point for a locally finite closed
cover.**  The resulting open set is contained in the distinguished tile and
is disjoint from every other tile. -/
theorem exists_open_exclusive_neighborhood
    {ι X : Type*} [TopologicalSpace X]
    (T : ι → Set X) (x : X) (i₀ : ι)
    (hloc : LocallyFinite T) (hclosed : ∀ i, IsClosed (T i))
    (hcover : (⋃ i, T i) = Set.univ)
    (hunique : ∀ i, x ∈ T i → i = i₀) :
    ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ U ⊆ T i₀ ∧
        ∀ i, i ≠ i₀ → Disjoint U (T i) := by
  have hnhds := exclusiveNeighborhood_mem_nhds T x hloc hclosed
  rcases mem_nhds_iff.mp hnhds with ⟨U, hUsub, hUopen, hxU⟩
  have hUtile : U ⊆ T i₀ := fun y hy =>
    exclusiveNeighborhood_subset_unique_tile T x i₀ hcover hunique
      (hUsub hy)
  refine ⟨U, hUopen, hxU, hUtile, ?_⟩
  intro i hne
  rw [Set.disjoint_left]
  intro y hyU hyTi
  have hxi : x ∉ T i := by
    intro hxi
    exact hne (hunique i hxi)
  have hyEN : y ∈ exclusiveNeighborhood T x := hUsub hyU
  have hyOuter : y ∈ ⋂ (_h : x ∉ T i), (T i)ᶜ :=
    Set.mem_iInter.mp hyEN i
  have hyComp : y ∈ (T i)ᶜ := Set.mem_iInter.mp hyOuter hxi
  exact hyComp hyTi

/-- Haar-type open-positive measures turn the exclusive inner neighbourhood
into the positive-measure once-covered region used by the degree-one argument.
-/
theorem exists_positive_measure_exclusive_neighborhood
    {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure]
    (T : ι → Set X) (x : X) (i₀ : ι)
    (hloc : LocallyFinite T) (hclosed : ∀ i, IsClosed (T i))
    (hcover : (⋃ i, T i) = Set.univ)
    (hunique : ∀ i, x ∈ T i → i = i₀) :
    ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ μ U ≠ 0 ∧ U ⊆ T i₀ ∧
        ∀ i, i ≠ i₀ → Disjoint U (T i) := by
  rcases exists_open_exclusive_neighborhood T x i₀ hloc hclosed hcover hunique with
    ⟨U, hUopen, hxU, hUsub, hUdisj⟩
  exact ⟨U, hUopen, hxU, hUopen.measure_ne_zero μ ⟨x, hxU⟩, hUsub, hUdisj⟩

/-- The translated family indexed by the actual labels of a multiple-tiling
block. -/
def translatedFamily
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : Foundations.RauzyTiling.MultipleTilingBlock E) :
    {q : E × M.alphabet // q ∈ M.translations} → Set E :=
  fun q => Foundations.RauzyTiling.translatedTile (M.pieces q.1.2) q.1.1

/-- The compact-set local-finiteness axiom carried by `MultipleTilingBlock`
implies Mathlib's neighbourhood-level `LocallyFinite` predicate in a proper
metric realization.  This is the bridge needed to apply the preceding inner
point theorem directly to Rauzy translation systems. -/
theorem translatedFamily_locallyFinite
    {E : Type*} [Add E] [PseudoMetricSpace E] [ProperSpace E]
    (M : Foundations.RauzyTiling.MultipleTilingBlock E) :
    LocallyFinite (translatedFamily M) := by
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  let S : Set (E × M.alphabet) :=
    {q | q ∈ M.translations ∧
      (Foundations.RauzyTiling.translatedTile (M.pieces q.2) q.1 ∩
        Metric.closedBall x 1).Nonempty}
  have hS : S.Finite := by
    simpa [S] using M.locally_finite (Metric.closedBall x 1)
      (isCompact_closedBall x 1)
  have hpre :
      ((fun q : {q : E × M.alphabet // q ∈ M.translations} => q.1) ⁻¹' S).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn hS
  simpa [S, translatedFamily] using hpre

/-- The translated family of a multiple-tiling block is a genuine cover when
indexed by the subtype of admissible translation labels. -/
theorem translatedFamily_iUnion_eq_univ
    {E : Type*} [Add E] [TopologicalSpace E]
    (M : Foundations.RauzyTiling.MultipleTilingBlock E) :
    (⋃ q : {q : E × M.alphabet // q ∈ M.translations}, translatedFamily M q) =
      Set.univ := by
  ext y
  constructor
  · intro _
    exact Set.mem_univ y
  · intro _
    have hy : y ∈ ⋃ q ∈ M.translations,
        Foundations.RauzyTiling.translatedTile (M.pieces q.2) q.1 := by
      have hy' : y ∈ ⋃ q ∈ M.translations,
          Foundations.RauzyTiling.translateSet (M.pieces q.2) q.1 := by
        rw [← M.covering]
        exact Set.mem_univ y
      simpa [Foundations.RauzyTiling.translatedTile] using hy'
    rcases Set.mem_iUnion.mp hy with ⟨q, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hq, hyq⟩
    exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, hyq⟩

/-- Direct Rauzy-cover form: a unique label at one point produces an open
exclusive region, provided translated tiles are closed. -/
theorem MultipleTilingBlock.exists_open_exclusive_region
    {E : Type*} [Add E] [PseudoMetricSpace E] [ProperSpace E]
    (M : Foundations.RauzyTiling.MultipleTilingBlock E)
    (x : E) (q₀ : {q : E × M.alphabet // q ∈ M.translations})
    (hclosed : ∀ q : {q : E × M.alphabet // q ∈ M.translations},
      IsClosed (translatedFamily M q))
    (hunique : ∀ q : {q : E × M.alphabet // q ∈ M.translations},
      x ∈ translatedFamily M q → q = q₀) :
    ∃ U : Set E,
      IsOpen U ∧ x ∈ U ∧ U ⊆ translatedFamily M q₀ ∧
        ∀ q, q ≠ q₀ → Disjoint U (translatedFamily M q) := by
  exact exists_open_exclusive_neighborhood
    (translatedFamily M) x q₀ (translatedFamily_locallyFinite M) hclosed
    (translatedFamily_iUnion_eq_univ M) hunique

/-- An open exclusive neighborhood puts the point off every tile boundary: it lies in the
interior of its own tile and outside every other (closed) tile.  This discharges the
off-boundary hypothesis of the unique-cover tiling criteria. -/
theorem MultipleTilingBlock.mem_offBoundary_of_open_exclusive
    {E : Type*} [Add E] [PseudoMetricSpace E] [ProperSpace E]
    (M : Foundations.RauzyTiling.MultipleTilingBlock E)
    (x : E) (q₀ : {q : E × M.alphabet // q ∈ M.translations})
    (hclosed : ∀ q : {q : E × M.alphabet // q ∈ M.translations},
      IsClosed (translatedFamily M q))
    (hunique : ∀ q : {q : E × M.alphabet // q ∈ M.translations},
      x ∈ translatedFamily M q → q = q₀) :
    x ∈ Foundations.RauzyTiling.offBoundary M.pieces M.translations := by
  obtain ⟨U, hUopen, hxU, hUsub, hUdisj⟩ :=
    MultipleTilingBlock.exists_open_exclusive_region M x q₀ hclosed hunique
  intro q hq hfront
  by_cases hqq : (⟨q, hq⟩ : {q : E × M.alphabet // q ∈ M.translations}) = q₀
  · -- the own tile: x is in an open subset of it, hence in its interior
    have hint : x ∈ interior (translatedFamily M q₀) :=
      interior_maximal hUsub hUopen hxU
    rw [← hqq] at hint
    exact hfront.2 hint
  · have hx_not : x ∉ translatedFamily M ⟨q, hq⟩ := by
      intro hx
      exact hUdisj ⟨q, hq⟩ hqq |>.le_bot ⟨hxU, hx⟩
    have hclosure : x ∈ closure (translatedFamily M ⟨q, hq⟩) := hfront.1
    rw [(hclosed ⟨q, hq⟩).closure_eq] at hclosure
    exact hx_not hclosure

end ExclusiveInnerPoint


end Foundations.Substitutions.Geometry.MeasureCoincidence
