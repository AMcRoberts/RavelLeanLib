import Foundations.Substitutions.Geometry.PhysicalWordRepointing
import Foundations.Substitutions.Geometry.IntervalTilingEnumeration
import Foundations.Substitutions.Geometry.ModelDeepMeasure

/-! # Physical tilings at good points

At a good ambient point the tile set is an exact partition of the line by legal tiles.  Indexing
it from the tile covering a chosen base position gives a `Configuration` of the substitution read
from the presentation, and forgetting the index gives a point of `PhysicalTiling`.  That point
depends only on the tile set, hence is invariant under return-lattice translation and moves
exactly with the flow. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.PhysicalWordRealization

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling
namespace Presentation
variable {S} (P : S.Presentation)

theorem substIter_eq (k : ℕ) (c : B) : P.substIter k [c] = substituteIterate P.subst k c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [substituteIterate_succ, substituteWord, ← ih]
    rfl

theorem legalWord {w : List B} (h : P.Legal w) : LegalWord P.subst w := by
  obtain ⟨k, c, hk⟩ := h
  exact ⟨k, c, by rwa [← P.substIter_eq]⟩

end Presentation

variable {S} [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)

/-- The exact tiling at a good point, as a labelled interval partition. -/
def goodPartition {y : T × ℝ} (hy : S.Good y) : LabelledIntervalPartition B S.w where
  tiles := S.ambientTileSet y
  length_pos := S.w_pos
  cover := fun x => by
    obtain ⟨r, hr, hx⟩ := (S.good_tiling_and_legal P hdeg hy).1 x
    exact ⟨r, hr, hx.1, hx.2⟩
  disjoint := fun t ht o ho hne => (S.good_tiling_and_legal P hdeg hy).2.1 t ht o ho hne

/-- The tile owning a base position. -/
noncomputable def originAt {y : T × ℝ} (hy : S.Good y) (h : ℝ) :
    (S.goodPartition P hdeg hy).Tile :=
  ⟨((S.goodPartition P hdeg hy).cover h).choose, ((S.goodPartition P hdeg hy).cover h).choose_spec.1⟩

/-- The indexed configuration of a good point, indexed from the tile covering `h`. -/
noncomputable def goodConfig {y : T × ℝ} (hy : S.Good y) (h : ℝ) :
    Configuration P.subst S.w where
  label := (S.goodPartition P hdeg hy).labelAt (S.originAt P hdeg hy h)
  endpoint := (S.goodPartition P hdeg hy).endpointAt (S.originAt P hdeg hy h)
  increasing := (S.goodPartition P hdeg hy).endpointAt_strictMono _
  length_eq := (S.goodPartition P hdeg hy).endpointAt_step _
  covers := (S.goodPartition P hdeg hy).endpointAt_covers _
  legal := fun i n => P.legalWord
    ((S.good_tiling_and_legal P hdeg hy).2.2
      ⟨(S.goodPartition P hdeg hy).endpointAt (S.originAt P hdeg hy h),
        (S.goodPartition P hdeg hy).labelAt (S.originAt P hdeg hy h),
        (S.goodPartition P hdeg hy).endpointAt_step _,
        fun i => ((S.goodPartition P hdeg hy).tileAt (S.originAt P hdeg hy h) i).property⟩ i n)

theorem tileSet_goodConfig {y : T × ℝ} (hy : S.Good y) (h : ℝ) :
    tileSet (S.goodConfig P hdeg hy h) = S.ambientTileSet y := by
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    exact ((S.goodPartition P hdeg hy).tileAt (S.originAt P hdeg hy h) i).property
  · intro hr
    obtain ⟨i, hi⟩ := (S.goodPartition P hdeg hy).tileAt_surjective (S.originAt P hdeg hy h) ⟨r, hr⟩
    exact ⟨i, by
      have := congrArg Subtype.val hi
      exact this⟩

/-- **The physical tiling of a good point.** -/
noncomputable def goodTiling {y : T × ℝ} (hy : S.Good y) : PhysicalTiling P.subst S.w :=
  Quotient.mk _ (S.goodConfig P hdeg hy 0)

theorem goodTiling_eq_mk {y : T × ℝ} (hy : S.Good y) (h : ℝ) :
    S.goodTiling P hdeg hy = Quotient.mk _ (S.goodConfig P hdeg hy h) := by
  apply Quotient.sound
  change tileSet _ = tileSet _
  rw [tileSet_goodConfig, tileSet_goodConfig]

/-- Tile sets determine physical tilings. -/
theorem goodTiling_eq_of_tileSet {y y' : T × ℝ} (hy : S.Good y) (hy' : S.Good y')
    (h : S.ambientTileSet y = S.ambientTileSet y') :
    S.goodTiling P hdeg hy = S.goodTiling P hdeg hy' := by
  apply Quotient.sound
  change tileSet _ = tileSet _
  rw [tileSet_goodConfig, tileSet_goodConfig, h]

theorem goodTiling_add_lattice (q₀ : Q) {y : T × ℝ} (hy : S.Good y)
    (hy' : S.Good (y + S.g q₀)) : S.goodTiling P hdeg hy' = S.goodTiling P hdeg hy :=
  S.goodTiling_eq_of_tileSet P hdeg hy' hy (S.ambientTileSet_add_lattice y q₀)

/-- **Exact flow equivariance.** -/
theorem goodTiling_flow (t : ℝ) {y : T × ℝ} (hy : S.Good y) (hy' : S.Good ((0, t) + y)) :
    S.goodTiling P hdeg hy' = physicalTranslate t (S.goodTiling P hdeg hy) := by
  apply Quotient.sound
  change tileSet _ = tileSet (translate t (S.goodConfig P hdeg hy 0))
  rw [tileSet_goodConfig, tileSet_translate, tileSet_goodConfig, S.ambientTileSet_add_time]

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
