import Foundations.Substitutions.Geometry.ModelDeepMeasure

/-! # Sources mapping onto the compact model

The folded measure of a fundamental domain is a Haar measure on the compact model.  Consequently,
for any compact group `X` with a Haar-type (left-invariant, finite) measure and a continuous
surjective homomorphism `ρ : X → CompactModel`, almost every point of `X` is sent to a *good* point
(regular and deep): there the tiles partition the line exactly and every finite run is legal.

The realization `x ↦ compactTileSet (ρ x)` intertwines the flows exactly (no exceptional set) as
soon as `ρ` intertwines them.  The source `X` is the input: for a Pisot relation it is the companion
solenoid, whose map onto the compact model is built from carries (separate file). -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations.FiniteAdelicCarrier.Executable

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  (μ : Measure T) [μ.IsAddHaarMeasure]

/-- Goodness on the compact model. -/
def GoodModel : S.CompactModel → Prop :=
  Quotient.lift S.Good (by
    intro x y hxy
    have h : -x + y ∈ S.returnLattice := QuotientAddGroup.leftRel_apply.mp hxy
    obtain ⟨q, hq⟩ := h
    have hy : y = x + S.g q := by rw [hq]; abel
    rw [hy]; exact propext (S.good_add_lattice x q).symm)

theorem goodModel_mk (y : T × ℝ) : S.GoodModel (QuotientAddGroup.mk y) ↔ S.Good y := Iff.rfl

theorem goodModel_flow (t : ℝ) (x : S.CompactModel) :
    S.GoodModel (S.modelFlow.act t x) ↔ S.GoodModel x := by
  induction x using QuotientAddGroup.induction_on with
  | H y => exact S.good_add_time y t

/-- A set of the compact model whose preimage is null has folded measure zero. -/
theorem foldedMeasure_null_of_preimage_null (F : Set (T × ℝ)) {A : Set S.CompactModel}
    (hA : (μ.prod volume) (QuotientAddGroup.mk ⁻¹' A) = 0) : S.foldedMeasure μ F A = 0 := by
  set ν : Measure (T × ℝ) := μ.prod (volume : Measure ℝ)
  set N := toMeasurable ν (QuotientAddGroup.mk ⁻¹' A)
  have hN0 : ν N = 0 := by rw [measure_toMeasurable]; exact hA
  -- saturate the measurable null superset
  set N' : Set (T × ℝ) := ⋃ q : Q, (fun x => x + S.g q) ⁻¹' N
  have hN'm : MeasurableSet N' :=
    MeasurableSet.iUnion fun q => (measurableSet_toMeasurable _ _).preimage (measurable_add_const _)
  have hN'0 : ν N' = 0 :=
    measure_iUnion_null fun q => by rw [measure_preimage_add_right]; exact hN0
  have hsat : ∀ x (q : Q), x + S.g q ∈ N' ↔ x ∈ N' := by
    intro x q
    simp only [N', Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨q', h⟩; exact ⟨q + q', by rw [map_add, ← add_assoc]; exact h⟩
    · rintro ⟨q', h⟩; exact ⟨q' - q, by rw [map_sub, add_assoc, add_sub_cancel]; exact h⟩
  have hpre : QuotientAddGroup.mk ⁻¹' (QuotientAddGroup.mk '' N' : Set S.CompactModel) = N' :=
    S.preimage_image_mk_of_saturated hsat
  have hsub : A ⊆ QuotientAddGroup.mk '' N' := by
    intro ω hω
    induction ω using QuotientAddGroup.induction_on with
    | H y =>
      refine ⟨y, Set.mem_iUnion.2 ⟨0, ?_⟩, rfl⟩
      simp only [Set.mem_preimage, map_zero, add_zero]
      exact subset_toMeasurable _ _ hω
  have hBm : MeasurableSet (QuotientAddGroup.mk '' N' : Set S.CompactModel) := by
    rw [measurableSet_quotient]
    change MeasurableSet (QuotientAddGroup.mk ⁻¹' (QuotientAddGroup.mk '' N' : Set S.CompactModel))
    rw [hpre]; exact hN'm
  refine measure_mono_null hsub ?_
  rw [foldedMeasure, Measure.map_apply measurable_quotient_mk'' hBm,
    Measure.restrict_apply (measurable_quotient_mk'' hBm)]
  change ν (QuotientAddGroup.mk ⁻¹' (QuotientAddGroup.mk '' N') ∩ F) = 0
  rw [hpre]
  exact measure_mono_null Set.inter_subset_left hN'0

/-- Almost every point of the compact model (for the folded measure) is good. -/
theorem ae_goodModel (F : Set (T × ℝ)) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) :
    ∀ᵐ ω ∂ S.foldedMeasure μ F, S.GoodModel ω := by
  rw [ae_iff]
  apply S.foldedMeasure_null_of_preimage_null μ F
  have : (QuotientAddGroup.mk ⁻¹' {ω : S.CompactModel | ¬ S.GoodModel ω}) = {y | ¬ S.Good y} := rfl
  rw [this]
  exact S.good_compl_null μ hdeg hinter

/-- The folded measure of a fundamental domain inside a compact set is a Haar measure. -/
theorem foldedMeasure_isAddHaarMeasure {F : Set (T × ℝ)} (hFm : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    {K : Set (T × ℝ)} (hK : IsCompact K) (hFK : F ⊆ K) :
    (S.foldedMeasure μ F).IsAddHaarMeasure := by
  set ν : Measure (T × ℝ) := μ.prod (volume : Measure ℝ)
  haveI := S.foldedMeasure_isAddLeftInvariant μ F hFm huniq
  have hfin : S.foldedMeasure μ F Set.univ < ⊤ := by
    rw [foldedMeasure, Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt (measure_mono hFK) hK.measure_lt_top
  haveI : IsFiniteMeasure (S.foldedMeasure μ F) := ⟨hfin⟩
  haveI : (S.foldedMeasure μ F).IsOpenPosMeasure := by
    refine ⟨fun U hU hne => ?_⟩
    intro h0
    have hpreU : IsOpen (QuotientAddGroup.mk ⁻¹' U : Set (T × ℝ)) := hU.preimage continuous_quotient_mk'
    have hneU : (QuotientAddGroup.mk ⁻¹' U : Set (T × ℝ)).Nonempty := by
      obtain ⟨ω, hω⟩ := hne
      induction ω using QuotientAddGroup.induction_on with
      | H y => exact ⟨y, hω⟩
    have hpos : ν (QuotientAddGroup.mk ⁻¹' U) ≠ 0 := (hpreU.measure_ne_zero ν hneU)
    apply hpos
    -- the preimage is covered by lattice translates of its fundamental-domain part
    have hFU : ν (F ∩ QuotientAddGroup.mk ⁻¹' U) = 0 := by
      rw [foldedMeasure, Measure.map_apply measurable_quotient_mk'' hU.measurableSet,
        Measure.restrict_apply (measurable_quotient_mk'' hU.measurableSet)] at h0
      rw [Set.inter_comm]; exact h0
    have hcov : (QuotientAddGroup.mk ⁻¹' U : Set (T × ℝ)) ⊆
        ⋃ g : S.returnLattice, (fun x => x + -(g : T × ℝ)) '' (F ∩ QuotientAddGroup.mk ⁻¹' U) := by
      intro y hy
      obtain ⟨g, hg, -⟩ := huniq y
      refine Set.mem_iUnion.2 ⟨g, (g : T × ℝ) + y, ⟨hg, ?_⟩, by abel⟩
      have : (QuotientAddGroup.mk ((g : T × ℝ) + y) : S.CompactModel) = QuotientAddGroup.mk y := by
        apply QuotientAddGroup.eq.mpr
        have : -((g : T × ℝ) + y) + y = -(g : T × ℝ) := by abel
        rw [this]; exact S.returnLattice.neg_mem g.property
      simp only [Set.mem_preimage, this]; exact hy
    refine measure_mono_null hcov (measure_iUnion_null fun g => ?_)
    rw [Set.image_add_right, measure_preimage_add_right]
    exact hFU
  exact { }

/-- **Sources.**  For a compact group `X` with a finite left-invariant measure and a continuous
surjective homomorphism onto the compact model, almost every point maps to a good point. -/
theorem ae_good_of_source {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X] (μX : Measure X)
    [IsFiniteMeasure μX] [μX.IsAddLeftInvariant] (ρ : X →+ S.CompactModel) (hρc : Continuous ρ)
    (hρs : Function.Surjective ρ) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) :
    ∀ᵐ x ∂μX, S.GoodModel (ρ x) := by
  obtain ⟨F, hFm, huniq, K, hK, hFK⟩ := S.exists_fundamentalDomain_returnLattice
  haveI := S.foldedMeasure_isAddHaarMeasure μ hFm huniq hK hFK
  -- the pushforward is invariant, hence absolutely continuous to the Haar measure
  haveI hinv : (μX.map ρ).IsAddLeftInvariant := by
    refine ⟨fun ω => ?_⟩
    obtain ⟨x0, rfl⟩ := hρs ω
    rw [Measure.map_map (measurable_const_add _) hρc.measurable]
    have : (fun y => ρ x0 + y) ∘ ρ = ρ ∘ (fun x => x0 + x) := by funext x; simp [map_add]
    rw [this, ← Measure.map_map hρc.measurable (measurable_const_add _), map_add_left_eq_self]
  have hac : μX.map ρ ≪ S.foldedMeasure μ F := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  exact ae_of_ae_map hρc.measurable.aemeasurable (hac.ae_le (S.ae_goodModel μ F hdeg hinter))

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
