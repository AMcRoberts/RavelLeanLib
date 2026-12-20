import Implementation.Substitutions.SourceOverlapHilbert
import Implementation.Substitutions.SourceHaarReturnAncestry
import Foundations.Substitutions.Dynamics.ProbabilityCarrierReconstruction
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Probability-first reconstruction on actual source events

Actual return-admissible source tubes supply positive finite event states.
Their canonical normalized indicator rays have nonnegative real amplitudes.
A symmetry of their transition probabilities therefore reconstructs a linear
carrier via Gram relations, rather than assuming a linear operator first.

This does not assume that an NC sheet action is such a symmetry, or that
unlabelled event rays faithfully distinguish all ordered source histories.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory Foundations.Substitutions
open Foundations.Substitutions.Dynamics.ProbabilityCarrierReconstruction
open scoped ENNReal InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

structure SourcePositiveEvent (p : SourceData) (μ : Measure (PT p)) where
  carrier : Set (PT p × ℝ)
  measurable : MeasurableSet carrier
  finiteMass : (μ.prod (volume : Measure ℝ)) carrier ≠ ∞
  positiveMass : 0 < (μ.prod (volume : Measure ℝ)).real carrier

/-- Keep the ACTUAL position of the overlap inside its plus tile. Rebasing
each history independently to (0,m) preserves mass but can change cross-state
Gram entries, so it is not used to define the operational state. -/
def sourcePhysicalOverlapCell (p : SourceData) (s : SourcePairReturn.State p) : Set ℝ :=
  Set.Ioo 0 (p.perronData.omega_dual s.plus) ∩
    Set.Ioo (p.expanding.value s.displacement)
      (p.expanding.value s.displacement+p.perronData.omega_dual s.minus)

theorem sourcePhysicalOverlapCell_measure (p : SourceData) (s : SourcePairReturn.State p) :
    volume (sourcePhysicalOverlapCell p s) = ENNReal.ofReal (SourcePairReturn.overlapMass p s) := by
  rw [sourcePhysicalOverlapCell,Set.Ioo_inter_Ioo,Real.volume_Ioo]
  simp [SourcePairReturn.overlapMass,SourcePairReturn.intervalGeometry,SourcePairReturn.intervalState,
    PairedOccurrenceEnumeration.stateMass,PairedOccurrenceEnumeration.intervalOverlap]

def sourceSeedPositiveEvent (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s : SourcePairReturn.SeedWitness p) (overlap : SourcePairReturn.Overlap s.state) :
    SourcePositiveEvent p μ := by
  let U := SourcePairReturn.occurrenceWindow p s.depth s.ancestor s.plus
  let A := U ×ˢ sourcePhysicalOverlapCell p s.state
  have hm : MeasurableSet A :=
    (SourcePairReturn.occurrenceWindow_isCompact p s.depth s.ancestor s.plus).isClosed.measurableSet.prod
      (measurableSet_Ioo.inter measurableSet_Ioo)
  have hf : (μ.prod (volume : Measure ℝ)) A ≠ ∞ := by
    rw [Measure.prod_prod,sourcePhysicalOverlapCell_measure]
    exact ENNReal.mul_ne_top
      (SourcePairReturn.occurrenceWindow_isCompact p s.depth s.ancestor s.plus).measure_lt_top.ne
      ENNReal.ofReal_ne_top
  have hU : 0 < μ U := by
    rw [SourcePairReturn.occurrenceWindow_measure]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (lt_trans zero_lt_one p.domain.one_lt))) _,
      SourcePairReturn.source_tile_haar_positive p μ primitive s.ancestor⟩
  have hp : 0 < (μ.prod (volume : Measure ℝ)) A := by
    rw [Measure.prod_prod,sourcePhysicalOverlapCell_measure]
    exact ENNReal.mul_pos_iff.mpr ⟨hU,ENNReal.ofReal_pos.mpr
      (SourcePairReturn.overlapMass_positive p s.state overlap)⟩
  exact ⟨A,hm,hf,ENNReal.toReal_pos hp.ne' hf⟩

theorem sourceSeedPositiveEvent_subset (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s : SourcePairReturn.SeedWitness p) (overlap : SourcePairReturn.Overlap s.state) :
    (sourceSeedPositiveEvent p μ primitive s overlap).carrier ⊆
      SourcePairReturn.phaseWindow p s.state s.globalReturn ×ˢ sourcePhysicalOverlapCell p s.state := by
  change SourcePairReturn.occurrenceWindow p s.depth s.ancestor s.plus ×ˢ _ ⊆ _ ×ˢ _
  exact Set.prod_mono (SourcePairReturn.seed_ancestral_window_subset p s) Set.Subset.rfl

theorem sourceSeedPositiveEvent_measure (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s : SourcePairReturn.SeedWitness p) (overlap : SourcePairReturn.Overlap s.state) :
    (μ.prod (volume : Measure ℝ)) (sourceSeedPositiveEvent p μ primitive s overlap).carrier =
      (ENNReal.ofReal p.domain.β⁻¹)^s.depth * μ (ptile p s.ancestor) *
        ENNReal.ofReal (SourcePairReturn.overlapMass p s.state) := by
  change (μ.prod (volume : Measure ℝ))
    (SourcePairReturn.occurrenceWindow p s.depth s.ancestor s.plus ×ˢ sourcePhysicalOverlapCell p s.state) = _
  rw [Measure.prod_prod,sourcePhysicalOverlapCell_measure,SourcePairReturn.occurrenceWindow_measure]

def SourcePositiveEvent.vector {p : SourceData} {μ : Measure (PT p)} (e : SourcePositiveEvent p μ) :
    SourceOverlapHilbert p μ := sourceEventVector p μ e.carrier e.measurable e.finiteMass

theorem SourcePositiveEvent.vector_norm_positive {p : SourceData} {μ : Measure (PT p)}
    (e : SourcePositiveEvent p μ) : 0 < ‖e.vector‖ := by
  have he := sourceEventVector_norm_sq p μ e.carrier e.measurable e.finiteMass
  have hp := e.positiveMass
  change ‖e.vector‖^2 = _ at he
  nlinarith [norm_nonneg e.vector]

def SourcePositiveEvent.ray {p : SourceData} {μ : Measure (PT p)} (e : SourcePositiveEvent p μ) :
    SourceOverlapHilbert p μ := (‖e.vector‖ : ℂ)⁻¹ • e.vector

theorem SourcePositiveEvent.ray_unit {p : SourceData} {μ : Measure (PT p)}
    (e : SourcePositiveEvent p μ) : ‖e.ray‖ = 1 := by
  rw [SourcePositiveEvent.ray,norm_smul,norm_inv]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact inv_mul_cancel₀ e.vector_norm_positive.ne'

theorem SourcePositiveEvent.ray_inner {p : SourceData} {μ : Measure (PT p)}
    (e f : SourcePositiveEvent p μ) :
    inner ℂ e.ray f.ray =
      ((‖e.vector‖⁻¹ * ‖f.vector‖⁻¹ * (μ.prod (volume : Measure ℝ)).real (e.carrier ∩ f.carrier) : ℝ) : ℂ) := by
  rw [SourcePositiveEvent.ray,SourcePositiveEvent.ray,inner_smul_left,inner_smul_right]
  change star ((‖e.vector‖ : ℂ)⁻¹) *
    ((‖f.vector‖ : ℂ)⁻¹ * inner ℂ (sourceEventVector p μ e.carrier e.measurable e.finiteMass)
      (sourceEventVector p μ f.carrier f.measurable f.finiteMass)) = _
  rw [sourceEventVector_inner]
  simp [mul_assoc]

theorem SourcePositiveEvent.ray_positive_amplitude {p : SourceData} {μ : Measure (PT p)}
    (e f : SourcePositiveEvent p μ) :
    ∃ a : ℝ, 0 ≤ a ∧ inner ℂ e.ray f.ray = (a : ℂ) := by
  refine ⟨‖e.vector‖⁻¹ * ‖f.vector‖⁻¹ *
    (μ.prod (volume : Measure ℝ)).real (e.carrier ∩ f.carrier),?_,e.ray_inner f⟩
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (inv_nonneg.mpr (norm_nonneg _))) measureReal_nonneg

theorem SourcePositiveEvent.ray_orthogonal_of_disjoint {p : SourceData} {μ : Measure (PT p)}
    (e f : SourcePositiveEvent p μ) (disjoint : Disjoint e.carrier f.carrier) :
    inner ℂ e.ray f.ray = 0 := by
  rw [e.ray_inner f,Set.disjoint_iff_inter_eq_empty.mp disjoint]
  simp

theorem sourceSeedPositiveEvents_disjoint_of_cells (p : SourceData) (μ : Measure (PT p))
    [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s t : SourcePairReturn.SeedWitness p)
    (hs : SourcePairReturn.Overlap s.state) (ht : SourcePairReturn.Overlap t.state)
    (disjoint : Disjoint (sourcePhysicalOverlapCell p s.state) (sourcePhysicalOverlapCell p t.state)) :
    Disjoint (sourceSeedPositiveEvent p μ primitive s hs).carrier
      (sourceSeedPositiveEvent p μ primitive t ht).carrier := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  exact Set.disjoint_left.mp disjoint hz.2 hz'.2

/-- Actual source event probabilities force a relation-compatible linear
realization on ALL finite amplitudes over the indexed family. I may itself
be the infinite set of ordered words/histories. No letter projection occurs. -/
def sourceReconstructFromProbabilities {p : SourceData} {μ : Measure (PT p)} {I : Type*}
    (events images : I → SourcePositiveEvent p μ)
    (probability : ∀ i j, rayProbability (events i).ray (events j).ray =
      rayProbability (images i).ray (images j).ray) :
    Carrier (fun i => (events i).ray) ≃ₗ[ℂ] Carrier (fun i => (images i).ray) :=
  reconstructedFromUnitRayProbabilities _ _ (fun i => (events i).ray_unit)
    (fun i => (images i).ray_unit)
    (fun i j => (events i).ray_positive_amplitude (events j))
    (fun i j => (images i).ray_positive_amplitude (images j)) probability

/-- Original source label and exact GLOBAL return are separate operational
sectors. They are existing source data, not extra invented sheet copies. -/
abbrev SourceHistorySector (p : SourceData) := Fin p.N × (Fin p.rel.length → ℚ)

abbrev SourceHistoryProbabilitySpace (p : SourceData) (μ : Measure (PT p)) :=
  lp (fun _ : SourceHistorySector p => SourceOverlapHilbert p μ) 2

def sourceHistoryRay (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s : SourcePairReturn.SeedWitness p) (overlap : SourcePairReturn.Overlap s.state) :
    SourceHistoryProbabilitySpace p μ :=
  lp.single 2 (s.plus.label,s.globalReturn) (sourceSeedPositiveEvent p μ primitive s overlap).ray

theorem sourceHistoryRay_unit (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s : SourcePairReturn.SeedWitness p) (overlap : SourcePairReturn.Overlap s.state) :
    ‖sourceHistoryRay p μ primitive s overlap‖ = 1 := by
  rw [sourceHistoryRay,lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact SourcePositiveEvent.ray_unit _

theorem sourceHistoryRay_inner (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s t : SourcePairReturn.SeedWitness p)
    (hs : SourcePairReturn.Overlap s.state) (ht : SourcePairReturn.Overlap t.state) :
    inner ℂ (sourceHistoryRay p μ primitive s hs) (sourceHistoryRay p μ primitive t ht) =
      if (s.plus.label,s.globalReturn) = (t.plus.label,t.globalReturn) then
        inner ℂ (sourceSeedPositiveEvent p μ primitive s hs).ray
          (sourceSeedPositiveEvent p μ primitive t ht).ray else 0 := by
  by_cases same : (s.plus.label,s.globalReturn) = (t.plus.label,t.globalReturn) <;>
    simp [sourceHistoryRay,lp.inner_single_left,lp.coeFn_single,same]

theorem sourceHistoryRay_positive_amplitude (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s t : SourcePairReturn.SeedWitness p)
    (hs : SourcePairReturn.Overlap s.state) (ht : SourcePairReturn.Overlap t.state) :
    ∃ a : ℝ, 0 ≤ a ∧ inner ℂ (sourceHistoryRay p μ primitive s hs)
      (sourceHistoryRay p μ primitive t ht) = (a : ℂ) := by
  rw [sourceHistoryRay_inner]
  split_ifs
  · exact (sourceSeedPositiveEvent p μ primitive s hs).ray_positive_amplitude
      (sourceSeedPositiveEvent p μ primitive t ht)
  · refine ⟨0,le_rfl,?_⟩
    rfl

theorem sourceHistoryRay_orthogonal_of_cells (p : SourceData) (μ : Measure (PT p))
    [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (s t : SourcePairReturn.SeedWitness p)
    (hs : SourcePairReturn.Overlap s.state) (ht : SourcePairReturn.Overlap t.state)
    (disjoint : Disjoint (sourcePhysicalOverlapCell p s.state) (sourcePhysicalOverlapCell p t.state)) :
    inner ℂ (sourceHistoryRay p μ primitive s hs) (sourceHistoryRay p μ primitive t ht) = 0 := by
  rw [sourceHistoryRay_inner]
  split_ifs
  · exact SourcePositiveEvent.ray_orthogonal_of_disjoint _ _
      (sourceSeedPositiveEvents_disjoint_of_cells p μ primitive s t hs ht disjoint)
  · rfl

/-- Native reconstruction theorem on actual ordered source histories, with
their original labels, ancestral cylinders and GLOBAL returns retained.
The probability-preserving state action is the hypothesis to establish for
an NC symmetry; no linear state operator is supplied or assumed here. -/
def sourceHistoryProbabilityReconstruction (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    {I : Type*} (history image : I → SourcePairReturn.SeedWitness p)
    (valid : ∀ i, SourcePairReturn.Overlap (history i).state)
    (imageValid : ∀ i, SourcePairReturn.Overlap (image i).state)
    (probability : ∀ i j,
      rayProbability (sourceHistoryRay p μ primitive (history i) (valid i))
        (sourceHistoryRay p μ primitive (history j) (valid j)) =
      rayProbability (sourceHistoryRay p μ primitive (image i) (imageValid i))
        (sourceHistoryRay p μ primitive (image j) (imageValid j))) :
    Carrier (fun i => sourceHistoryRay p μ primitive (history i) (valid i)) ≃ₗ[ℂ]
      Carrier (fun i => sourceHistoryRay p μ primitive (image i) (imageValid i)) :=
  reconstructedFromUnitRayProbabilities _ _
    (fun i => sourceHistoryRay_unit p μ primitive _ _)
    (fun i => sourceHistoryRay_unit p μ primitive _ _)
    (fun i j => sourceHistoryRay_positive_amplitude p μ primitive _ _ _ _)
    (fun i j => sourceHistoryRay_positive_amplitude p μ primitive _ _ _ _) probability

end
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
