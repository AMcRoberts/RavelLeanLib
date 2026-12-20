import Implementation.Substitutions.SourceHaarReturnAncestry
import Foundations.Substitutions.Geometry.ModelInflation

/-! Measurable multiplicity events on the UNIFORM completed phase carrier.
These count covering prisms; no identification with a chosen family of
complete tiling sheets, or with original incidence factors, is assumed. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory
open TopologicalSpace
open scoped ENNReal

abbrev SourcePhase (p : SourceData) := (sourceTiling p).CompactModel

noncomputable def sourcePhaseWhole (p : SourceData) : PositiveCompacts (SourcePhase p) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Normalization is fixed: the ENTIRE compact phase carrier has mass one. -/
noncomputable def sourcePhaseHaar (p : SourceData) : Measure (SourcePhase p) :=
  Measure.addHaarMeasure (sourcePhaseWhole p)

instance sourcePhaseHaar_probability (p : SourceData) : IsProbabilityMeasure (sourcePhaseHaar p) := by
  constructor
  exact Measure.addHaarMeasure_self (K₀ := sourcePhaseWhole p)

instance sourcePhaseHaar_haar (p : SourceData) : (sourcePhaseHaar p).IsAddHaarMeasure := by
  unfold sourcePhaseHaar
  infer_instance

noncomputable def sourceCoverCount (p : SourceData) : SourcePhase p → ℕ := (sourceTiling p).cX

def sourceMultiplicityRegion (p : SourceData) (k : ℕ) : Set (SourcePhase p) :=
  {x | sourceCoverCount p x = k}

def sourceMultiplicityAtLeast (p : SourceData) (k : ℕ) : Set (SourcePhase p) :=
  {x | k ≤ sourceCoverCount p x}

theorem sourceMultiplicityAtLeast_closed (p : SourceData) (k : ℕ) :
    IsClosed (sourceMultiplicityAtLeast p k) := (sourceTiling p).isClosed_cX_ge k

theorem sourceMultiplicityRegion_measurable (p : SourceData) (k : ℕ) :
    MeasurableSet (sourceMultiplicityRegion p k) := by
  have he : sourceMultiplicityRegion p k =
      sourceMultiplicityAtLeast p k \ sourceMultiplicityAtLeast p (k+1) := by
    ext x
    change sourceCoverCount p x = k ↔ k ≤ sourceCoverCount p x ∧ ¬k+1 ≤ sourceCoverCount p x
    omega
  rw [he]
  exact (sourceMultiplicityAtLeast_closed p k).measurableSet.diff
    (sourceMultiplicityAtLeast_closed p (k+1)).measurableSet

noncomputable def sourceMultiplicityMass (p : SourceData) (k : ℕ) : ℝ≥0∞ :=
  sourcePhaseHaar p (sourceMultiplicityRegion p k)

noncomputable def sourceExcessMultiplicityMass (p : SourceData) : ℝ≥0∞ :=
  sourcePhaseHaar p (sourceMultiplicityAtLeast p 2)

/-- The multiplicity output is a probability distribution, rather than an
unnormalized list of overlapping window volumes. -/
theorem sourceMultiplicityMass_sum (p : SourceData) :
    (∑' k : ℕ, sourceMultiplicityMass p k) = 1 := by
  have hd : Pairwise (Function.onFun Disjoint (sourceMultiplicityRegion p)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij (hi.symm.trans hj)
  have hc : (⋃ k : ℕ, sourceMultiplicityRegion p k) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨sourceCoverCount p x, rfl⟩
  have he := measure_iUnion hd (sourceMultiplicityRegion_measurable p) (μ := sourcePhaseHaar p)
  rw [hc, measure_univ] at he
  exact he.symm

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
