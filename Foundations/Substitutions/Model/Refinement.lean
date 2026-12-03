import Foundations.Substitutions.Geometry.PairedOccurrenceEnumeration
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact occurrence weights and normalized Haar pullback under arbitrary
finite link refinement. Interacting Wilson-face consistency is separate. -/
namespace Foundations.Substitutions.Model

open PairedOccurrenceEnumeration MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Label K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def occurrenceWeights (sys : SubstitutionData Label K) (a : Label) : List K :=
  (sys.word a).map fun b => sys.length b/(sys.beta*sys.length a)

theorem refinement_weight_partition (sys : SubstitutionData Label K) (a : Label)
    (betaPositive : 0<sys.beta) (lengthPositive : 0<sys.length a)
    (lengthEquation : wordLength sys.length (sys.word a)=sys.beta*sys.length a) :
    (occurrenceWeights sys a).sum=1 := by
  have sum (w : List Label) :
      (w.map fun b => sys.length b/(sys.beta*sys.length a)).sum=
        wordLength sys.length w/(sys.beta*sys.length a) := by
    induction w with
    | nil => simp [wordLength]
    | cons b w ih => simp [wordLength,ih,add_div]
  rw [occurrenceWeights,sum,lengthEquation]
  exact div_self (mul_pos betaPositive lengthPositive).ne'

theorem occurrence_weight_positive (sys : SubstitutionData Label K) (a b : Label)
    (betaPositive : 0<sys.beta) (lengthPositive : ∀ c, 0<sys.length c) :
    0<sys.length b/(sys.beta*sys.length a) :=
  div_pos (lengthPositive b) (mul_pos betaPositive (lengthPositive a))

section Haar

universe u
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- Product carrier with its actual product Haar measure and ordered holonomy. -/
structure HaarWordRefinement (G : Type u) [MeasurableSpace G] (μ : Measure G) where
  Carrier : Type u
  measurable : MeasurableSpace Carrier
  measure : @Measure Carrier measurable
  probability : @IsProbabilityMeasure Carrier measurable measure
  holonomy : Carrier → G
  preserving : @MeasurePreserving Carrier G measurable _ holonomy measure μ
  links : ℕ

/-- Product of two independent normalized Haar links has Haar distribution. -/
theorem haar_mul_preserving (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    MeasurePreserving (fun z : G × G => z.1*z.2) (μ.prod μ) μ := by
  exact measurePreserving_snd.comp (measurePreserving_prod_mul μ μ)

noncomputable def haarSingle (μ : Measure G) [IsProbabilityMeasure μ] : HaarWordRefinement G μ where
  Carrier := G
  measurable := inferInstance
  measure := μ
  probability := inferInstance
  holonomy := id
  preserving := MeasurePreserving.id μ
  links := 1

/-- Add one ordered link, preserving the full product measure. -/
noncomputable def haarExtend (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (R : HaarWordRefinement G μ) : HaarWordRefinement G μ := by
  letI : MeasurableSpace R.Carrier := R.measurable
  letI : IsProbabilityMeasure R.measure := R.probability
  have product := (MeasurePreserving.id μ).prod R.preserving
  have composed := (haar_mul_preserving μ).comp product
  exact {
    Carrier := G × R.Carrier
    measurable := inferInstance
    measure := μ.prod R.measure
    probability := inferInstance
    holonomy := fun z => z.1*R.holonomy z.2
    preserving := by simpa [Function.comp_def,Prod.map_apply] using composed
    links := R.links+1 }

noncomputable def haarTower (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (n : ℕ) : HaarWordRefinement G μ := (haarExtend μ)^[n] (haarSingle μ)

theorem haarTower_links (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (n : ℕ) : (haarTower μ n).links=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [haarTower,Function.iterate_succ_apply']
      change (haarTower μ n).links+1=n+1+1
      rw [ih]

noncomputable def haarRefinementPullback (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (R : HaarWordRefinement G μ) :
    letI := R.measurable
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 R.measure := by
  letI := R.measurable
  exact Lp.compMeasurePreservingₗᵢ ℂ R.holonomy R.preserving

theorem haar_pullback_isometry (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (R : HaarWordRefinement G μ) :
    letI := R.measurable
    ∀ f g : Lp ℂ 2 μ,
      inner ℂ (haarRefinementPullback μ R f) (haarRefinementPullback μ R g)=inner ℂ f g := by
  letI := R.measurable
  intro f g
  exact (haarRefinementPullback μ R).inner_map_map f g

/-- Refining one selected link while carrying any independent environment
is itself measure preserving, so these binary refinements compose. -/
theorem haar_refine_with_environment {X : Type*} [MeasurableSpace X]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ν : Measure X) [SFinite ν] :
    MeasurePreserving (fun z : (G × G) × X => (z.1.1*z.1.2,z.2))
      ((μ.prod μ).prod ν) (μ.prod ν) := by
  exact (haar_mul_preserving μ).prod (MeasurePreserving.id ν)

end Haar
end Foundations.Substitutions.Model
