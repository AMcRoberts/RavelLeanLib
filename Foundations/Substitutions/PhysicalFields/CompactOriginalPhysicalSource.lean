import Mathlib
import Foundations.Substitutions.PhysicalFields.OriginalPhysicalPartition
import Foundations.Substitutions.PhysicalFields.OriginalLegalWordExistence
import Foundations.Substitutions.Geometry.CanonicalPhysicalEncoding
import Foundations.Substitutions.Geometry.HistoryPhysicalMeasurability

/-! A compact ORIGINAL physical tiling source, without a supplied cut-and-
project model, cofinal history or degree-one realization. The existing
physical quotient identifies exactly equal actual labelled tile sets. -/
namespace CompactOriginalPhysicalSource
open Foundations Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open OriginalLegalWordSpace OriginalLegalSourceInterface OriginalLegalWordExistence
open OriginalPhysicalPartition ActualSubstitutionTileBijection
open scoped Topology BigOperators
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]
  [TopologicalSpace A] [DiscreteTopology A]

def physicalPartition (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a) :
    PhysicalTiling sigma ell → LabelledIntervalPartition A ell :=
  Quotient.lift (partition hell) (fun C D h => partition_ext _ _ h)

theorem physicalPartition_injective (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a) :
    Function.Injective (physicalPartition sigma ell hell) := by
  intro T S h
  induction T using Quotient.inductionOn with
  | h C =>
    induction S using Quotient.inductionOn with
    | h D =>
      apply Quotient.sound
      exact congrArg LabelledIntervalPartition.tiles h

/-- Physical time s moves starts by -s, exactly as the Cauchy profiles. -/
def physicalFlow (sigma : A → List A) (ell : A → ℝ) : RealFlow (PhysicalTiling sigma ell) where
  act s := physicalTranslate (-s)
  zero_act T := by
    induction T using Quotient.inductionOn with
    | h C =>
      apply congrArg (Quotient.mk _)
      apply Configuration.ext <;> funext i <;> simp [PhysicalWordRealization.translate]
  add_act s t T := by
    induction T using Quotient.inductionOn with
    | h C =>
      apply congrArg (Quotient.mk _)
      apply Configuration.ext <;> funext i <;> simp [PhysicalWordRealization.translate] <;> ring

theorem physical_flow_tiles (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a)
    (s : ℝ) (T : PhysicalTiling sigma ell) (x : ℝ) (a : A) :
    (x,a) ∈ (physicalPartition sigma ell hell ((physicalFlow sigma ell).act s T)).tiles ↔
      (x+s,a) ∈ (physicalPartition sigma ell hell T).tiles := by
  induction T using Quotient.inductionOn with
  | h C => exact partition_translate_neg hell C s x a

def actualPhysical (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a)
    (u : Space sigma) (origin : ℝ) : PhysicalTiling sigma ell :=
  realizePhysical sigma ell hell (toWord sigma u) origin

/-- Continuity is proved from literal finite-sum endpoints. The imported
endpoint lemma does not require a history to exist. -/
theorem actualPhysical_continuous (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a) :
    Continuous (fun p : Space sigma×ℝ => actualPhysical sigma ell hell p.1 p.2) := by
  apply continuous_quot_mk.comp
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Space sigma×ℝ => (p.1.val,fun i => endpoint ell p.1.val p.2 i))
  have decoded : Continuous (fun p : Space sigma×ℝ => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have src : Continuous (fun p : Space sigma×ℝ => (p.1.val,p.2)) := decoded.prodMk continuous_snd
  exact decoded.prodMk (continuous_pi (fun i => (continuous_endpoint ell i).comp src))

theorem configuration_translate_continuous (sigma : A → List A) (ell : A → ℝ) (s : ℝ) :
    Continuous (PhysicalWordRealization.translate s : Configuration sigma ell → Configuration sigma ell) := by
  have hc : Continuous (fun C : Configuration sigma ell => (C.label,C.endpoint)) := continuous_induced_dom
  apply continuous_induced_rng.mpr
  change Continuous (fun C : Configuration sigma ell => (C.label,fun i => C.endpoint i+s))
  exact (continuous_fst.comp hc).prodMk (continuous_pi (fun i =>
    ((continuous_apply i).comp (continuous_snd.comp hc)).add continuous_const))

theorem physicalFlow_continuous (sigma : A → List A) (ell : A → ℝ) (s : ℝ) :
    Continuous ((physicalFlow sigma ell).act s) := by
  change Continuous (physicalTranslate (σ := sigma) (length := ell) (-s))
  unfold physicalTranslate
  apply Continuous.quotient_lift
  exact continuous_quotient_mk'.comp (configuration_translate_continuous sigma ell (-s))

theorem physicalFlow_orbit_continuous (sigma : A → List A) (ell : A → ℝ)
    (T : PhysicalTiling sigma ell) : Continuous (fun s : ℝ => (physicalFlow sigma ell).act s T) := by
  induction T using Quotient.inductionOn with
  | h C =>
    apply continuous_quot_mk.comp
    apply continuous_induced_rng.mpr
    change Continuous (fun s : ℝ => (C.label,fun i => C.endpoint i-s))
    exact continuous_const.prodMk (continuous_pi (fun i => continuous_const.sub continuous_id))

theorem physicalFlow_measurable (sigma : A → List A) (ell : A → ℝ) (s : ℝ) :
    Measurable ((physicalFlow sigma ell).act s) := (physicalFlow_continuous sigma ell s).measurable

/-- Every physical tiling has a representative with bounded origin.
Canonical ownership and reindexing supply it; no mark is retained as an
extra physical coordinate. -/
theorem bounded_realization_surjective (sigma : A → List A) (ell : A → ℝ)
    (hell : ∀ a, 0 < ell a) (L : ℝ) (hmax : ∀ a, ell a ≤ L) :
    Function.Surjective (fun p : Space sigma×Set.Icc (-L) 0 =>
      actualPhysical sigma ell hell p.1 p.2.val) := by
  intro T
  induction T using Quotient.inductionOn with
  | h C =>
    let D := canonicalize C
    let w : LegalBiInfiniteWord sigma := ⟨D.val.label,D.val.legal⟩
    let u : Space sigma := fromWord sigma w
    let origin : ℝ := D.val.endpoint 0
    have ho : origin ∈ Set.Icc (-L) 0 := by
      have hleft := D.property.1
      have hright := D.property.2
      rw [D.val.length_eq] at hright
      have hm := hmax (D.val.label 0)
      constructor <;> dsimp [origin] <;> linarith
    refine ⟨(u,⟨origin,ho⟩),?_⟩
    have hc : physicalConfiguration sigma ell hell u origin=D.val := by
      apply Configuration.ext
      · rfl
      · exact (endpoints_unique D.val.label ell origin D.val.endpoint rfl D.val.length_eq).symm
    change (Quotient.mk _ (physicalConfiguration sigma ell hell u origin) : PhysicalTiling sigma ell)=Quotient.mk _ C
    rw [hc]
    exact canonicalize_same_physical C

/-- Compactness is DERIVED for the whole original physical tiling space,
not supplied by an auxiliary pure-point compact model. -/
theorem physical_source_compact (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a) :
    CompactSpace (PhysicalTiling sigma ell) := by
  classical
  let L : ℝ := ∑ a : A, ell a
  have hmax (a : A) : ell a ≤ L :=
    Finset.single_le_sum (fun b _ => (hell b).le) (Finset.mem_univ a)
  let D := Space sigma×Set.Icc (-L) 0
  let produce : D → PhysicalTiling sigma ell := fun p => actualPhysical sigma ell hell p.1 p.2.val
  have hprod : Continuous produce :=
    (actualPhysical_continuous sigma ell hell).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hsurj : Function.Surjective produce := bounded_realization_surjective sigma ell hell L hmax
  have hc : IsCompact (Set.univ : Set (PhysicalTiling sigma ell)) := by
    simpa only [Set.range_eq_univ.mpr hsurj] using isCompact_range hprod
  exact isCompact_univ_iff.mp hc

theorem physical_source_nonempty (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a)
    (beta : ℝ) (hbeta : 1 < beta) (hlen : ∀ a, total ell (sigma a)=beta*ell a) (a₀ : A) :
    Nonempty (PhysicalTiling sigma ell) := by
  have hu := legalSpace_nonempty_of_expansion sigma ell hell beta hbeta hlen a₀
  exact ⟨actualPhysical sigma ell hell (Classical.choice hu) 0⟩

#print axioms physicalPartition
#print axioms physicalPartition_injective
#print axioms physicalFlow
#print axioms physical_flow_tiles
#print axioms actualPhysical_continuous
#print axioms bounded_realization_surjective
#print axioms physical_source_compact
#print axioms physical_source_nonempty
#print axioms configuration_translate_continuous
#print axioms physicalFlow_continuous
#print axioms physicalFlow_orbit_continuous
#print axioms physicalFlow_measurable
end
end CompactOriginalPhysicalSource
