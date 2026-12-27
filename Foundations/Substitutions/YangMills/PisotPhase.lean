import Foundations.Substitutions.YangMills.PisotMass

/-! A compact phase space for the native packet. The probability measure
is the normalized mass ledger restricted to its actual support. -/

namespace Foundations.Substitutions.YangMills
open MeasureTheory Set Model Model.PisotMassGap
open scoped ENNReal
noncomputable section
variable {L V : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]
  (C : CompletePacket L V ℝ) [Nonempty C.NC]

abbrev MassPhase := ↥(Set.range (masses C))

instance phaseCompact : CompactSpace (MassPhase C) :=
  isCompact_iff_compactSpace.mp (Set.finite_range (masses C)).isCompact

def selectedMass : MassPhase C := ⟨massGap C,(mass_minimum C).2⟩

open Classical in
def phaseIndex (x : ℝ) : MassPhase C :=
  if h : x ∈ Set.range (masses C) then ⟨x,h⟩ else selectedMass C

theorem phaseIndex_val (x : MassPhase C) : phaseIndex C x.val = x := by
  unfold phaseIndex
  rw [dif_pos x.property]

theorem phaseIndex_measurable : Measurable (phaseIndex C) := by
  classical
  apply (MeasurableEmbedding.subtype_coe (Set.finite_range (masses C)).measurableSet).measurable_comp_iff.mp
  have eq : (Subtype.val : MassPhase C → ℝ) ∘ phaseIndex C =
      (Set.range (masses C)).piecewise id (fun _ => massGap C) := by
    funext a
    by_cases ha : a ∈ Set.range (masses C)
    · simp only [Function.comp_apply,phaseIndex,dif_pos ha,Set.piecewise,if_pos ha,id_eq]
    · simp only [Function.comp_apply,phaseIndex,dif_neg ha,Set.piecewise,if_neg ha,selectedMass]
  rw [eq]
  exact measurable_id.piecewise (Set.finite_range _).measurableSet measurable_const

def phaseProbability : ProbabilityMeasure (MassPhase C) :=
  (massProbability C).map (phaseIndex_measurable C).aemeasurable

def phaseMeasure : Measure (MassPhase C) := phaseProbability C

instance phaseNormalized : IsProbabilityMeasure (phaseMeasure C) :=
  (phaseProbability C).property

theorem native_concentrated :
    ∀ᵐ x ∂(massProbability C : Measure ℝ), x ∈ Set.range (masses C) := by
  apply ae_iff.mpr
  change ((countingLaw C univ)⁻¹ • countingLaw C : Measure ℝ)
    (Set.range (masses C))ᶜ = 0
  rw [Measure.smul_apply,smul_eq_mul,countingLaw,
    NativeMassMeasure.atomic_apply _ _ _ (Set.finite_range _).measurableSet.compl]
  have z : ∀ j, masses C j ∉ (Set.range (masses C))ᶜ :=
    fun j h => h (Set.mem_range_self j)
  simp only [z,if_false,Finset.sum_const_zero,mul_zero]

theorem recover_mass :
    (phaseMeasure C).map (Subtype.val : MassPhase C → ℝ) =
      (massProbability C : Measure ℝ) := by
  change (Measure.map (phaseIndex C) (massProbability C : Measure ℝ)).map
    (Subtype.val : MassPhase C → ℝ) = _
  rw [Measure.map_map measurable_subtype_coe (phaseIndex_measurable C)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [native_concentrated C] with x hx
  exact congrArg Subtype.val (phaseIndex_val C ⟨x,hx⟩)

theorem phase_atom (x : MassPhase C) : 0 < phaseMeasure C {x} := by
  have he : phaseMeasure C {x} = (massProbability C : Measure ℝ) {x.val} := by
    rw [← recover_mass C,Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
    have sets : (Subtype.val : MassPhase C → ℝ) ⁻¹' {x.val} = {x} := by
      ext y
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    rw [sets]
  rw [he]
  obtain ⟨j,hj⟩ := x.property
  rw [← hj]
  have fin : countingLaw C univ ≠ ⊤ := NativeMassMeasure.atomic_finite _ _ fun _ => ENNReal.one_ne_top
  have pos : 1 ≤ countingLaw C {masses C j} :=
    NativeMassMeasure.atomic_at_least_weight (masses C) (fun _ => 1) j
  change 0 < ((countingLaw C univ)⁻¹ • countingLaw C : Measure ℝ) _
  rw [Measure.smul_apply,smul_eq_mul]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_pos.mpr fin).ne'
    (zero_lt_one.trans_le pos).ne')

instance phaseFullSupport : (phaseMeasure C).IsOpenPosMeasure := by
  constructor
  intro U _ h
  obtain ⟨x,hx⟩ := h
  exact ((phase_atom C x).trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))).ne'

theorem phase_gap (d : ℝ) :
    phaseMeasure C {x | x.val < d} = 0 ↔ d ≤ (selectedMass C).val := by
  have e : (massProbability C : Measure ℝ) (Iio d) = phaseMeasure C {x | x.val < d} := by
    rw [← recover_mass C,Measure.map_apply measurable_subtype_coe measurableSet_Iio]
    rfl
  rw [← e]
  exact ⟨fun h => (sharp_gap C).2 h,fun h =>
    measure_mono_null (Iio_subset_Iio h) (mass_support C).1⟩

open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling
open Foundations.Substitutions.Geometry.PhysicalWordRealization CompactOriginalPhysicalSource

theorem native_existence {n : ℕ} {σ : Subst n} (size : 2 ≤ n) (hσ : σ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin n → ℝ) (one_le : 1 ≤ β)
      (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
      (len : σ.LengthVec β ℓ),
      letI := nodeFintype finite
      letI := Classical.decEq (Node σ β ℓ)
      let B := packet one_le finite len
      ∃ (_ : Nonempty B.NC) (ν : ProbabilityMeasure (PhysicalTiling σ.img ℓ)),
      (∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) (ν : Measure _) (ν : Measure _)) ∧
      IsProbabilityMeasure (phaseMeasure B) ∧ (phaseMeasure B).IsOpenPosMeasure ∧
      (phaseMeasure B).map (Subtype.val : MassPhase B → ℝ) = (massProbability B : Measure ℝ) ∧
      (selectedMass B).val = massGap B ∧ 0 < massGap B ∧
      0 < phaseMeasure B {selectedMass B} ∧
      ∀ d, phaseMeasure B {x | x.val < d} = 0 ↔ d ≤ massGap B := by
  obtain ⟨β,ℓ,hb,fin,len,ne,ν,inv,pos,_⟩ := pisot_measure_and_gap size hσ
  let := nodeFintype fin
  let := Classical.decEq (Node σ β ℓ)
  let B := packet hb fin len
  exact ⟨β,ℓ,hb,fin,len,ne,ν,inv,phaseNormalized B,phaseFullSupport B,
    recover_mass B,rfl,pos,phase_atom B _,phase_gap B⟩

end
end Foundations.Substitutions.YangMills

#print axioms Foundations.Substitutions.YangMills.recover_mass
#print axioms Foundations.Substitutions.YangMills.phaseFullSupport
#print axioms Foundations.Substitutions.YangMills.phase_gap
#print axioms Foundations.Substitutions.YangMills.native_existence
