/- Ravel Project, various models
Compactness of the finite-place integer rings via residue approximation. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "L" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

theorem val_global (x : F) :
    Valued.v (algebraMap F L x) = v.valuation F x :=
  valuedAdicCompletion_eq_valuation' v x

theorem approximate (y : O) :
    ∃ a : 𝓞 F, Valued.v ((algebraMap F L (algebraMap (𝓞 F) F a)) - y.val) < 1 := by
  obtain ⟨x,hx⟩ := (denseRange_algebraMap F v).exists_dist_lt y.val (by norm_num : (0:ℝ)<1)
  rw [dist_comm,dist_eq_norm] at hx
  have near : Valued.v (algebraMap F L x - y.val) < 1 :=
    Valued.toNormedField.norm_lt_one_iff.mp hx
  have int : v.valuation F x ≤ 1 := by
    rw [← val_global]
    have h := Valued.v.map_add_le near.le (show Valued.v y.val ≤ 1 from y.property)
    rwa [sub_add_cancel] at h
  obtain ⟨a,ha⟩ := v.exists_valuation_sub_lt_of_integer int 1
  rw [← val_global, map_sub,Units.val_one] at ha
  refine ⟨a,?_⟩
  have h := Valued.v.map_add_lt ha near
  rwa [sub_add_sub_cancel] at h

def reduceInt : 𝓞 F →+* ResidueField O := (residue _).comp (algebraMap _ _)

theorem onto : Function.Surjective (reduceInt v) := by
  intro y
  obtain ⟨b,rfl⟩ := residue_surjective y
  obtain ⟨a,h⟩ := approximate v b
  refine ⟨a,?_⟩
  rw [reduceInt,RingHom.comp_apply,← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  exact (Valuation.mem_maximalIdeal_iff L Valued.v).mpr h

theorem residue_finite : Finite (ResidueField O) := by
  have kill : ∀ a ∈ v.asIdeal, reduceInt v a = 0 := by
    intro a ha
    rw [reduceInt,RingHom.comp_apply,residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff L Valued.v).mpr
    change Valued.v (algebraMap F L (algebraMap (𝓞 F) F a)) < 1
    rw [val_global,valuation_of_algebraMap,intValuation_lt_one_iff_mem]
    exact ha
  exact Finite.of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective v.asIdeal kill (onto v))

theorem integer_compact : CompactSpace O := by
  have hc : CompleteSpace O := (Valued.isClosed_valuationSubring L).completeSpace_coe
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := L)).mpr ⟨hc,inferInstanceAs (IsDiscreteValuationRing O),residue_finite v⟩

theorem proper : ProperSpace L :=
  (Valued.integer.properSpace_iff_compactSpace_integer (K := L)).mpr (integer_compact v)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
