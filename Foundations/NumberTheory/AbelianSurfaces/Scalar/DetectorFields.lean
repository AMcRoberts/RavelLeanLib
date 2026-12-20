/- Ravel Project, various models
The fields used in the weighted zeta product are fixed fields of the
inverse images of the actual finite subgroups. Cosets label distinct
embeddings, including for intermediate fields that are not normal. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DistinctReductions
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ResidueCycles
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceFrobenius
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.DetectorFields
open NumberField IdealSeries Surface IntermediateField
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F] [Algebra F Closure]
    {D : Type} [Group D] [Fintype D] (q : Gal(Closure/F) →* D)
    (onto : Function.Surjective q)
    (op : ∀ H : Subgroup D, IsOpen (H.comap q : Set Gal(Closure/F)))
    (H : Subgroup D)
attribute [local instance] galoisAbove

abbrev fieldAt := IntermediateField.fixedField (H.comap q)

include op in
omit [Fintype D] in
theorem stabilizer : (fieldAt q H).fixingSubgroup = H.comap q :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨H.comap q,Subgroup.isClosed_of_isOpen _ (op H)⟩

include op in
omit [Fintype D] in
theorem number : NumberField (fieldAt q H) := by
  have : FiniteDimensional F (fieldAt q H) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by
      change IsOpen ((fieldAt q H).fixingSubgroup : Set Gal(Closure/F))
      rw [stabilizer q op H]
      exact op H)
  exact NumberField.of_module_finite F _

include op onto in
theorem dimension :
    Fintype.card (D ⧸ H) = Module.finrank F (fieldAt q H) := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index Closure,stabilizer q op H,
    Subgroup.index_comap_of_surjective _ onto,Subgroup.index_eq_card,Nat.card_eq_fintype_card]

def reprAt (onto : Function.Surjective q) (i : D ⧸ H) : Gal(Closure/F) :=
  (onto (Quotient.out i)).choose

omit [NumberField F] [Fintype D] in
theorem repr_spec (i : D ⧸ H) :
    (QuotientGroup.mk (q (reprAt q H onto i)) : D ⧸ H) = i := by
  rw [reprAt,(onto _).choose_spec]; exact Quotient.out_eq' _

include op in
omit [Fintype D] in
theorem same_coset (a b : Gal(Closure/F)) :
    (QuotientGroup.mk (q a) : D ⧸ H) = QuotientGroup.mk (q b) ↔
      ∀ x : fieldAt q H, a x.val = b x.val := by
  rw [QuotientGroup.eq,← map_inv,← map_mul]
  change a⁻¹*b ∈ H.comap q ↔ _
  rw [← stabilizer q op H,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x
    exact (congrArg a (h x.val x.property)).symm.trans (a.apply_symm_apply _)
  · intro h x hx
    change a.symm (b x) = x
    rw [← h ⟨x,hx⟩]; exact a.symm_apply_apply _

local instance : Algebra (𝓞 F) Closure :=
  ((algebraMap F Closure).comp (algebraMap (𝓞 F) F)).toAlgebra
local instance : IsScalarTower (𝓞 F) F Closure := IsScalarTower.of_algebraMap_eq fun _ => rfl

def reading (onto : Function.Surjective q) (i : D ⧸ H) :
    𝓞 (fieldAt q H) →+* IntegersAbove F :=
  let f := (reprAt q H onto i).toRingEquiv.toRingHom.comp (fieldAt q H).val.toRingHom
  (f.comp (algebraMap (𝓞 (fieldAt q H)) (fieldAt q H))).codRestrict (integralClosure (𝓞 F) Closure)
    (fun x => by
      change IsIntegral (𝓞 F) (f x.val)
      exact (map_isIntegral_int f x.property).tower_top)

include op onto in
theorem injective : Function.Injective (reading q H onto) := by
  have : NumberField (fieldAt q H) := number q op H
  intro i j h
  let a := reprAt q H onto i
  let b := reprAt q H onto j
  have eq : a.toRingEquiv.toRingHom.comp (fieldAt q H).val.toRingHom =
      b.toRingEquiv.toRingHom.comp (fieldAt q H).val.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 (fieldAt q H))
    intro x
    exact congrArg Subtype.val (DFunLike.congr_fun h x)
  have co := (same_coset q op H a b).mpr (fun x => DFunLike.congr_fun eq x)
  exact (repr_spec q onto H i).symm.trans (co.trans (repr_spec q onto H j))

include op onto in
theorem reading_action (g : Gal(Closure/F)) (i : D ⧸ H) (x : 𝓞 (fieldAt q H)) :
    (reading q H onto (q g • i) x).val = g (reading q H onto i x).val := by
  have e : (QuotientGroup.mk (q (reprAt q H onto (q g • i))) : D ⧸ H) =
      QuotientGroup.mk (q (g * reprAt q H onto i)) := by
    rw [repr_spec,map_mul]
    exact (congrArg (fun z : D ⧸ H => q g • z) (repr_spec q onto H i)).symm
  exact (same_coset q op H _ _).mp e (x : fieldAt q H)

omit [NumberField F] [Fintype D] in
theorem reading_base (i : D ⧸ H) (a : 𝓞 F) :
    reading q H onto i (algebraMap (𝓞 F) (𝓞 (fieldAt q H)) a) =
      algebraMap (𝓞 F) (IntegersAbove F) a := by
  apply Subtype.ext
  exact (reprAt q H onto i).commutes (a : F)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.DetectorFields
