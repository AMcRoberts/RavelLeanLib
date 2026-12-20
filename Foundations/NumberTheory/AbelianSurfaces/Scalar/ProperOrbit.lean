/- Ravel Project, various models
Finite type by the Artin--Tate argument on the actual rings of
invariants. Properness, and the arithmetic separation conclusion. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitGroup
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GroupSeparated
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem finite_type_below {K R B : Type} [Field K] [CommRing R] [CommRing B]
    (r : K →+* R) (i : R →+* B) (inj : Function.Injective i)
    (fi : i.Finite) (ft : (i.comp r).FiniteType) : r.FiniteType := by
  let := r.toAlgebra
  let := i.toAlgebra
  let := (i.comp r).toAlgebra
  have : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have aux : Module.Finite R B := fi
  have t : Algebra.FiniteType K B := ft
  exact ⟨fg_of_fg_of_fg K R B t.out aux.fg_top inj⟩

theorem affine_below {K R B : Type} [Field K] [CommRing R] [CommRing B]
    (r : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (i : R →+* B)
    (inj : Function.Injective i) (fi : IsFinite (spectrumArrow i))
    (ft : LocallyOfFiniteType (spectrumArrow i ≫ r)) : LocallyOfFiniteType r := by
  let a := Spec.preimage r
  have e : Spec.map a = r := Spec.map_preimage r
  have f : i.Finite := IsFinite.SpecMap_iff _ |>.mp fi
  unfold spectrumArrow at ft
  rw [← e,← Spec.map_comp] at ft
  rw [← e]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact finite_type_below a.hom i inj f
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft)

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

theorem local_finite_type (U : Box A) :
    LocallyOfFiniteType (boxMap A d H n U ≫ orbitBase A d H n) := by
  have aff := upstairs_affine A d n U
  let R := chartInvariants A d.basis H n (pre_stable (p := p) A n U.val)
  let j := (upstairs (p := p) A n U).toSpecΓ
  let q := localForward A d H n U
  let r := boxMap A d H n U ≫ orbitBase A d H n
  have e : spectrumArrow R.subtype = inv j ≫ q := by
    change _ = inv j ≫ j ≫ spectrumArrow R.subtype
    rw [IsIso.inv_hom_id_assoc]
  have qr : q ≫ r = enter A (p^n) U ≫ totalBase A := by
    unfold q r
    rw [← Category.assoc,← forward_restrict,Category.assoc,orbitBase,composite_base]
  have : LocallyOfFiniteType (q ≫ r) := by rw [qr]; infer_instance
  have : IsFinite q := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨local_integral A d H n U,locallyOfFiniteType_of_comp q r⟩
  apply affine_below r R.subtype Subtype.val_injective
  · rw [e]; infer_instance
  · rw [e,Category.assoc]; infer_instance

theorem orbit_finite_type : LocallyOfFiniteType (orbitBase A d H n) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) (quotientCover A d H n)]
  intro U
  exact local_finite_type A d H n U

theorem orbit_proper : IsProper (orbitBase A d H n) := by
  have : IsProper (globalForward A d H n ≫ orbitBase A d H n) := by
    rw [orbitBase,composite_base]; infer_instance
  have : Surjective (globalForward A d H n) := ⟨global_onto A d H n⟩
  have uc := UniversallyClosed.of_comp_surjective (globalForward A d H n) (orbitBase A d H n)
  have sep : IsSeparated (orbitBase A d H n) := group_separated (closedOrbit A d H n)
  have := orbit_finite_type A d H n
  constructor

theorem proper_sequence (sc : scalarEndomorphisms A) (bad : ¬ allComparisons A d.basis) :
    ∃ L : IntermediateField ℚ Closure, NumberField L ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        (∀ i, IsProper (closedOrbit A d L.fixingSubgroup (s i)).hom) ∧
        (∀ i, presentsOrbit A d.basis L.fixingSubgroup (s i)
          (closedOrbit A d L.fixingSubgroup (s i))) ∧
        ∀ i j, i < j →
          ∀ e : closedOrbit A d L.fixingSubgroup (s j) ≅ closedOrbit A d L.fixingSubgroup (s i),
          ¬ IsMonHom e.hom := by
  obtain ⟨L,nf,s,mono,_,_,sep⟩ := arithmetic_sequence A d.basis sc bad
  refine ⟨L,nf,s,mono,fun i => orbit_proper A d _ _,fun i => orbit_presented A d _ _,?_⟩
  intro i j lt
  exact sep i j lt _ _ (orbit_presented A d _ _) (orbit_presented A d _ _)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
