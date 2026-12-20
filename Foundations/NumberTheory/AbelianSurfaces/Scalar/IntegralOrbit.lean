/- Ravel Project, various models
Integrality of the global targets and the resulting arithmetic
sequence of proper integral commutative group schemes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ProperOrbit
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] projection_proper

theorem product_integral (X Y : ClosedVariety) [GeometricallyIntegral X.hom]
    [IsProper X.hom] [IsProper Y.hom] [IsIntegral Y.left] :
    IsIntegral (X ⊗ Y).left := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  change IsIntegral (pullback X.hom Y.hom)
  infer_instance

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

omit [GrpObj A] in
theorem total_integral : IsIntegral (totalSpace A) := by
  let X := factorObject A
  have gx : GeometricallyIntegral X.hom := by
    change GeometricallyIntegral (projection A)
    unfold projection; infer_instance
  have px : IsProper X.hom := projection_proper A
  have ix : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have p2 := pair_proper X X
  have i2 := product_integral X X
  have p3 := pair_proper X (X ⊗ X)
  have i3 := product_integral X (X ⊗ X)
  have i4 := product_integral X (X ⊗ (X ⊗ X))
  let e : X ≅ patch A ⊤ := Over.isoMk (baseExt A).topIso.symm (by
    change (baseExt A).topIso.inv ≫ (⊤ : (baseExt A).Opens).ι ≫ projection A = projection A
    rw [← Category.assoc,Scheme.toIso_inv_ι,Category.id_comp])
  let t : X ⊗ (X ⊗ (X ⊗ X)) ≅ totalObject A :=
    (α_ X X (X ⊗ X)).symm ≪≫ ((e ⊗ᵢ e) ⊗ᵢ (e ⊗ᵢ e))
  exact IsIntegral.of_isIso t.hom.left

theorem orbit_integral : IsIntegral (orbitScheme A d H n) := by
  have := total_integral A
  have ir : IrreducibleSpace ↥(orbitScheme A d H n) :=
    (global_onto A d H n).irreducibleSpace (globalForward A d H n).continuous
  have red : IsReduced (orbitScheme A d H n) := by
    apply (IsReduced.iff_of_openCover _ (quotientCover A d H n)).mpr
    intro U
    have h := isReduced_of_isOpenImmersion (enter A (p^n) U)
    let B := chartRing A (prePatches A U.val (p^n))
    let R := chartInvariants A d.basis H n (pre_stable (p := p) A n U.val)
    have : _root_.IsReduced B := inferInstanceAs
      (_root_.IsReduced Γ(chartSpace A (preBox A (p^n) U),⊤))
    have : _root_.IsReduced R := isReduced_of_injective R.subtype Subtype.val_injective
    change IsReduced (Spec (CommRingCat.of R))
    infer_instance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem integral_sequence (sc : scalarEndomorphisms A) (bad : ¬ allComparisons A d.basis) :
    ∃ L : IntermediateField ℚ Closure, NumberField L ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        (∀ i, IsProper (closedOrbit A d L.fixingSubgroup (s i)).hom ∧
          IsIntegral (closedOrbit A d L.fixingSubgroup (s i)).left ∧
          IsFinite (globalForward A d L.fixingSubgroup (s i)) ∧
          Flat (globalForward A d L.fixingSubgroup (s i)) ∧
          Function.Surjective (globalForward A d L.fixingSubgroup (s i))) ∧
        ∀ i j, i < j →
          ∀ e : closedOrbit A d L.fixingSubgroup (s j) ≅ closedOrbit A d L.fixingSubgroup (s i),
          ¬ IsMonHom e.hom := by
  obtain ⟨L,nf,s,mono,pr,_,sep⟩ := proper_sequence A d sc bad
  exact ⟨L,nf,s,mono,fun i => ⟨pr i,orbit_integral A d _ _,global_finite A d _ _,
    global_flat A d _ _,global_onto A d _ _⟩,sep⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
