/- Ravel Project, various models
The family required by the return argument is defined over the single
p²-frame field. One collision over that field already suffices. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticIsogeny
import Foundations.NumberTheory.AbelianSurfaces.Scalar.UniversalIncidence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti IntermediateField Spin
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "D" => arithObject A d L
local notation "Y" => closedOrbit A d L.fixingSubgroup

theorem isogeny_identification (n : ℕ) :
    (Over.pullback (fieldExtension L)).map (arithIsogeny A d L n) ≫
        (geometricComparison A d L n).hom =
      (geometricComparison A d L 0).hom ≫ geoIsogeny A d L.fixingSubgroup n := by
  have ee : (geometricComparison A d L 0).hom = baseLift A d L 0 (D 0) (𝟙 _) := groupBaseIso_eval A d L 0
  have e := lift_isogeny A d L n (𝟙 (D 0))
  rw [Category.id_comp] at e
  rw [ee,comparison_natural]
  exact Over.OverMorphism.ext (congrArg (fun a => a.left) e)

theorem actual_descent (n : ℕ) :
    IsProper (D n).hom ∧ IsIntegral (D n).left ∧
    IsMonHom (arithIsogeny A d L n) ∧ IsFinite (arithIsogeny A d L n).left ∧
    Flat (arithIsogeny A d L n).left ∧ Surjective (arithIsogeny A d L n).left ∧
    IsMonHom (geometricComparison A d L n).hom ∧
    (Over.pullback (fieldExtension L)).map (arithIsogeny A d L n) ≫
        (geometricComparison A d L n).hom =
      (geometricComparison A d L 0).hom ≫ geoIsogeny A d L.fixingSubgroup n :=
  ⟨field_proper A d L n,field_integral A d L n,arithmetic_hom A d L n,
    arithmetic_finite A d L n,arithmetic_flat A d L n,arithmetic_surj A d L n,
    comparison_hom A d L n,isogeny_identification A d L n⟩

def compareIso {n m : ℕ} (e : D n ≅ D m) : Y n ≅ Y m :=
  (geometricComparison A d L n).symm ≪≫
    (Over.pullback (fieldExtension L)).mapIso e ≪≫ geometricComparison A d L m

instance compareIso_hom {n m : ℕ} (e : D n ≅ D m) [IsMonHom e.hom] :
    IsMonHom (compareIso A d L e).hom := by
  change IsMonHom ((geometricComparison A d L n).inv ≫
    (Over.pullback (fieldExtension L)).map e.hom ≫ (geometricComparison A d L m).hom)
  infer_instance

theorem arithmetic_return {n m : ℕ} (e : D n ≅ D m) [IsMonHom e.hom] :
    geometricReturn A d.basis L.fixingSubgroup n m :=
  isomorphic_return A d.basis L.fixingSubgroup (orbit_presented A d _ n)
    (orbit_presented A d _ m) (compareIso A d L e)

local notation "K" => principalField A d.basis
abbrev principalModel := arithObject A d (K)

/-- One collision of the principal tower gives uniform frames as soon as the geometric maps
on points are scalar. -/
theorem principal_collision_of_geometry (sg : scalarGeometry A) {n m : ℕ} (lt : m < n)
    (e : principalModel A d n ≅ principalModel A d m) [IsMonHom e.hom] :
    uniformFrames A d.basis := by
  have r := arithmetic_return A d (K) e
  rw [principal_group] at r
  exact (uniform_iff_principal A d.basis).mpr (one_return_full_of_geometry A _ _ sg lt r)

theorem principal_collision (sc : scalarEndomorphisms A) {n m : ℕ} (lt : m < n)
    (e : principalModel A d n ≅ principalModel A d m) [IsMonHom e.hom] :
    uniformFrames A d.basis :=
  principal_collision_of_geometry A d (scalar_on_points A sc) lt e

theorem arithmetic_tate_of_uniformFrames (frames : uniformFrames A d.basis) :
    NumberField (K) ∧
    (∀ n, IsProper (principalModel A d n).hom ∧ IsIntegral (principalModel A d n).left ∧
      IsFinite (arithIsogeny A d (K) n).left ∧ Flat (arithIsogeny A d (K) n).left ∧
      Surjective (arithIsogeny A d (K) n).left) ∧
    ((∀ J : Subgroup Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
          Representation.IsIrreducible (underlying ((extend (matrixAction d.basis (action A)) emb).comp
            J.subtype))) ∧ allComparisons A d.basis) :=
  ⟨principal_number A d.basis, fun n =>
    ⟨field_proper A d _ _, field_integral A d _ _, arithmetic_finite A d _ _,
      arithmetic_flat A d _ _, arithmetic_surj A d _ _⟩,
    ⟨fun J _ E _ emb => absolute_from_frame A d.basis frames J emb, compare_frames A d.basis frames⟩⟩

/-- **Every surface, no hypothesis on its endomorphisms.** The principal field is a number
field, the principal tower is a proper integral isogeny family, and EXACTLY one of the
following situations is realized: absolute irreducibility on every finite-index subgroup with
all frame comparisons; or a tower with no two monoid-isomorphic members and a surviving axial
point; or a NON-SCALAR geometric map on points. `arithmetic_tate_alternative` is the case of
scalar endomorphisms, where the last branch is absent. -/
theorem arithmetic_tate_trichotomy :
    NumberField (K) ∧
    (∀ n, IsProper (principalModel A d n).hom ∧ IsIntegral (principalModel A d n).left ∧
      IsFinite (arithIsogeny A d (K) n).left ∧ Flat (arithIsogeny A d (K) n).left ∧
      Surjective (arithIsogeny A d (K) n).left) ∧
    (((∀ J : Subgroup Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
          Representation.IsIrreducible (underlying ((extend (matrixAction d.basis (action A)) emb).comp
            J.subtype))) ∧ allComparisons A d.basis) ∨
      ((∀ m n : ℕ, m < n → ∀ e : principalModel A d n ≅ principalModel A d m,
        ¬ IsMonHom e.hom) ∧
       ∃ (i j : Index), ∀ n, pointProjection A d (principalFrame A d.basis) n (axial A d i j) ≠ 0) ∨
      ¬ scalarGeometry A) := by
  by_cases h : uniformFrames A d.basis
  · have pos := arithmetic_tate_of_uniformFrames A d h
    exact ⟨pos.1, pos.2.1, Or.inl pos.2.2⟩
  · refine ⟨principal_number A d.basis, fun n =>
      ⟨field_proper A d _ _, field_integral A d _ _, arithmetic_finite A d _ _,
        arithmetic_flat A d _ _, arithmetic_surj A d _ _⟩, Or.inr ?_⟩
    by_cases sg : scalarGeometry A
    · exact Or.inl ⟨fun _ _ lt e _ => h (principal_collision_of_geometry A d sg lt e),
        (persistent_iff A d).mp h⟩
    · exact Or.inr sg

theorem arithmetic_tate_alternative (sc : scalarEndomorphisms A) :
    NumberField (K) ∧
    (∀ n, IsProper (principalModel A d n).hom ∧ IsIntegral (principalModel A d n).left ∧
      IsFinite (arithIsogeny A d (K) n).left ∧ Flat (arithIsogeny A d (K) n).left ∧
      Surjective (arithIsogeny A d (K) n).left) ∧
    (((∀ J : Subgroup Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
          Representation.IsIrreducible (underlying ((extend (matrixAction d.basis (action A)) emb).comp
            J.subtype))) ∧ allComparisons A d.basis) ∨
      ((∀ m n : ℕ, m < n → ∀ e : principalModel A d n ≅ principalModel A d m,
        ¬ IsMonHom e.hom) ∧
       ∃ (i j : Index), ∀ n, pointProjection A d (principalFrame A d.basis) n (axial A d i j) ≠ 0)) := by
  obtain ⟨field, tower, cases⟩ := arithmetic_tate_trichotomy A d
  refine ⟨field, tower, ?_⟩
  rcases cases with good | distinct | nonscalar
  · exact Or.inl good
  · exact Or.inr distinct
  · exact absurd (scalar_on_points A sc) nonscalar
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
