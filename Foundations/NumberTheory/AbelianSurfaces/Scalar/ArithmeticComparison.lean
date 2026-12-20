/- Ravel Project, various models
The isomorphism after extension of scalars is an isomorphism of
group schemes with the canonical pullback multiplication. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticGroup
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)
local notation "D" => arithObject A d L n
local notation "Y" => closedOrbit A d L.fixingSubgroup n
local notation "F" => Over.pullback (fieldExtension L)

def geometricComparison : (F).obj (D) ≅ Y := groupBaseIso A d L n

theorem comparison_natural {T : FieldVariety L} (x : T ⟶ D) :
    (F).map x ≫ (geometricComparison A d L n).hom = baseLift A d L n T x := by
  have z : (F).map x = extendTest x := by
    apply Over.OverMorphism.ext
    apply (test_square (D)).hom_ext
    · rw [forget_extend]
      exact Limits.pullback.lift_fst (forgetTest T ≫ x.left) (liftedTest T).hom (by rw [Category.assoc,x.w]; exact (test_square T).w)
    · exact ((F).map x).w.trans (extendTest x).w.symm
  rw [z]
  change extendTest x ≫ (groupBaseIso A d L n).hom = _
  rw [groupBaseIso_eval,← lift_natural,Category.comp_id]

theorem comparison_mul {T : FieldVariety L} (x y : T ⟶ D) :
    ((F).map x * (F).map y) ≫ (geometricComparison A d L n).hom =
      ((F).map x ≫ (geometricComparison A d L n).hom) *
      ((F).map y ≫ (geometricComparison A d L n).hom) := by
  rw [← Functor.map_mul,comparison_natural,comparison_natural,comparison_natural,lift_mul]

theorem group_map_test {R S : ClosedVariety} [GrpObj R] [GrpObj S] (f : R ⟶ S)
    (e : μ[R] ≫ f = (f ⊗ₘ f) ≫ μ[S]) : IsMonHom f := by
  have mul (x y : 𝟙_ ClosedVariety ⟶ R) : (x*y) ≫ f = (x ≫ f) * (y ≫ f) := by
    change (lift x y ≫ μ[R]) ≫ f = lift (x ≫ f) (y ≫ f) ≫ μ[S]
    rw [Category.assoc,e,← Category.assoc,lift_map]
  have a := mul 1 1
  rw [one_mul] at a
  have z := mul_left_cancel ((mul_one _).trans a)
  exact ⟨by rw [MonObj.one_eq_one,MonObj.one_eq_one]; exact z.symm,e⟩

instance comparison_hom : IsMonHom (geometricComparison A d L n).hom := by
  apply group_map_test
  apply (cancel_epi (prodComparison (F) (D) (D))).mp
  have h := comparison_mul A d L n (fst (D) (D)) (snd (D) (D))
  unfold prodComparison
  rw [← Category.assoc,← Category.assoc _ (_ ⊗ₘ _),lift_map]
  exact h

theorem arithmetic_model :
    ∃ (X : FieldVariety L) (_g : GrpObj X) (_c : IsCommMonObj X)
      (e : (F).obj X ≅ Y), IsMonHom e.hom :=
  ⟨D,inferInstance,inferInstance,geometricComparison A d L n,inferInstance⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
