/- Ravel Project, various models
Gluing the frame-field models by flat descent of the actual open charts. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticOverlap
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem pull_range {X Y Z W : Scheme.{0}} {a : X ⟶ Y} {b : X ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W}
    (sq : IsPullback a b f g) : Set.range a = f ⁻¹' Set.range g := by
  rw [← Scheme.Pullback.range_fst,← sq.isoPullback_hom_fst]
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨sq.isoPullback.hom y,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := sq.isoPullback.hom.surjective y
    exact ⟨z,rfl⟩

theorem preimage_intersection {X Y : Type} (q : X → Y) (onto : Function.Surjective q)
    {A B C : Set Y} (h : q ⁻¹' A = (q ⁻¹' B) ∩ (q ⁻¹' C)) : A = B ∩ C :=
  Set.preimage_injective.mpr onto h

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (n : ℕ) {U V W : QBox A}
local notation "H" => L.fixingSubgroup

instance : Min (QBox A) where
  min U V := by
    have : A.left.IsSeparated := by
      rw [Scheme.isSeparated_iff,← terminal.comp_from A.hom]
      infer_instance
    exact ⟨U.val ⊓ V.val,fun i => (U.property i).inf (V.property i)⟩

omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem qleft (X Y : QBox A) : X ⊓ Y ≤ X := show X.val ⊓ Y.val ≤ X.val from inf_le_left
omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem qright (X Y : QBox A) : X ⊓ Y ≤ Y := show X.val ⊓ Y.val ≤ Y.val from inf_le_right

theorem geo_meet (a : U ≤ W) (b : V ≤ W) :
    Set.range (geoArrow L A d n ((qleft A U V).trans a)) =
    Set.range (geoArrow L A d n a) ∩ Set.range (geoArrow L A d n b) := by
  have := upstairs_affine A d n (extendBox A U)
  have := upstairs_affine A d n (extendBox A V)
  have := upstairs_affine A d n (extendBox A W)
  have : IsAffine (chartSpace A (rationalBox A U (p^n) ⊓ rationalBox A V (p^n))) :=
    upstairs_affine A d n (extendBox A (U ⊓ V))
  have h : IsAffine (chartSpace A (prePatches A (extendBox A U).val (p^n) ⊓
      prePatches A (extendBox A V).val (p^n))) := this
  exact quotient_range_inf A d.basis (H) n
    (pre_stable (p := p) A n (extendBox A U).val)
    (pre_stable (p := p) A n (extendBox A V).val)
    (pre_stable (p := p) A n (extendBox A W).val)
    (pre_le A (p^n) (show (extendBox A U).val ≤ (extendBox A W).val from extend_le A a))
    (pre_le A (p^n) (show (extendBox A V).val ≤ (extendBox A W).val from extend_le A b))

theorem arith_meet (a : U ≤ W) (b : V ≤ W) :
    Set.range (arithArrow L A d n ((qleft A U V).trans a)) =
    Set.range (arithArrow L A d n a) ∩ Set.range (arithArrow L A d n b) := by
  apply preimage_intersection _ (arithProjection A d L n W).surjective
  exact (pull_range (arith_cartesian L A d n _)).symm.trans
    ((geo_meet A d L n a b).trans (congrArg₂ (· ∩ ·) (pull_range (arith_cartesian L A d n a))
      (pull_range (arith_cartesian L A d n b))))

theorem arith_comp (a : U ≤ V) (b : V ≤ W) :
    arithArrow L A d n a ≫ arithArrow L A d n b = arithArrow L A d n (a.trans b) := by
  apply (cancel_epi (arithProjection A d L n U)).mp
  rw [← Category.assoc,← restriction_square,Category.assoc,← restriction_square,
    ← Category.assoc,← restriction_square]
  exact congrArg (· ≫ arithProjection A d L n W)
    (down_comp A d (H) n (homOfLE (extend_le A a)) (homOfLE (extend_le A b)))

def fieldDiagram : QBox A ⥤ Scheme.{0} where
  obj := arithChart A d L n
  map f := arithArrow L A d n (leOfHom f)
  map_comp f g := (arith_comp A d L n (leOfHom f) (leOfHom g)).symm
  map_id U := by
    let i := arithArrow L A d n (le_refl U)
    apply (cancel_mono i).mp
    rw [Category.id_comp]
    exact arith_comp A d L n (le_refl U) (le_refl U)

instance field_diagram_open (f : U ⟶ V) :
    IsOpenImmersion ((fieldDiagram A d L n).map f) := arith_open L A d n (leOfHom f)

instance field_directed : (fieldDiagram A d L n ⋙ Scheme.forget).IsLocallyDirected := by
  apply directed_of_meets _ (qleft A) (qright A)
  intro i j k f g
  exact arith_meet A d L n (leOfHom f) (leOfHom g)

def fieldModel := colimit (fieldDiagram A d L n)
abbrev fieldIn (U : QBox A) : arithChart A d L n U ⟶ fieldModel A d L n :=
  colimit.ι (fieldDiagram A d L n) U

def fieldCocone : Cocone (fieldDiagram A d L n) :=
  ⟨Spec (CommRingCat.of L),⟨arithBase A d L n,
    fun _ _ f => (arith_over L A d n (leOfHom f)).trans (Category.comp_id _).symm⟩⟩
def fieldModelBase : fieldModel A d L n ⟶ Spec (CommRingCat.of L) :=
  colimit.desc _ (fieldCocone A d L n)
theorem fieldIn_base (U : QBox A) :
    fieldIn A d L n U ≫ fieldModelBase A d L n = arithBase A d L n U :=
  colimit.ι_desc (fieldCocone A d L n) U

def geoDiagram : QBox A ⥤ Scheme.{0} where
  obj U := downstairs A d (H) n (extendBox A U)
  map f := geoArrow L A d n (leOfHom f)
  map_comp _ _ := (down_comp _ _ _ _ _ _).symm
  map_id U := (quotientDiagram A d (H) n).map_id (extendBox A U)

instance geo_diagram_open (f : U ⟶ V) :
    IsOpenImmersion ((geoDiagram A d L n).map f) :=
  down_open A d (H) n (homOfLE (extend_le A (leOfHom f)))

instance geo_directed : (geoDiagram A d L n ⋙ Scheme.forget).IsLocallyDirected := by
  apply directed_of_meets _ (qleft A) (qright A)
  intro i j k f g
  exact geo_meet A d L n (leOfHom f) (leOfHom g)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
