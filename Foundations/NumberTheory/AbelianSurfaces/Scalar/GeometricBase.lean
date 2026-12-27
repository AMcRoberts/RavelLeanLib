/- Ravel Project, various models
Pass from morphisms over Q to the base-changed scheme over Qbar.
All power maps and translations below are actual scheme morphisms. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfacePoints
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

abbrev baseExt := pullback A.hom geometricPoint.hom
abbrev projection : baseExt A ⟶ Spec (.of Closure) := pullback.snd _ _
abbrev forgetBase : baseExt A ⟶ A.left := pullback.fst _ _

def liftPoint (x : Points A) : Spec (.of Closure) ⟶ baseExt A :=
  pullback.lift x.toMul.left (𝟙 _) (by rw [Category.id_comp]; exact x.toMul.w)

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem lift_fst (x : Points A) : liftPoint A x ≫ forgetBase A = x.toMul.left :=
  pullback.lift_fst _ _ _
omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem lift_snd (x : Points A) : liftPoint A x ≫ projection A = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- Pullback along the projection on global sections, inverted by evaluation
at the lifted origin. -/
def projectionAppTopEquiv : Γ(Spec (.of Closure), ⊤) ≃+* Γ(baseExt A, ⊤) := by
  have : IsProper (projection A) := by unfold projection; infer_instance
  have : GeometricallyIntegral (projection A) := by unfold projection; infer_instance
  have : IsIntegral (baseExt A) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (projection A)
  letI := (isField_of_universallyClosed Closure (projection A)).toField
  let pull := (projection A).appTop.hom
  let eval := (liftPoint A 0).appTop.hom
  have sectionIdentity : Function.LeftInverse eval pull := by
    intro c
    change ((projection A).appTop ≫ (liftPoint A 0).appTop) c = c
    rw [← Scheme.Hom.comp_appTop, lift_snd, Scheme.Hom.id_appTop]
    rfl
  exact
    { pull with
      invFun := eval
      left_inv := sectionIdentity
      right_inv := fun s => eval.injective (sectionIdentity (eval s)) }

/-- Identify global sections of the base change with the scalar field. -/
def globalSectionsScalarEquiv : Closure ≃+* Γ(baseExt A, ⊤) :=
  (Scheme.ΓSpecIso (.of Closure)).symm.commRingCatIsoToRingEquiv.trans
    (projectionAppTopEquiv A)

/-- A global unit is the pullback of its value at the origin. -/
theorem globalUnit_eq_pullback_origin (u : Γ(baseExt A, ⊤)ˣ) :
    Units.map (projection A).appTop.hom.toMonoidHom
      (Units.map (liftPoint A 0).appTop.hom.toMonoidHom u) = u := by
  apply Units.ext
  exact (projectionAppTopEquiv A).apply_symm_apply (u : Γ(baseExt A, ⊤))

def descendPoint (z : Spec (.of Closure) ⟶ baseExt A) (hz : z ≫ projection A = 𝟙 _) :
    Points A :=
  Additive.ofMul (Over.homMk (z ≫ forgetBase A) (by
    rw [Category.assoc,show forgetBase A ≫ A.hom = projection A ≫ geometricPoint.hom from
      pullback.condition,← Category.assoc,hz]
    exact Category.id_comp geometricPoint.hom))

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem lift_descend (z : Spec (.of Closure) ⟶ baseExt A) (hz : z ≫ projection A = 𝟙 _) :
    liftPoint A (descendPoint A z hz) = z := by
  apply pullback.hom_ext
  · exact lift_fst A _
  · exact (lift_snd A _).trans hz.symm

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem lift_inj : Function.Injective (liftPoint A) := by
  intro x y h
  have eq := congrArg (fun z => z ≫ forgetBase A) h
  change liftPoint A x ≫ forgetBase A = liftPoint A y ≫ forgetBase A at eq
  rw [lift_fst,lift_fst] at eq
  exact congrArg Additive.ofMul (Over.OverMorphism.ext eq)

abbrev baseObject : Variety := Over.mk (projection A ≫ geometricPoint.hom)
def universal : baseObject A ⟶ A :=
  Over.homMk (forgetBase A) pullback.condition
def baseMap : baseObject A ⟶ geometricPoint := Over.homMk (projection A) rfl

def asOver (x : Points A) : geometricPoint ⟶ baseObject A :=
  Over.homMk (liftPoint A x) (by
    change liftPoint A x ≫ projection A ≫ _ = _
    rw [← Category.assoc,lift_snd,Category.id_comp])

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem universal_eval (x : Points A) : asOver A x ≫ universal A = x.toMul :=
  Over.OverMorphism.ext (lift_fst A x)

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem base_eval (x : Points A) : asOver A x ≫ baseMap A = 𝟙 _ :=
  Over.OverMorphism.ext (lift_snd A x)

def affinePoint (m : ℕ) (t : Points A) : baseObject A ⟶ A :=
  (universal A)^m * (baseMap A ≫ t.toMul)

def affineMap (m : ℕ) (t : Points A) : baseExt A ⟶ baseExt A :=
  pullback.lift (affinePoint A m t).left (projection A) (affinePoint A m t).w

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem affine_over (m : ℕ) (t : Points A) :
    affineMap A m t ≫ projection A = projection A := pullback.lift_snd _ _ _

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem affine_eval (m : ℕ) (t x : Points A) :
    liftPoint A x ≫ affineMap A m t = liftPoint A (m • x + t) := by
  apply pullback.hom_ext
  · have e : asOver A x ≫ affinePoint A m t = (m • x + t).toMul := by
      rw [affinePoint,MonObj.comp_mul,MonObj.comp_pow,universal_eval,
        ← Category.assoc,base_eval,Category.id_comp]
      rfl
    rw [Category.assoc,show affineMap A m t ≫ pullback.fst _ _ = (affinePoint A m t).left
      from pullback.lift_fst _ _ _,lift_fst]
    exact congrArg (fun f => f.left) e
  · change (liftPoint A x ≫ affineMap A m t) ≫ projection A = _
    rw [Category.assoc,affine_over,lift_snd,lift_snd]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
