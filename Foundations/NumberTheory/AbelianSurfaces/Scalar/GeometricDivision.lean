/- Ravel Project, various models
Geometric division from finite torsion. Stabilization uses the
Noetherian base change over Qbar. The fibre of every rational point
in an image contains a closed point of that base change. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricBase
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DivisionPrinciple
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

def evaluate (x : Points A) : baseExt A := liftPoint A x (IsLocalRing.closedPoint Closure)

omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem projection_proper : IsProper (projection A) := by
  unfold projection
  infer_instance

attribute [local instance] projection_proper

omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem closed_eval (x : Points A) : IsClosed {evaluate A x} :=
  ((pointEquivClosedPoint (projection A)) ⟨liftPoint A x,lift_snd A x⟩).property

omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem realize_closed (z : baseExt A) (h : IsClosed {z}) :
    ∃ x : Points A, evaluate A x = z := by
  let r := pointOfClosedPoint (projection A) z h
  have e := pointOfClosedPoint_comp (projection A) z h
  refine ⟨descendPoint A r e,?_⟩
  rw [evaluate,lift_descend]
  exact pointOfClosedPoint_apply _ _ _ _

omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem dense_eval : DenseRange (evaluate A) := by
  have : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
  have inc : closedPoints (baseExt A) ⊆ Set.range (evaluate A) :=
    fun z hz => realize_closed A z hz
  intro x
  apply closure_mono inc
  rw [closure_closedPoints]
  trivial

omit [GrpObj A] [GeometricallyIntegral A.hom] in
theorem eval_inj : Function.Injective (evaluate A) := by
  intro x y eq
  exact lift_inj A (ext_of_apply_closedPoint_eq (projection A) (lift_snd A x) (lift_snd A y) eq)

omit [GeometricallyIntegral A.hom] in
theorem image_closed (m : ℕ) (t : Points A) :
    ∃ Z : TopologicalSpace.Closeds (baseExt A), ∀ x, evaluate A x ∈ Z ↔
        ∃ y, m • y + t = x := by
  have : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
  have : IsProper (affineMap A m t ≫ projection A) := by rw [affine_over]; infer_instance
  have : IsProper (affineMap A m t) := IsProper.of_comp _ (projection A)
  have calcPoint (y) : affineMap A m t (evaluate A y) = evaluate A (m • y + t) := by
    unfold evaluate
    rw [← Scheme.Hom.comp_apply,affine_eval]
  refine ⟨⟨Set.range (affineMap A m t), (affineMap A m t).isClosedMap.isClosed_range⟩,?_⟩
  intro x
  change evaluate A x ∈ Set.range (affineMap A m t) ↔ _
  constructor
  · rintro ⟨z,hz⟩
    have cl := (closed_eval A x).preimage (affineMap A m t).continuous
    obtain ⟨w,hw,cw⟩ := nonempty_inter_closedPoints (Z := (affineMap A m t) ⁻¹' {evaluate A x})
      ⟨z,hz⟩ cl.isLocallyClosed
    obtain ⟨y,rfl⟩ := realize_closed A w cw
    exact ⟨y,eval_inj A ((calcPoint y).symm.trans hw)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,calcPoint y⟩

theorem division_surjective (p : ℕ) (finite : Set.Finite {x : Points A | p • x = 0}) :
    Function.Surjective (fun x : Points A => p • x) := by
  have : CompactSpace (baseExt A) := QuasiCompact.compactSpace_of_compactSpace (projection A)
  have : IsNoetherian (baseExt A) := { __ := LocallyOfFiniteType.isLocallyNoetherian (projection A) }
  have : GeometricallyIntegral (projection A) := by unfold projection; infer_instance
  have : IsIntegral (baseExt A) := GeometricallyIntegral.isIntegral_of_subsingleton (projection A)
  exact divide_of_closed_images p (evaluate A) (dense_eval A) finite (fun n => image_closed A (p^n))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
