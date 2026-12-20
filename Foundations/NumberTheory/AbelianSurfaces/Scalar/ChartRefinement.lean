/- Ravel Project, various models
The descent arrows on overlapping charts form a diagram. The comparison
uses scheme morphisms and does not depend on a choice of representatives. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.LocalReverse
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def fourHom {Y Z : Index → ClosedVariety} (f : ∀ i, Y i ⟶ Z i) :
    fourProduct Y ⟶ fourProduct Z :=
  (f (.inl 0) ⊗ₘ f (.inl 1)) ⊗ₘ (f (.inr 0) ⊗ₘ f (.inr 1))

theorem four_hom_comp {Y Z W : Index → ClosedVariety} (f : ∀ i, Y i ⟶ Z i)
    (g : ∀ i, Z i ⟶ W i) : fourHom f ≫ fourHom g = fourHom (fun i => f i ≫ g i) := by
  simp only [fourHom,tensorHom_comp_tensorHom]

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)
  {U V W : Index → (baseExt A).Opens}
  (u : fixedPatches (p := p) A n U) (v : fixedPatches (p := p) A n V)
  (w : fixedPatches (p := p) A n W)

def patchInclusion (e : U ≤ V) (i : Index) : patch A (U i) ⟶ patch A (V i) :=
  Over.homMk ((baseExt A).homOfLE (e i)) (by
    change _ ≫ (V i).ι ≫ projection A = (U i).ι ≫ projection A
    rw [← Category.assoc,Scheme.homOfLE_ι])

def chartInclusion (e : U ≤ V) : chartSpace A U ⟶ chartSpace A V :=
  (fourHom (patchInclusion A e)).left

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem chart_comp (e : U ≤ V) (f : V ≤ W) :
    chartInclusion A e ≫ chartInclusion A f = chartInclusion A (e.trans f) := by
  unfold chartInclusion
  rw [← Over.comp_left,four_hom_comp]
  have eq : (fun i => patchInclusion A e i ≫ patchInclusion A f i) =
      patchInclusion A (e.trans f) := by
    funext i
    apply Over.OverMorphism.ext
    change (baseExt A).homOfLE (e i) ≫ (baseExt A).homOfLE (f i) = (baseExt A).homOfLE ((e i).trans (f i))
    rw [← cancel_mono (W i).ι,Category.assoc,Scheme.homOfLE_ι,Scheme.homOfLE_ι,Scheme.homOfLE_ι]
  rw [eq]

theorem deck_natural (e : U ≤ V) (g : orbitKernel A b H n) :
    (onFour A b H n u g).left ≫ chartInclusion A e =
      chartInclusion A e ≫ (onFour A b H n v g).left := by
  have eq (i) : onPatch A b H n u g i ≫ patchInclusion A e i =
      patchInclusion A e i ≫ onPatch A b H n v g i := by
    apply Over.OverMorphism.ext
    rw [← cancel_mono (V i).ι]
    simp only [Over.comp_left,Category.assoc,onPatch,chartMove,patchInclusion,Over.homMk_left,
      Scheme.homOfLE_ι,Scheme.Hom.resLE_comp_ι,Scheme.homOfLE_ι_assoc]
  unfold chartInclusion
  rw [← Over.comp_left,← Over.comp_left]
  change (fourHom (onPatch A b H n u g) ≫ fourHom (patchInclusion A e)).left =
    (fourHom (patchInclusion A e) ≫ fourHom (onPatch A b H n v g)).left
  rw [four_hom_comp,four_hom_comp,funext eq]

variable [IsAffine (chartSpace A U)]
theorem quotient_arrow (e : U ≤ V) :
    ∃! j : localQuotient A b H n u ⟶ localQuotient A b H n v,
      chartProjection A b H n u ≫ j = chartInclusion A e ≫ chartProjection A b H n v := by
  apply descend_spec
  intro g
  rw [← Category.assoc,deck_natural A b H n u v,Category.assoc,projection_fixed]

def descendInclusion (e : U ≤ V) := (quotient_arrow A b H n u v e).choose

theorem projection_square (e : U ≤ V) :
    chartProjection A b H n u ≫ descendInclusion A b H n u v e =
      chartInclusion A e ≫ chartProjection A b H n v :=
  (quotient_arrow A b H n u v e).choose_spec.1

theorem quotient_cocycle [IsAffine (chartSpace A V)] (e : U ≤ V) (f : V ≤ W) :
    descendInclusion A b H n u v e ≫ descendInclusion A b H n v w f =
      descendInclusion A b H n u w (e.trans f) := by
  apply (quotient_arrow A b H n u w (e.trans f)).choose_spec.2
  rw [← Category.assoc,projection_square,Category.assoc,projection_square,
    ← Category.assoc,chart_comp]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
