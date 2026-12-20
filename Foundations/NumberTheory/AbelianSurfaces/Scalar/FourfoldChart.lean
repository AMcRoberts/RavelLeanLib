/- Ravel Project, various models
Simultaneous translations on affine product charts. A single element of
the finite return kernel acts on all four coordinates. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TranslationCharts
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def fourProduct (Y : Index → ClosedVariety) : ClosedVariety :=
  (Y (.inl 0) ⊗ Y (.inl 1)) ⊗ (Y (.inr 0) ⊗ Y (.inr 1))

def fourMove {Y : Index → ClosedVariety} (f : ∀ i, Y i ⟶ Y i) :
    fourProduct Y ⟶ fourProduct Y :=
  (f (.inl 0) ⊗ₘ f (.inl 1)) ⊗ₘ (f (.inr 0) ⊗ₘ f (.inr 1))

theorem four_comp {Y : Index → ClosedVariety} (f g : ∀ i, Y i ⟶ Y i) :
    fourMove f ≫ fourMove g = fourMove (fun i => f i ≫ g i) := by
  simp only [fourMove,tensorHom_comp_tensorHom]

theorem four_id (Y : Index → ClosedVariety) : fourMove (fun i => 𝟙 (Y i)) = 𝟙 _ := by
  simp [fourMove,fourProduct]

theorem pair_affine (Y Z : ClosedVariety) [IsAffine Y.left] [IsAffine Z.left] :
    IsAffine (Y ⊗ Z).left := by
  change IsAffine (pullback Y.hom Z.hom)
  have : IsAffineHom Y.hom := by infer_instance
  infer_instance

theorem four_affine (Y : Index → ClosedVariety) (a : ∀ i, IsAffine (Y i).left) :
    IsAffine (fourProduct Y).left := by
  have : IsAffine (Y (.inl 0) ⊗ Y (.inl 1)).left := pair_affine _ _
  have : IsAffine (Y (.inr 0) ⊗ Y (.inr 1)).left := pair_affine _ _
  exact pair_affine _ _

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)

abbrev patch (V : (baseExt A).Opens) : ClosedVariety :=
  Over.mk (V.ι ≫ projection A)

def fixedPatches (V : Index → (baseExt A).Opens) : Prop :=
  ∀ i, ∀ z : Points A, p^n • z = 0 → (translateG A z ⁻¹ᵁ V i) = V i

theorem patch_cover (d : FirstLevel A p) (x : Index → baseExt A) :
    ∃ V : Index → (baseExt A).Opens, fixedPatches (p := p) A n V ∧
      (∀ i, x i ∈ V i) ∧ IsAffine (fourProduct (fun i => patch A (V i))).left := by
  choose V affine mem fixed using fun i => stable_chart A d n (x i)
  exact ⟨V,fixed,mem,four_affine _ affine⟩

variable {V : Index → (baseExt A).Opens} (h : fixedPatches (p := p) A n V)
def onPatch (g : orbitKernel A b H n) (i : Index) :
    patch A (V i) ⟶ patch A (V i) :=
  let e := h i (g.val i) (congrFun (orbit_killed A b H n g.val g.property) i)
  Over.homMk (chartMove A _ e) (chart_over A _ e)

def onFour (g : orbitKernel A b H n) := fourMove (onPatch A b H n h g)

theorem onFour_zero : onFour A b H n h 0 = 𝟙 _ := by
  have e : onPatch A b H n h 0 = fun i => 𝟙 (patch A (V i)) := by
    funext i
    apply Over.OverMorphism.ext
    exact chart_zero A (h i 0 (smul_zero _))
  rw [onFour,e,four_id]

theorem onFour_add (g k : orbitKernel A b H n) :
    onFour A b H n h g ≫ onFour A b H n h k = onFour A b H n h (g+k) := by
  rw [onFour,onFour,onFour,four_comp]
  congr 1
  funext i
  apply Over.OverMorphism.ext
  exact chart_add A (g.val i) (k.val i) (h i _ (congrFun (orbit_killed A b H n g.val g.property) i))
    (h i _ (congrFun (orbit_killed A b H n k.val k.property) i))
    (h i _ (congrFun (orbit_killed A b H n (g+k).val (g+k).property) i))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
