/- Ravel Project, various models
The inverse image of a quotient overlap is the full product overlap.
All equalities below are on scheme points, not only rational points. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ChartOpen
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem tensor_range {X Y Z W : ClosedVariety} (f : X ⟶ Y) (g : Z ⟶ W) :
    Set.range (f ⊗ₘ g).left =
      pullback.fst Y.hom W.hom ⁻¹' Set.range f.left ∩
      pullback.snd Y.hom W.hom ⁻¹' Set.range g.left := by
  exact Scheme.Pullback.range_map X.hom Z.hom Y.hom W.hom f.left g.left (𝟙 _) (by simp) (by simp)

theorem tensor_inf {X Y Z W P Q M N : ClosedVariety}
    {a : X ⟶ M} {b : Y ⟶ M} {c : Z ⟶ M}
    {d : W ⟶ N} {e : P ⟶ N} {f : Q ⟶ N}
    (l : Set.range a.left = Set.range b.left ∩ Set.range c.left)
    (r : Set.range d.left = Set.range e.left ∩ Set.range f.left) :
    Set.range (a ⊗ₘ d).left = Set.range (b ⊗ₘ e).left ∩ Set.range (c ⊗ₘ f).left := by
  rw [tensor_range a d,tensor_range b e,tensor_range c f,l,r,Set.preimage_inter,Set.preimage_inter]
  exact Set.inter_inter_inter_comm _ _ _ _

variable (A : Variety) {U V W : Index → (baseExt A).Opens}

theorem patch_range (e : U ≤ W) (i : Index) :
    Set.range (patchInclusion A e i).left = (W i).ι ⁻¹' (U i : Set (baseExt A)) := by
  rw [patch_left]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (congrArg (fun a : baseExt A => a ∈ U i) (Scheme.homOfLE_apply (e i) y)).mpr y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩,(Scheme.homOfLE_apply' (e i) _ hx).trans (Subtype.ext rfl)⟩

theorem patch_inf (e : U ≤ W) (f : V ≤ W) (i : Index) :
    Set.range (patchInclusion A (inf_le_left.trans e : U ⊓ V ≤ W) i).left =
      Set.range (patchInclusion A e i).left ∩ Set.range (patchInclusion A f i).left := by
  rw [patch_range,patch_range,patch_range]
  rfl

theorem chart_range_inf (e : U ≤ W) (f : V ≤ W) :
    Set.range (chartInclusion A (inf_le_left.trans e : U ⊓ V ≤ W)) =
      Set.range (chartInclusion A e) ∩ Set.range (chartInclusion A f) := by
  unfold chartInclusion fourHom
  apply tensor_inf <;> apply tensor_inf <;> exact patch_inf A e f _

variable {p : ℕ} [Fact p.Prime] [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)
  (u : fixedPatches (p := p) A n U) (v : fixedPatches (p := p) A n V)
  (w : fixedPatches (p := p) A n W)
omit [Fact p.Prime] in
include u v in
theorem stable_inf : fixedPatches (p := p) A n (U ⊓ V) := by
  intro i z hz
  rw [Pi.inf_apply,Scheme.Hom.preimage_inf,u i z hz,v i z hz]

variable [IsAffine (chartSpace A U)] [IsAffine (chartSpace A V)]
    [IsAffine (chartSpace A W)] [IsAffine (chartSpace A (U ⊓ V))]
theorem quotient_range_inf (e : U ≤ W) (f : V ≤ W) :
    Set.range (descendInclusion A b H n (stable_inf A n u v) w (inf_le_left.trans e)) =
      Set.range (descendInclusion A b H n u w e) ∩ Set.range (descendInclusion A b H n v w f) := by
  ext x
  obtain ⟨y,rfl⟩ := projection_onto A b H n w x
  rw [Set.mem_inter_iff,exact_preimage,exact_preimage,exact_preimage,chart_range_inf A e f]
  rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
