/- Ravel Project, various models
Descend the p-power map compatibly under chart refinement. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ChartRefinement
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem refine_proj (Y Z : Index → ClosedVariety) (f : ∀ i, Y i ⟶ Z i) (i : Index) :
    fourHom f ≫ fourProj Z i = fourProj Y i ≫ f i := by
  cases i <;> rename_i i <;> fin_cases i <;>
    simp only [fourProj,fourHom,Category.assoc,tensorHom_fst_assoc,tensorHom_snd_assoc
      ]
  · exact congrArg (fun z => fst _ (Y (.inr 0) ⊗ Y (.inr 1)) ≫ z) (tensorHom_fst (f (.inl 0)) (f (.inl 1)))
  · exact congrArg (fun z => fst _ (Y (.inr 0) ⊗ Y (.inr 1)) ≫ z) (tensorHom_snd (f (.inl 0)) (f (.inl 1)))
  · exact congrArg (fun z => snd (Y (.inl 0) ⊗ Y (.inl 1)) _ ≫ z) (tensorHom_fst (f (.inr 0)) (f (.inr 1)))
  · exact congrArg (fun z => snd (Y (.inl 0) ⊗ Y (.inl 1)) _ ≫ z) (tensorHom_snd (f (.inr 0)) (f (.inr 1)))

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)
  {U V : Index → (baseExt A).Opens}

theorem pre_le (m : ℕ) (e : U ≤ V) : prePatches A U m ≤ prePatches A V m :=
  fun i _ hx => e i hx

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem patch_left (e : U ≤ V) (i : Index) :
    (patchInclusion A e i).left = (baseExt A).homOfLE (e i) := rfl

theorem power_square (m : ℕ) (e : U ≤ V) (i : Index) :
    chartInclusion A (pre_le A m e) ≫ coordPower A V m i =
      coordPower A U m i ≫ (baseExt A).homOfLE (e i) := by
  have proj := congrArg (fun z => z.left) (refine_proj _ _
    (patchInclusion A (pre_le A m e)) i)
  rw [Over.comp_left,Over.comp_left,patch_left] at proj
  rw [← cancel_mono (V i).ι,chartInclusion,coordPower,coordPower,← Category.assoc,
    proj,Category.assoc,Category.assoc,Category.assoc,Scheme.homOfLE_ι,
    morphismRestrict_ι,← Category.assoc]
  simp only [Category.assoc,morphismRestrict_ι,Scheme.homOfLE_ι_assoc]

variable [IsAffine (chartSpace A (prePatches A U (p^n)))]

theorem reverse_square (e : U ≤ V) (i : Index) (av : IsAffineOpen (V i))
    (r : localQuotient A b H n (pre_stable (p := p) A n U) ⟶ (U i).toScheme)
    (s : localQuotient A b H n (pre_stable (p := p) A n V) ⟶ (V i).toScheme)
    (hr : chartProjection A b H n (pre_stable (p := p) A n U) ≫ r = coordPower A U (p^n) i)
    (hs : chartProjection A b H n (pre_stable (p := p) A n V) ≫ s = coordPower A V (p^n) i) :
    descendInclusion A b H n (pre_stable (p := p) A n U) (pre_stable (p := p) A n V)
      (pre_le A (p^n) e) ≫ s = r ≫ (baseExt A).homOfLE (e i) := by
  have : IsAffine (V i).toScheme := av
  have eq := descend_affine A b H n (pre_stable (p := p) A n U)
    (coordPower A U (p^n) i ≫ (baseExt A).homOfLE (e i))
    (fun g => by rw [← Category.assoc,power_fixed A b H n U i g])
  apply eq.unique
  · rw [← Category.assoc,projection_square,Category.assoc,hs,power_square]
  · rw [← Category.assoc,hr]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
