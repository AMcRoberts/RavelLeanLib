/- Ravel Project, various models
Descend the actual p-power map in each of the four coordinates. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AffineDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def fourProj (Y : Index → ClosedVariety) : ∀ i, fourProduct Y ⟶ Y i
  | .inl 0 => fst _ _ ≫ fst _ _
  | .inl 1 => fst _ _ ≫ snd _ _
  | .inr 0 => snd _ _ ≫ fst _ _
  | .inr 1 => snd _ _ ≫ snd _ _

theorem move_proj (Y : Index → ClosedVariety) (f : ∀ i, Y i ⟶ Y i) (i : Index) :
    fourMove f ≫ fourProj Y i = fourProj Y i ≫ f i := by
  cases i <;> rename_i i <;> fin_cases i <;>
    simp only [fourProj,fourMove,Category.assoc,tensorHom_fst_assoc,tensorHom_snd_assoc
      ]
  · exact congrArg (fun z => fst _ (Y (.inr 0) ⊗ Y (.inr 1)) ≫ z) (tensorHom_fst (f (.inl 0)) (f (.inl 1)))
  · exact congrArg (fun z => fst _ (Y (.inr 0) ⊗ Y (.inr 1)) ≫ z) (tensorHom_snd (f (.inl 0)) (f (.inl 1)))
  · exact congrArg (fun z => snd (Y (.inl 0) ⊗ Y (.inl 1)) _ ≫ z) (tensorHom_fst (f (.inr 0)) (f (.inr 1)))
  · exact congrArg (fun z => snd (Y (.inl 0) ⊗ Y (.inl 1)) _ ≫ z) (tensorHom_snd (f (.inr 0)) (f (.inr 1)))

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)
  (W : Index → (baseExt A).Opens)

abbrev prePatches (m : ℕ) (i : Index) := affineMap A m 0 ⁻¹ᵁ W i

omit [Fact p.Prime] in
theorem pre_stable : fixedPatches (p := p) A n (prePatches A W (p^n)) := by
  intro i z hz
  exact (Scheme.Hom.comp_preimage (translateG A z) (affineMap A (p^n) 0) (W i)).symm.trans
    (congrArg (fun φ : baseExt A ⟶ baseExt A => φ ⁻¹ᵁ W i) (translate_power A z hz))

def coordPower (m : ℕ) (i : Index) : chartSpace A (prePatches A W m) ⟶ (W i).toScheme :=
  (fourProj (fun j => patch A (prePatches A W m j)) i).left ≫ (affineMap A m 0 ∣_ W i)

theorem power_fixed (i : Index) (g : orbitKernel A b H n) :
    (onFour A b H n (pre_stable (p := p) A n W) g).left ≫ coordPower A W (p^n) i =
      coordPower A W (p^n) i := by
  let Y := fun j => patch A (prePatches A W (p^n) j)
  let f := onPatch A b H n (pre_stable (p := p) A n W) g
  have e : (fourMove f).left ≫ (fourProj Y i).left =
      (fourProj Y i).left ≫ (f i).left := congrArg (fun z => z.left) (move_proj Y f i)
  have z : p^n • g.val i = 0 := congrFun (orbit_killed A b H n g.val g.property) i
  let V := prePatches A W (p^n) i
  have c : (f i).left ≫ V.ι = V.ι ≫ translateG A (g.val i) :=
    Scheme.Hom.resLE_comp_ι _ _ 
  have u : (f i).left ≫ (affineMap A (p^n) 0 ∣_ W i) = (affineMap A (p^n) 0 ∣_ W i) := by
    rw [← cancel_mono (W i).ι,Category.assoc,morphismRestrict_ι]
    change (f i).left ≫ V.ι ≫ _ = _
    rw [← Category.assoc,c,Category.assoc,translate_power A _ z]
  change (fourMove f).left ≫ (fourProj Y i).left ≫ _ = _
  rw [← Category.assoc,e,Category.assoc,u]
  rfl

include b in
theorem local_reverse (d : FirstLevel A p) (a : ∀ i, IsAffineOpen (W i)) (i : Index) :
    ∃! v : localQuotient A b H n (pre_stable (p := p) A n W) ⟶ (W i).toScheme,
      chartProjection A b H n (pre_stable (p := p) A n W) ≫ v = coordPower A W (p^n) i := by
  have : IsFinite (affineMap A (p^n) 0) := multiplication_finite A d n
  have : IsAffine (chartSpace A (prePatches A W (p^n))) :=
    four_affine (fun j => patch A (prePatches A W (p^n) j))
      (fun j => (a j).preimage (affineMap A (p^n) 0))
  have : IsAffine (W i).toScheme := a i
  exact descend_affine A b H n (pre_stable (p := p) A n W) _ (power_fixed A b H n W i)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
