/- Ravel Project, various models
Affine charts invariant under every translation in the p-power kernel.
The construction works on the whole scheme, not just on its closed points. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteMultiplication
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] projection_proper
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom]

omit [GrpObj A] in
theorem ext_points {f g : baseExt A ⟶ baseExt A}
    (hf : f ≫ projection A = projection A) (hg : g ≫ projection A = projection A)
    (e : ∀ x, f (evaluate A x) = g (evaluate A x)) : f = g := by
  have : GeometricallyIntegral (projection A) := by unfold projection; infer_instance
  have : IsIntegral (baseExt A) := GeometricallyIntegral.isIntegral_of_subsingleton (projection A)
  have : LocallyOfFiniteType (f ≫ projection A) := by rw [hf]; infer_instance
  refine ext_of_apply_eq (projection A) Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ (hf.trans hg.symm)
  intro z _ hz
  obtain ⟨x,rfl⟩ := realize_closed A z hz
  exact e x

abbrev translateG (x : Points A) := affineMap A 1 x

theorem translate_zero : translateG A 0 = 𝟙 _ := by
  apply ext_points A
  · exact affine_over A 1 0
  · exact Category.id_comp _
  intro x
  rw [translateG,affine_on_point,one_smul,add_zero]; rfl

theorem translate_add (x y : Points A) :
    translateG A x ≫ translateG A y = translateG A (x+y) := by
  apply ext_points A
  · unfold translateG; rw [Category.assoc,affine_over A 1 y,affine_over A 1 x]
  · exact affine_over _ _ _
  intro z
  change affineMap A 1 y (affineMap A 1 x (evaluate A z)) = affineMap A 1 (x+y) _
  rw [affine_on_point,affine_on_point,affine_on_point,one_smul,one_smul,add_assoc]

theorem translate_power {m : ℕ} (x : Points A) (h : m • x = 0) :
    translateG A x ≫ affineMap A m 0 = affineMap A m 0 := by
  apply ext_points A
  · unfold translateG; rw [Category.assoc,affine_over A m 0,affine_over A 1 x]
  · exact affine_over _ _ _
  intro y
  change affineMap A m 0 (affineMap A 1 x (evaluate A y)) = affineMap A m 0 (evaluate A y)
  rw [affine_on_point,affine_on_point,affine_on_point,one_smul,smul_add,h,add_zero]

set_option backward.isDefEq.respectTransparency true
theorem stable_chart (d : FirstLevel A p) (n : ℕ) (x : baseExt A) :
    ∃ V : (baseExt A).Opens, IsAffineOpen V ∧ x ∈ V ∧
      ∀ z : Points A, p^n • z = 0 → (translateG A z ⁻¹ᵁ V) = V := by
  let f := affineMap A (p^n) 0
  have ff : IsFinite f := multiplication_finite A d n
  have : IsAffineHom f := ff.toIsAffineHom
  obtain ⟨U,a,h,_⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : (baseExt A).Opens) from (Set.mem_univ (f x)))
  refine ⟨f ⁻¹ᵁ U,a.preimage f,h,fun z hz => ?_⟩
  exact (Scheme.Hom.comp_preimage (translateG A z) f U).symm.trans (congrArg (fun φ : baseExt A ⟶ baseExt A => φ ⁻¹ᵁ U) (translate_power A z hz))

variable {V : (baseExt A).Opens}

def chartMove (z : Points A) (stable : (translateG A z ⁻¹ᵁ V) = V) :
    V.toScheme ⟶ V.toScheme := (translateG A z).resLE V V stable.ge

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem chart_over (z : Points A) (h : (translateG A z ⁻¹ᵁ V) = V) :
    chartMove A z h ≫ V.ι ≫ projection A = V.ι ≫ projection A := by
  rw [← Category.assoc,chartMove,Scheme.Hom.resLE_comp_ι,Category.assoc,translateG,affine_over]

theorem chart_add (x y : Points A) (hx : (translateG A x ⁻¹ᵁ V) = V)
    (hy : (translateG A y ⁻¹ᵁ V) = V) (h : (translateG A (x+y) ⁻¹ᵁ V) = V) :
    chartMove A x hx ≫ chartMove A y hy = chartMove A (x+y) h := by
  rw [← cancel_mono V.ι]
  simp only [chartMove,Category.assoc,Scheme.Hom.resLE_comp_ι,Scheme.Hom.resLE_comp_ι_assoc,
    translate_add]

theorem chart_zero (h : (translateG A 0 ⁻¹ᵁ V) = V) : chartMove A 0 h = 𝟙 _ := by
  rw [← cancel_mono V.ι,chartMove,Scheme.Hom.resLE_comp_ι,translate_zero,Category.comp_id,Category.id_comp]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
