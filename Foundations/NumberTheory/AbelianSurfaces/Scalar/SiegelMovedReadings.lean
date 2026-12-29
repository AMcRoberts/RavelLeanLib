import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSurfaceReadings

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceMatch
open Betti ArithmeticDiagram FiniteSurvivalModularity Matrix AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Surface.Integral A p))
    (bad : Finset (Surface.Place ℚ))

private theorem scalar_eval {E : Type} [Field E] [NumberField E] {L : Subgroup (FinitePart E)} (t : FinitePart E)
    (central : ∀ k, t * k = k * t) [Fintype (Sheets L t)]
    (f : sections L) (g : Global E) :
    adelic L (sectionHecke L t f) g = adelic L f (g * (1,t)) := by
  have one : Function.Bijective (fun _ : Unit => (QuotientGroup.mk (1 : L) : Sheets L t)) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro j
    induction j using QuotientGroup.induction_on with
    | _ k =>
      refine ⟨(),?_⟩
      rw [QuotientGroup.eq,mem_overlap,mul_assoc,← central,inv_mul_cancel_left]
      exact (1⁻¹ * k : L).property
  rw [section_translation L t (fun _ : Unit => 1) one]
  simp only [Finset.sum_apply,Fintype.sum_unique,Subgroup.coe_one,one_mul]
  rfl

private theorem commute_eigen {G H : Type} [Group G] [Group H]
    (t y : H) (ct : ∀ k, t*k = k*t) (F : G × H → ℂ) (c : ℂ)
    (eig : ∀ g, F (g * (1,t)) = c * F g) (g : G × H) :
    F (g * (1,t) * (1,y)) = c * F (g * (1,y)) := by
  have e : ((1:G),t) * (1,y) = ((1:G),y) * (1,t) := Prod.ext rfl (ct y)
  rw [mul_assoc,e,← mul_assoc,eig]

set_option maxHeartbeats 30000 in
/-- Right translation preserves the central action even when the level changes. -/
private theorem transfer {E : Type} [Field E] [NumberField E] {L K : Subgroup (FinitePart E)} (f : sections L) (F : sections K)
    (t y : FinitePart E) (ct : ∀ k, t * k = k * t)
    [Fintype (Sheets L t)] [Fintype (Sheets K t)]
    (actual : adelic L f = rightRegular (Global E) (1,y) (adelic K F))
    (c : ℂ) (eig : sectionHecke K t F = c • F) : sectionHecke L t f = c • f := by
  have hv (g : Global E) : adelic K F (g * (1,t)) = c * adelic K F g := by
    rw [← scalar_eval t ct F g, eig, map_smul]
    rfl
  have tr (g : Global E) : adelic L f g = adelic K F (g * (1,y)) := congrFun actual g
  apply adelic_injective
  rw [map_smul]
  funext g
  exact (scalar_eval t ct f g).trans ((tr _).trans
    ((commute_eigen t y ct (adelic K F) c hv g).trans (congrArg (c * ·) (tr g).symm)))

set_option maxHeartbeats 20000 in
theorem moved_central {L : Subgroup (FinitePart ℚ)} (f : sections L) (y : FinitePart ℚ)
    (actual : adelic L f = rightRegular (Global ℚ) (1,y) (adelic principalFour thetaBase.val))
    (v : PlaceIndex p bad) [Fintype (Sheets L (heckeElement ℚ p bad (v,0)))] :
    sectionHecke L (heckeElement ℚ p bad (v,0)) f =
      Surface.complexRead p (integralReading A b bad (v,0)) • f := by
  let : Fintype (Sheets principalFour (heckeElement ℚ p bad (v,0))) :=
    @Fintype.ofFinite _ (four_sheets _)
  have ct : ∀ k, heckeElement ℚ p bad (v,0) * k = k * heckeElement ℚ p bad (v,0) := by
    have same : heckeElement ℚ p bad (v,0) = Central.scalar (localUniformizer ℚ v.val) := rfl
    rw [same]
    exact Central.scalar_comm _
  exact transfer f thetaBase.val _ y ct actual _ (actual_central A b bad v thetaBase.val)

theorem translated_central {Ix : Type} (a : Ix → FinitePart ℚ) (i : Ix)
    (v : PlaceIndex p bad)
    [Fintype (Sheets (translationLevel a) (heckeElement ℚ p bad (v,0)))] :
    sectionHecke (translationLevel a) (heckeElement ℚ p bad (v,0)) (thetaTranslate a i).val =
      Surface.complexRead p (integralReading A b bad (v,0)) • (thetaTranslate a i).val := by
  exact moved_central A b bad _ (a i) (thetaTranslate_eval a i) v

#print axioms moved_central
#print axioms translated_central
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceMatch
