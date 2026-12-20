/- Ravel Project, various models
Actual normalized quotient slopes from the analytic section laws. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitRegularity
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ShearGroup
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField MeasureTheory
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)
    {K : Subgroup (FinitePart F)} (f : analyticSections K) (op : IsOpen (K : Set (FinitePart F)))
    (r : Parabolic) (φ : Ambient F → ℂ)
    (η : Global F →* ℂ) (cη : Continuous η)
    (lift : ∀ y : Global F, φ (QuotientGroup.mk y) = adelic K f.val y⁻¹ / η y⁻¹)

theorem shear_char (a b t : ℝ) : η (shear hv a b t,1) = 1 :=
  horizontal_character hv .siegel η (t*a) (t*b)

include op cη lift in
theorem regular_slide (g : Global F) (a b : ℝ) :
    Continuous (Function.uncurry (slope r φ (slide hv g a b))) ∧
    ∀ s x, HasDerivAt (fun t => sample r φ (slide hv g a b t) x)
      (slope r φ (slide hv g a b) s x) s :=
  orbit_regular f op v (shear hv (-a) (-b)) (shear_add hv _ _)
    (fun w hw t => shear_other hv w hw _ _ t) (fun _ => norm_one _ rfl)
    (translation (upperPlane ((-a:ℝ):ℂ) ((-b:ℝ):ℂ)))
    (fun l c => shear_path hv l c _ _ 0) r φ η cη (shear_char hv η _ _) lift
    g _ (slide_inv hv g a b)

include op cη lift in
theorem regular_dilation (g : Global F) :
    Continuous (Function.uncurry (slope r φ (dilated hv g))) ∧
    ∀ s x, HasDerivAt (fun t => sample r φ (dilated hv g t) x)
      (slope r φ (dilated hv g) s x) s :=
  orbit_regular f op v (fun t => (expand hv t).1)
    (fun t s => congrArg Prod.fst (expand_add hv t s).symm)
    (expand_other hv) (fun _ => norm_one _ rfl) torusTangent (expand_path hv)
    r φ η cη (dilation_character hv η) lift g _ (dilated_inv hv g)

include lift in
theorem read_curve (g : Global F) (x : radical F r) (p : Global F) (k : Arch F)
    (inv : p⁻¹ = (k,1)*g⁻¹) (triv : η (k,1) = 1) :
    sample r φ p (QuotientGroup.mk x) =
      framedAt f (x.val⁻¹).1 (g⁻¹).1 (x.val⁻¹*g⁻¹).2 k / η (x.val⁻¹*g⁻¹) := by
  change φ (QuotientGroup.mk (p*x.val)) = _
  rw [lift,_root_.mul_inv_rev,inv,← mul_assoc]
  have e : η (x.val⁻¹ * (k,1) * g⁻¹) = η (x.val⁻¹*g⁻¹) := by
    rw [map_mul,map_mul,triv,mul_one,map_mul]
  have e1 : x.val⁻¹ * (k,1) * g⁻¹ = ((x.val⁻¹).1*k*(g⁻¹).1,(x.val⁻¹*g⁻¹).2) :=
    Prod.ext rfl (by simp)
  rw [e,e1]
  rfl

include lift in
theorem quotient_jet (g : Global F) (x : Orbit F r) :
    ∃ L : Frame →ₗ[ℂ] ℂ,
      let W := movingFrame (g⁻¹).1 v
      slope r φ (dilated hv g) 0 x = L (torusTangent * W) ∧
      slope r φ (slide hv g 1 0) 0 x = L (-(translation axis * W)) ∧
      slope r φ (slide hv g 0 1) 0 x = L (-(translation crossAxis * W)) ∧
      ∀ D : Plane, Dᴴ = -D → L (W*D) = -2 * trace D * sample r φ g x := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    let l := (x.val⁻¹).1
    let a := (g⁻¹).1
    let b := (x.val⁻¹*g⁻¹).2
    let c := η (x.val⁻¹*g⁻¹)
    obtain ⟨d,h,j,u⟩ := actual_jet hv f l a b
    have hs (i z : ℝ) :
        slope r φ (slide hv g i z) 0 (QuotientGroup.mk x) =
          d (translation (upperPlane ((-i:ℝ):ℂ) ((-z:ℝ):ℂ)) * movingFrame a v) / c := by
      unfold slope
      apply HasDerivAt.deriv
      apply ((j (-i) (-z)).div_const c).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun t => read_curve f r φ η lift g x _ _
        (slide_inv hv g i z t) (shear_char hv η _ _ _)
    refine ⟨c⁻¹ • d,?_,?_,?_,?_⟩
    · change _ = c⁻¹ * d (torusTangent * movingFrame a v)
      rw [mul_comm,← div_eq_mul_inv]
      apply HasDerivAt.deriv
      apply (h.div_const c).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun t => read_curve f r φ η lift g x _ _
        (dilated_inv hv g t) (dilation_character hv η t)
    · have e : translation (upperPlane ((-(1:ℝ)):ℂ) ((-(0:ℝ)):ℂ)) = -translation axis := by
        ext i j
        cases i <;> cases j <;> simp [translation,upperPlane,axis];
          rename_i i j; fin_cases i <;> fin_cases j <;> simp
      rw [hs,Complex.ofReal_neg,Complex.ofReal_neg,e,Matrix.neg_mul,div_eq_mul_inv,mul_comm]
      rfl
    · have e : translation (upperPlane ((-(0:ℝ)):ℂ) ((-(1:ℝ)):ℂ)) = -translation crossAxis := by
        ext i j
        cases i <;> cases j <;> simp [translation,upperPlane,crossAxis];
          rename_i i j; fin_cases i <;> fin_cases j <;> simp
      rw [hs,Complex.ofReal_neg,Complex.ofReal_neg,e,Matrix.neg_mul,div_eq_mul_inv,mul_comm]
      rfl
    · intro D hd
      have e : sample r φ g (QuotientGroup.mk x) = adelic K f.val (l*a,b) / c := by
        change φ (QuotientGroup.mk (g*x.val)) = _
        rw [lift,_root_.mul_inv_rev]
        rfl
      change c⁻¹ * d (movingFrame a v * D) = _
      rw [u D hd,e]; ring
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
