/- Ravel Project, various models
Descend the finite surjection from level zero, with its group law. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricTower
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj CategoryTheory.MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)
local notation "H" => L.fixingSubgroup
local notation "D" => arithObject A d L
local notation "πf" => fieldProjection A d L
local notation "q" => geoIsogeny A d (H) n

instance effective_projection (m : ℕ) : EffectiveEpi (πf m) := by
  obtain ⟨a,b,c⟩ := extension_cover (field_square A d L m)
  infer_instance

theorem descend_isogeny :
    ∃ j : D 0 ⟶ D n, (πf 0) ≫ j.left = (q).left ≫ πf n := by
  have inv (Z : Scheme.{0}) (a b : Z ⟶ orbitScheme A d (H) 0) (g : H)
      (e : a ≫ πf 0 = b ≫ πf 0)
      (w : b ≫ orbitBase A d (H) 0 = a ≫ orbitBase A d (H) 0 ≫ baseMotion g.val) :
      a ≫ (q).left ≫ πf n = b ≫ (q).left ≫ πf n := by
    have h : a ≫ orbitMotion A d (H) 0 g = b := by
      apply (field_square A d L 0).hom_ext
      · rw [Category.assoc,field_invariant,e]
      · rw [Category.assoc,motion_base,← w]
    rw [← h,Category.assoc a,← Category.assoc (orbitMotion _ _ _ _ _),
      geo_motion,Category.assoc (q).left,field_invariant]
  obtain ⟨j,e,_⟩ := descend_field_map (field_square A d L 0) ((q).left ≫ πf n) inv
  have h : j ≫ fieldModelBase A d L n = fieldModelBase A d L 0 := by
    apply (cancel_epi (πf 0)).mp
    rw [← Category.assoc,e,Category.assoc,(field_square A d L n).w,
      ← Category.assoc (q).left,show (q).left ≫ orbitBase A d (H) n = orbitBase A d (H) 0
        from (q).w,(field_square A d L 0).w]
  exact ⟨Over.homMk j h,e⟩

def arithIsogeny : D 0 ⟶ D n := (descend_isogeny A d L n).choose
local notation "j" => arithIsogeny A d L n
theorem isogeny_square : (πf 0) ≫ (j).left = (q).left ≫ πf n :=
  (descend_isogeny A d L n).choose_spec

theorem isogeny_basechange :
    IsPullback (q).left (πf 0) (πf n) (j).left := by
  apply IsPullback.of_right _ (isogeny_square A d L n).symm (field_square A d L n).flip
  rw [show (q).left ≫ orbitBase A d (H) n = orbitBase A d (H) 0 from (q).w,
    show (j).left ≫ fieldModelBase A d L n = fieldModelBase A d L 0 from (j).w]
  exact (field_square A d L 0).flip

theorem lift_isogeny {T : FieldVariety L} (x : T ⟶ D 0) :
    baseLift A d L n T (x ≫ j) = baseLift A d L 0 T x ≫ q := by
  apply Over.OverMorphism.ext
  apply (field_square A d L n).hom_ext
  · rw [lift_projection,Over.comp_left,Over.comp_left,Category.assoc _ (q).left,
      ← isogeny_square,← Category.assoc _ (πf 0),lift_projection,Category.assoc]
  · exact (baseLift A d L n T (x ≫ j)).w.trans (baseLift A d L 0 T x ≫ q).w.symm

theorem descent_mul {T : FieldVariety L} (x y : T ⟶ D 0) :
    (x*y) ≫ j = (x ≫ j)*(y ≫ j) := by
  apply (testEquiv A d L n T).injective
  apply Subtype.ext
  change baseLift A d L n T _ = baseLift A d L n T _
  rw [lift_isogeny,lift_mul,lift_mul,lift_isogeny,lift_isogeny,MonObj.mul_comp]

instance arithmetic_hom : IsMonHom (j) where
  one_hom := by
    have h := descent_mul A d L n η[D 0] η[D 0]
    rw [MonObj.one_eq_one,one_mul] at h
    have z := mul_left_cancel ((mul_one _).trans h)
    rw [MonObj.one_eq_one,MonObj.one_eq_one]; exact z.symm
  mul_hom := by
    have h := descent_mul A d L n (fst (D 0) (D 0)) (snd (D 0) (D 0))
    simp only [CategoryTheory.Hom.mul_def,lift_fst_snd,Category.id_comp,← lift_map] at h
    exact h

instance arithmetic_surj : Surjective (j).left := by
  obtain ⟨_,s,_⟩ := extension_cover (field_square A d L n)
  have : Surjective (πf 0 ≫ (j).left) := by rw [isogeny_square]; infer_instance
  exact Surjective.of_comp (πf 0) _

theorem flat_field_descent : MorphismProperty.DescendsAlong (@Flat : MorphismProperty Scheme.{0})
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  apply HasRingHomProperty.descendsAlong_flat (Q := RingHom.Flat)
  refine .mk _ RingHom.Flat.respectsIso fun R S T _ _ _ _ _ h h' => ?_
  rw [RingHom.flat_algebraMap_iff] at h' ⊢
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  exact Module.Flat.of_flat_tensorProduct R T S

instance arithmetic_flat : Flat (j).left := by
  have := flat_field_descent
  obtain ⟨a,b,c⟩ := extension_cover (field_square A d L n)
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (isogeny_basechange A d L n) ⟨⟨b,a⟩,c⟩
    (geo_flat A d (H) n)

instance arithmetic_finite : IsFinite (j).left := by
  let f := (j).left
  let g := (q).left
  let u := πf 0
  let v := πf n
  have h : IsPullback g u v f := isogeny_basechange A d L n
  have : IsProper (f ≫ (D n).hom) := by
    rw [show f ≫ (D n).hom = (D 0).hom from (j).w]; exact field_proper A d L 0
  have := field_separated (D n)
  have : IsProper f := IsProper.of_comp _ (D n).hom
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite f).mpr
    ⟨inferInstance,LocallyQuasiFinite.of_finite_preimage_singleton f (fun y => ?_)⟩
  have : Surjective v := (extension_cover (field_square A d L n)).2.1
  obtain ⟨z,rfl⟩ := v.surjective y
  have : IsFinite g := geo_finite A d (H) n
  apply ((g.finite_preimage_singleton z).image u).subset
  intro x hx
  obtain ⟨w,hw,hx'⟩ := Scheme.Pullback.exists_preimage_pullback (f := v) (g := f) z x
    (show f x = v z from hx).symm
  refine ⟨h.isoPullback.inv w,?_,?_⟩
  · change g _ = _
    exact (congrArg (fun t => t w) h.isoPullback_inv_fst).trans hw
  · exact (congrArg (fun t => t w) h.isoPullback_inv_snd).trans hx'

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
