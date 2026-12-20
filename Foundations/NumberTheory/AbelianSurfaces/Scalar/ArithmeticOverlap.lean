/- Ravel Project, various models
The restrictions on number-field rings and their Cartesian squares. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticChart
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (L : IntermediateField ℚ Closure)
instance fieldFlat : Flat (fieldExtension L) := by
  apply Flat.SpecMap_iff.mpr
  exact (RingHom.flat_algebraMap_iff (R := L) (S := Closure)).mpr inferInstance
instance fieldSurj : Surjective (fieldExtension L) :=
  ⟨Function.surjective_to_subsingleton (α := ClosedBase) (β := Spec (CommRingCat.of L)) _⟩

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
  (n : ℕ) {U V W : QBox A}
local notation "H" => L.fixingSubgroup

instance chartFlat (U : QBox A) : Flat (arithProjection A d L n U) :=
  MorphismProperty.of_isPullback (P := @Flat) (effective_chart A d L n U).flip inferInstance
instance chartOnto (U : QBox A) : Surjective (arithProjection A d L n U) :=
  MorphismProperty.of_isPullback (P := @Surjective) (effective_chart A d L n U).flip inferInstance
instance chartEpi (U : QBox A) : Epi (arithProjection A d L n U) :=
  Flat.epi_of_flat_of_surjective _

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem extend_le (e : U ≤ V) : extendBox A U ≤ extendBox A V :=
  show ∀ i, ratPatch A (U.val i) ≤ ratPatch A (V.val i) from fun i _ h => e i h

abbrev geoArrow (e : U ≤ V) :=
  downMap A d (H) n (homOfLE (extend_le A e))
abbrev upstairsArrow (m : ℕ) (e : U ≤ V) :=
  sourceArrow A m (homOfLE (extend_le A e))

theorem restrict_motion (m : ℕ) (e : U ≤ V) (g : Galois) :
    fieldChart A U m g ≫ upstairsArrow A m e =
      upstairsArrow A m e ≫ fieldChart A V m g := by
  rw [← cancel_mono (rationalEnter A V m),Category.assoc,Category.assoc,field_enter]
  have h : upstairsArrow A m e ≫ rationalEnter A V m = rationalEnter A U m :=
    enter_comp A m (homOfLE (extend_le A e))
  rw [h,field_enter,← Category.assoc,h]

def geoRingMap (e : U ≤ V) : geoRing A d L n V →+* geoRing A d L n U :=
  let u := pre_stable (p := p) A n (extendBox A U).val
  let v := pre_stable (p := p) A n (extendBox A V).val
  letI := deckAction A d.basis (H) n u
  letI := deckAction A d.basis (H) n v
  let l := pre_le A (p^n) (show (extendBox A U).val ≤ (extendBox A V).val from extend_le A e)
  fixedArrow _ (chart_equivariant A d.basis (H) n u v l)

theorem geoArrow_eq (e : U ≤ V) : geoArrow L A d n e =
    Spec.map (CommRingCat.ofHom (geoRingMap L A d n e)) := by
  have := upstairs_affine A d n (extendBox A U)
  exact chart_fixed_map A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val)
    (pre_stable (p := p) A n (extendBox A V).val)
    (pre_le A (p^n) (show (extendBox A U).val ≤ (extendBox A V).val from extend_le A e))

def arithRingMap (e : U ≤ V) : arithRing A d L n V →+* arithRing A d L n U :=
  ((geoRingMap L A d n e).comp (arithRing A d L n V).subtype).codRestrict _ (by
    intro x g
    apply Subtype.ext
    have h : (fieldChart A V (p^n) g.val).appTop.hom x.val.val = x.val.val :=
      congrArg Subtype.val (x.property g)
    exact (congrArg (fun t => t.appTop.hom x.val.val) (restrict_motion A (p^n) e g.val)).trans
      (congrArg (upstairsArrow A (p^n) e).appTop.hom h))

def arithArrow (e : U ≤ V) := Spec.map (CommRingCat.ofHom (arithRingMap L A d n e))

theorem restriction_square (e : U ≤ V) :
    geoArrow L A d n e ≫ arithProjection A d L n V =
      arithProjection A d L n U ≫ arithArrow L A d n e := by
  rw [geoArrow_eq,arithProjection,arithProjection,arithArrow,← Spec.map_comp,← Spec.map_comp]
  rfl

theorem geo_comp (e : U ≤ V) :
    geoArrow L A d n e ≫ boxMap A d (H) n (extendBox A V) =
      boxMap A d (H) n (extendBox A U) := colimit.w (quotientDiagram A d (H) n) (homOfLE (extend_le A e))

theorem arith_over (e : U ≤ V) :
    arithArrow L A d n e ≫ arithBase A d L n V = arithBase A d L n U := by
  apply (cancel_epi (arithProjection A d L n U)).mp
  rw [← Category.assoc,← restriction_square,Category.assoc,(effective_chart A d L n V).w,
    (effective_chart A d L n U).w,← Category.assoc,← Category.assoc,geo_comp]

theorem arith_cartesian (e : U ≤ V) :
    IsPullback (geoArrow L A d n e) (arithProjection A d L n U)
      (arithProjection A d L n V) (arithArrow L A d n e) := by
  apply IsPullback.of_right _ (restriction_square L A d n e) (effective_chart A d L n V).flip
  rw [arith_over,← Category.assoc,geo_comp]
  exact (effective_chart A d L n U).flip

instance chartQC (U : QBox A) : QuasiCompact (arithProjection A d L n U) :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) (effective_chart A d L n U).flip
    (inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom L.val.toRingHom))))

instance arith_open (e : U ≤ V) : IsOpenImmersion (arithArrow L A d n e) :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (arith_cartesian L A d n e)
    ⟨⟨inferInstance,inferInstance⟩,chartQC L A d n V⟩ (down_open A d (H) n (homOfLE (extend_le A e)))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
