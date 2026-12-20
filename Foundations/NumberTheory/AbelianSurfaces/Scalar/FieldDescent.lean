/- Ravel Project, various models
Descent of invariant morphisms from a scalar extension. Equality on all
local tests detects scheme morphisms without reducedness assumptions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.LocalConjugacy
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{0}}

theorem affine_local_ext [IsAffine Y] (a b : X ⟶ Y)
    (h : ∀ x, X.fromSpecStalk x ≫ a = X.fromSpecStalk x ≫ b) : a = b := by
  apply ext_of_isAffine
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  apply TopCat.Presheaf.section_ext X.sheaf ⊤
  intro x hx
  have e := congrArg (fun u => u ≫ Y.toSpecΓ) (h x)
  change (X.fromSpecStalk x ≫ a) ≫ Y.toSpecΓ = (X.fromSpecStalk x ≫ b) ≫ Y.toSpecΓ at e
  rw [Category.assoc,Category.assoc,Scheme.toSpecΓ_naturality a,Scheme.toSpecΓ_naturality b,
    ← Category.assoc,← Category.assoc,X.fromSpecStalk_toSpecΓ,
    ← Spec.map_comp,← Spec.map_comp] at e
  exact congrArg (fun m => m.hom s) (Spec.map_injective e)

theorem local_ext (a b : X ⟶ Y)
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] (u : Spec (CommRingCat.of R) ⟶ X),
      u ≫ a = u ≫ b) : a = b := by
  apply Scheme.hom_ext_of_forall
  intro x
  have same : a x = b x := by
    have he := h (X.presheaf.stalk x) (X.fromSpecStalk x)
    have w := congrArg (fun m => m (IsLocalRing.closedPoint (X.presheaf.stalk x))) he
    change a (X.fromSpecStalk x (IsLocalRing.closedPoint (X.presheaf.stalk x))) = b (X.fromSpecStalk x (IsLocalRing.closedPoint (X.presheaf.stalk x))) at w
    rwa [Scheme.fromSpecStalk_closedPoint] at w
  obtain ⟨V,aff,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (show a x ∈ (⊤ : Y.Opens) from Set.mem_univ _)
  let U := a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ V
  refine ⟨U,⟨hv,show b x ∈ V by rwa [← same]⟩,?_⟩
  let f := a.resLE V U inf_le_left
  let g := b.resLE V U inf_le_right
  have ef : f ≫ V.ι = U.ι ≫ a := Scheme.Hom.resLE_comp_ι _ _
  have eg : g ≫ V.ι = U.ι ≫ b := Scheme.Hom.resLE_comp_ι _ _
  have : IsAffine V.toScheme := aff
  have eq : f = g := by
    apply affine_local_ext
    intro t
    rw [← cancel_mono V.ι,Category.assoc,Category.assoc,ef,eg,← Category.assoc,← Category.assoc]
    exact h (U.toScheme.presheaf.stalk t) _
  rw [← ef,← eg,eq]

abbrev numberBase (L : IntermediateField ℚ Closure) := Spec (CommRingCat.of L)
variable {L : IntermediateField ℚ Closure} {T : Scheme.{0}}
  {q : X ⟶ T} {x : X ⟶ ClosedBase} {t : T ⟶ numberBase L}
  (cart : IsPullback q x t (fieldExtension L))

include cart in
theorem extension_cover : Flat q ∧ Surjective q ∧ QuasiCompact q :=
  ⟨MorphismProperty.of_isPullback (P := @Flat) cart.flip (fieldFlat L),
   MorphismProperty.of_isPullback (P := @Surjective) cart.flip (fieldSurj L),
   MorphismProperty.of_isPullback (P := @QuasiCompact) cart.flip
     (inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom L.val.toRingHom))))⟩

include cart in
theorem descend_field_map (f : X ⟶ Y)
    (inv : ∀ (Z : Scheme.{0}) (a b : Z ⟶ X) (g : L.fixingSubgroup),
      a ≫ q = b ≫ q → b ≫ x = a ≫ x ≫ baseMotion g.val → a ≫ f = b ≫ f) :
    ∃! r : T ⟶ Y, q ≫ r = f := by
  obtain ⟨flat,sur,qc⟩ := extension_cover cart
  have test {Z : Scheme.{0}} (a b : Z ⟶ X) (h : a ≫ q = b ≫ q) : a ≫ f = b ≫ f := by
    apply local_ext
    intro R _ _ u
    have eq : (u ≫ a) ≫ q = (u ≫ b) ≫ q := by rw [Category.assoc,Category.assoc,h]
    have he : ((u ≫ a) ≫ x) ≫ fieldExtension L = ((u ≫ b) ≫ x) ≫ fieldExtension L := by
      rw [Category.assoc _ x,Category.assoc _ x,← cart.w,← Category.assoc (u ≫ a),
        ← Category.assoc (u ≫ b),eq]
    obtain ⟨g,hg⟩ := spec_local_conjugate L _ _ he
    rw [← Category.assoc u,← Category.assoc u]
    exact inv _ _ _ g eq (hg.trans (Category.assoc _ _ _))
  exact ⟨_,EffectiveEpi.fac q f test,fun r hr =>
    (cancel_epi q).mp (hr.trans (EffectiveEpi.fac _ _ test).symm)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
