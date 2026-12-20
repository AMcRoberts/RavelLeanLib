/- Ravel Project, various models
Flatness of the actual global projection, from freeness of translations. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FreeTranslation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem fixed_section_of_ideal {X : Scheme.{0}} [IsAffine X] (base : X ⟶ ClosedBase)
    [LocallyOfFiniteType base] (t : X ⟶ X)
    (I : Ideal Γ(X, ⊤)) (ne : I ≠ ⊤) (diff : ∀ a, a - t.appTop.hom a ∈ I) :
    ∃ z : ClosedBase ⟶ X, z ≫ base = 𝟙 _ ∧ z ≫ t = z := by
  let B := Γ(X, ⊤)
  let r : B ⟶ CommRingCat.of (B ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have e : t.appTop ≫ r = r := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (Ideal.Quotient.eq.mpr (diff a)).symm
  let v := Spec.map r ≫ inv X.toSpecΓ
  have h : v ≫ t = v := by
    rw [← cancel_mono X.toSpecΓ,Category.assoc,Scheme.toSpecΓ_naturality,
      show v ≫ X.toSpecΓ = Spec.map r by simp [v],← Category.assoc,
      show v ≫ X.toSpecΓ = Spec.map r by simp [v],← Spec.map_comp,e]
  have := IsClosedImmersion.spec_of_surjective r Ideal.Quotient.mk_surjective
  have : LocallyOfFiniteType (v ≫ base) := by unfold v; infer_instance
  have : JacobsonSpace ↥(Spec (CommRingCat.of (B ⧸ I))) :=
    LocallyOfFiniteType.jacobsonSpace (v ≫ base)
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ne
  obtain ⟨w⟩ := (inferInstance : Nonempty (PrimeSpectrum (B ⧸ I)))
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints
    (Z := (Set.univ : Set ↥(Spec (CommRingCat.of (B ⧸ I)))))
    ⟨w,Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint (v ≫ base) z hz ≫ v,
    by rw [Category.assoc,pointOfClosedPoint_comp],by rw [Category.assoc,h]⟩

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

theorem move_free (g : orbitKernel A d.basis H n) (z : ClosedBase ⟶ totalSpace A)
    (base : z ≫ totalBase A = 𝟙 _) (fixed : z ≫ totalMove A d.basis H n g = z) : g = 0 := by
  let y : closedOrigin ⟶ totalObject A := Over.homMk z base
  obtain ⟨x,hx⟩ := ordered_surj A y
  have e : (orderedPoint A x).left = z := congrArg (fun t => t.left) hx
  have eq : x + g.val = x := by
    apply ordered_inj A
    apply Over.OverMorphism.ext
    rw [← ordered_translate A d.basis H n x g,e,fixed]
  exact Subtype.ext (add_left_cancel (eq.trans (add_zero x).symm))

theorem chart_free (U : Box A) :
    letI := deckAction A d.basis H n (pre_stable (p := p) A n U.val)
    ∀ g : deckGroup A d.basis H n, g ≠ 1 →
      differenceIdeal (chartRing A (prePatches A U.val (p^n))) g = ⊤ := by
  let := deckAction A d.basis H n (pre_stable (p := p) A n U.val)
  have aff : IsAffine (chartSpace A (preBox A (p^n) U)) := upstairs_affine A d n U
  intro g ne
  classical
  by_contra bad
  let j := enter A (p^n) U
  let t := (onFour A d.basis H n (pre_stable (p := p) A n U.val) g.toAdd).left
  have : LocallyOfFiniteType (j ≫ totalBase A) := by unfold j; infer_instance
  obtain ⟨z,base,fixed⟩ := fixed_section_of_ideal (j ≫ totalBase A) t _ bad
    (fun a => Ideal.subset_span ⟨a,rfl⟩)
  apply ne
  have h : (z ≫ j) ≫ totalMove A d.basis H n g.toAdd = z ≫ j := by
    rw [Category.assoc,← translate_enter,← Category.assoc,fixed]
  exact congrArg Multiplicative.ofAdd
    (move_free A d H n g.toAdd _ (by rw [Category.assoc]; exact base) h)

theorem local_flat (U : Box A) : Flat (localForward A d H n U) := by
  let h := pre_stable (p := p) A n U.val
  let := deckAction A d.basis H n h
  have : Finite (orbitKernel A d.basis H n) := kernel_finite A d.basis H n
  have := upstairs_affine A d n U
  let B := chartRing A (prePatches A U.val (p^n))
  let R := chartInvariants A d.basis H n h
  have proj : Module.Projective R B := free_projective (chart_free A d H n U)
  have fl : Flat (Spec.map (CommRingCat.ofHom R.subtype)) := by
    apply Flat.SpecMap_iff.mpr
    exact (RingHom.flat_algebraMap_iff (R := R) (S := B)).mpr inferInstance
  change Flat ((upstairs (p := p) A n U).toSpecΓ ≫ Spec.map (CommRingCat.ofHom R.subtype))
  infer_instance

theorem global_flat : Flat (globalForward A d H n) := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) (quotientCover A d H n)]
  intro U
  let e := (chart_cartesian A d H n U).flip.isoPullback
  have := local_flat A d H n U
  change Flat (pullback.snd (globalForward A d H n) (boxMap A d H n U))
  rw [show pullback.snd (globalForward A d H n) (boxMap A d H n U) =
    e.inv ≫ localForward A d H n U from (chart_cartesian A d H n U).flip.isoPullback_inv_snd.symm]
  infer_instance

theorem quotient_effective : EffectiveEpi (globalForward A d H n) := by
  have := global_flat A d H n
  have := global_finite A d H n
  have : Surjective (globalForward A d H n) := ⟨global_onto A d H n⟩
  infer_instance
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
