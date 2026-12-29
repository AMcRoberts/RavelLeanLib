import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfacePointedRing
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceGeneric

/-! Attach an integral chart at the rational identity without changing
the generic fibre of the finite smooth atlas. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Classical CategoryTheory.MonObj
noncomputable section

abbrev toZ (X : Scheme.{0}) : X ⟶ Z := specZIsTerminal.from X

private theorem finite_ring {R : Type} [CommRing R] [Algebra.FiniteType ℤ R] :
    LocallyOfFiniteType (toZ (base R)) := by
  rw [specZIsTerminal.hom_ext (toZ (base R))
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ R)))]
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

private theorem finite_from_spec {R : CommRingCat} (π : Spec R ⟶ Z)
    (h : LocallyOfFiniteType π) : Algebra.FiniteType ℤ R := by
  rw [specZIsTerminal.hom_ext π (Spec.map (CommRingCat.ofHom (algebraMap ℤ R)))] at h
  exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h)

private theorem affine_point {Y : Scheme} [LocallyOfFiniteType (toZ Y)] (p : base ℚ ⟶ Y) :
    ∃ (R : CommRingCat) (a : Spec R ⟶ Y) (f : R →+* ℚ),
      Algebra.FiniteType ℤ R ∧ IsOpenImmersion a ∧
      Spec.map (CommRingCat.ofHom f) ≫ a = p := by
  let U := Y.affineCover
  let i := U.idx (p (IsLocalRing.closedPoint ℚ))
  have cover : Set.range p ⊆ (U.f i).opensRange := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map p.continuous).mem_open
      (U.f i).opensRange.2 (U.covers _)
  let e := (U.X i).isoSpec
  let a := e.inv ≫ U.f i
  let l := IsOpenImmersion.lift (U.f i) p cover
  let f := Spec.preimage (l ≫ e.hom)
  refine ⟨_,a,f.hom,?_,inferInstance,?_⟩
  · have ft : LocallyOfFiniteType (a ≫ toZ Y) := by unfold a; infer_instance
    exact finite_from_spec _ ft
  change Spec.map f ≫ _ = _
  rw [show Spec.map f = l ≫ e.hom from Spec.map_preimage _,Category.assoc]
  unfold a
  rw [Iso.hom_inv_id_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

private theorem overlap_chart {Y : Scheme} [LocallyOfFiniteType (toZ Y)] (p : base ℚ ⟶ Y) :
    ∃ (T H : Scheme) (l : T ⟶ Y) (r : T ⟶ H) (o : Z ⟶ H) (q : base ℚ ⟶ T),
      IsOpenImmersion l ∧ IsOpenImmersion r ∧ CompactSpace H ∧
      LocallyOfFiniteType (toZ H) ∧ q ≫ l = p ∧ q ≫ r = genericMap ≫ o ∧
      ∀ x : H, toZ H x ∈ Set.range genericMap → x ∈ Set.range r := by
  obtain ⟨R,a,f,ft,op,point⟩ := affine_point p
  obtain ⟨d,S,pos,fg,⟨g,eval⟩,loc⟩ := pointed_ring f
  let T := Localization.Away (d : R)
  let L := algebraMap R T
  let r := algebraMap S T
  have unit : IsUnit (f (d : R)) := by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne')
  let v : T →+* ℚ := IsLocalization.Away.lift (d : R) unit
  have left : v.comp L = f := IsLocalization.Away.lift_comp (d : R) unit
  have right : v.comp r = (algebraMap ℤ ℚ).comp g := by
    ext x
    change v (L x.val) = algebraMap ℤ ℚ (g x)
    exact (DFunLike.congr_fun left x.val).trans (eval x)
  refine ⟨base T,base S,Spec.map (CommRingCat.ofHom L) ≫ a,
    Spec.map (CommRingCat.ofHom r),Spec.map (CommRingCat.ofHom g),
    Spec.map (CommRingCat.ofHom v),?_,?_,inferInstance,finite_ring,?_,?_,?_⟩
  · have : IsOpenImmersion (Spec.map (CommRingCat.ofHom L)) :=
      IsOpenImmersion.of_isLocalization (d : R)
    infer_instance
  · exact IsOpenImmersion.of_isLocalization (d : S)
  · rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,left,point]
  · rw [genericMap,← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp,right]
  rintro x ⟨y,hy⟩
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap S T))
  rw [PrimeSpectrum.localization_away_comap_range T (d : S)]
  change (d : S) ∉ (x : PrimeSpectrum S).asIdeal
  have no : (d : ℤ) ∉ (genericMap y : PrimeSpectrum ℤ).asIdeal := by
    let w : PrimeSpectrum ℚ := y
    change algebraMap ℤ ℚ (↑d) ∉ w.asIdeal
    rw [Ideal.eq_bot_of_prime w.asIdeal,map_natCast]
    exact Nat.cast_ne_zero.mpr pos.ne'
  rw [hy,specZIsTerminal.hom_ext (toZ (base S))
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ S)))] at no
  change algebraMap ℤ S (↑d) ∉ (x : PrimeSpectrum S).asIdeal at no
  rwa [map_natCast] at no

set_option backward.isDefEq.respectTransparency false in
private theorem extend_point {Y : Scheme} [CompactSpace Y] [LocallyOfFiniteType (toZ Y)]
    (p : base ℚ ⟶ Y) :
    ∃ (X : Scheme) (u : Y ⟶ X) (o : Z ⟶ X), IsOpenImmersion u ∧ CompactSpace X ∧
      LocallyOfFiniteType (toZ X) ∧ p ≫ u = genericMap ≫ o ∧
      ∀ x : X, toZ X x ∈ Set.range genericMap → x ∈ Set.range u := by
  obtain ⟨T,H,l,r,o,q,ol,orr,cp,ft,hl,hr,full⟩ := overlap_chart p
  let F := span l r
  let X := colimit F
  let u : Y ⟶ X := colimit.ι F WalkingSpan.left
  let v : H ⟶ X := colimit.ι F WalkingSpan.right
  have sq : l ≫ u = r ≫ v :=
    (colimit.w F WalkingSpan.Hom.fst).trans (colimit.w F WalkingSpan.Hom.snd).symm
  have cover (x : X) : x ∈ Set.range u ∨ x ∈ Set.range v := by
    obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
    cases i with
    | none =>
      left
      exact ⟨l y,by rw [← Scheme.Hom.comp_apply,show l ≫ u = _ from colimit.w F WalkingSpan.Hom.fst]; exact hy⟩
    | some j =>
      cases j
      · exact Or.inl ⟨y,hy⟩
      · exact Or.inr ⟨y,hy⟩
  refine ⟨X,u,o ≫ v,inferInstance,?_,?_,?_,?_⟩
  · rw [← isCompact_univ_iff,← Set.eq_univ_of_forall (s := Set.range u ∪ Set.range v) cover]
    exact (isCompact_range u.continuous).union (isCompact_range v.continuous)
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
      (Scheme.IsLocallyDirected.openCover F)]
    intro i
    change WalkingSpan at i
    change LocallyOfFiniteType (colimit.ι F i ≫ toZ X)
    rw [specZIsTerminal.hom_ext (colimit.ι F i ≫ toZ X) (toZ (F.obj i))]
    cases i with
    | none =>
      change LocallyOfFiniteType (toZ T)
      rw [specZIsTerminal.hom_ext (toZ T) (l ≫ toZ Y)]
      infer_instance
    | some j =>
      cases j
      · exact inferInstanceAs (LocallyOfFiniteType (toZ Y))
      · exact ft
  · rw [← hl,Category.assoc,sq,← Category.assoc,hr,Category.assoc]
  intro x h
  rcases cover x with h' | ⟨y,rfl⟩
  · exact h'
  rw [← Scheme.Hom.comp_apply,specZIsTerminal.hom_ext (v ≫ toZ X) (toZ H)] at h
  obtain ⟨z,rfl⟩ := full y h
  exact ⟨l z,by rw [← Scheme.Hom.comp_apply,sq,Scheme.Hom.comp_apply]⟩

private theorem generic_extension {Y X : Scheme} (u : Y ⟶ X) [IsOpenImmersion u]
    (full : ∀ x : X, toZ X x ∈ Set.range genericMap → x ∈ Set.range u) :
    IsPullback (pullback.fst (toZ Y) genericMap ≫ u) (pullback.snd (toZ Y) genericMap)
      (toZ X) genericMap := by
  let p := pullback.fst (toZ X) genericMap
  let q := pullback.snd (toZ X) genericMap
  have hu : u ≫ toZ X = toZ Y := specZIsTerminal.hom_ext _ _
  have cover : Set.range p ⊆ u.opensRange := by
    rintro _ ⟨x,rfl⟩
    exact full _ ⟨q x,by rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,pullback.condition]⟩
  let l := IsOpenImmersion.lift u p cover
  have lu : l ≫ u = p := IsOpenImmersion.lift_fac _ _ _
  have h : l ≫ toZ Y = q ≫ genericMap := by
    rw [← hu,← Category.assoc,lu]; exact pullback.condition
  let i := pullback.fst (toZ Y) genericMap
  let j := pullback.snd (toZ Y) genericMap
  have h' : (i ≫ u) ≫ toZ X = j ≫ genericMap := by
    rw [Category.assoc,hu]; exact pullback.condition
  let F := pullback.lift (i ≫ u) j h'
  let G := pullback.lift l q h
  have Fp : F ≫ p = i ≫ u := pullback.lift_fst _ _ _
  have Fq : F ≫ q = j := pullback.lift_snd _ _ _
  have Gi : G ≫ i = l := pullback.lift_fst _ _ _
  have Gj : G ≫ j = q := pullback.lift_snd _ _ _
  have FG : F ≫ G = 𝟙 _ := by
    apply pullback.hom_ext
    · change (F ≫ G) ≫ i = 𝟙 _ ≫ i
      rw [Category.assoc,Gi,Category.id_comp,← cancel_mono u,Category.assoc,lu,Fp]
    change (F ≫ G) ≫ j = 𝟙 _ ≫ j
    rw [Category.assoc,Gj,Fq,Category.id_comp]
  have GF : G ≫ F = 𝟙 _ := by
    apply pullback.hom_ext
    · change (G ≫ F) ≫ p = 𝟙 _ ≫ p
      rw [Category.assoc,Fp,← Category.assoc,Gi,lu,Category.id_comp]
    change (G ≫ F) ≫ q = 𝟙 _ ≫ q
    rw [Category.assoc,Fq,Gj,Category.id_comp]
  exact IsPullback.of_iso_pullback ⟨h'⟩ ⟨F,G,FG,GF⟩ Fp Fq


open MonObj MonoidalCategory CartesianMonoidalCategory

/-- The chosen section restricts to the given identity on the generic fibre. -/
def Model.Pointed {A : Over (base ℚ)} [GrpObj A] (M : Model A) : Prop :=
  (η[A]).left ≫ M.generic.inv.left ≫ pullback.fst M.π genericMap =
    genericMap ≫ M.origin

theorem pointed_model (A : Over (base ℚ)) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] : ∃ M : Model A, M.Pointed := by
  obtain ⟨a⟩ := integral_atlas A
  obtain ⟨d,ok⟩ := a.compatible
  let c : a.Cut := ⟨d,ok⟩
  let Y := a.glued c
  have sm : Smooth (toZ Y) := by
    rw [specZIsTerminal.hom_ext (toZ Y) (a.structureMap c)]
    exact a.smooth_glued c
  have h : IsPullback (a.rationalMap c) A.hom (toZ Y) genericMap := by
    rw [specZIsTerminal.hom_ext (toZ Y) (a.structureMap c)]
    exact a.rational_pullback c
  let unit : base ℚ ⟶ A.left := (η[A]).left
  obtain ⟨X,u,o,op,compact,ft,origin,cover⟩ := extend_point (unit ≫ a.rationalMap c)
  have pb : IsPullback (a.rationalMap c ≫ u) A.hom (toZ X) genericMap := by
    refine (generic_extension u cover).of_iso h.isoPullback.symm (.refl _) (.refl _) (.refl _)
      ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,Iso.eq_inv_comp,
        ← Category.assoc,h.isoPullback_hom_fst]
    · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,Iso.eq_inv_comp,h.isoPullback_hom_snd]
    · simp
    · simp
  let e : A ≅ (Over.pullback genericMap).obj (Over.mk (toZ X)) :=
    Over.isoMk pb.isoPullback pb.isoPullback_hom_snd
  refine ⟨⟨X,toZ X,ft,compact,o,specZIsTerminal.hom_ext _ _,e.symm⟩,?_⟩
  change unit ≫ pb.isoPullback.hom ≫ pullback.fst (toZ X) genericMap = genericMap ≫ o
  rw [pb.isoPullback_hom_fst,← Category.assoc,origin]

#print axioms pointed_model
#print axioms extend_point
#print axioms generic_extension
#print axioms affine_point
#print axioms overlap_chart
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
