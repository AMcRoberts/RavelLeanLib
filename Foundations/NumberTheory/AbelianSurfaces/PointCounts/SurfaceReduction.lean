import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfacePointCounts

/-! Smoothness outside finitely many residue characteristics. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped CategoryTheory.MonObj nonZeroDivisors
noncomputable section

def genericMap : base ℚ ⟶ Z := Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))

instance : Flat genericMap := by
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ))

instance : IsPreimmersion genericMap :=
  IsPreimmersion.of_isLocalization (nonZeroDivisors ℤ)

set_option backward.isDefEq.respectTransparency.types false in
theorem stalk_iso {X Y : Scheme} (f : X ⟶ Y) [Flat f] [IsPreimmersion f] (x : X) :
    IsIso (f.stalkMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_,f.stalkMap_surjective x⟩
  algebraize [(f.stalkMap x).hom]
  have faithful : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  have law : (f.stalkMap x).hom.FaithfullyFlat := faithful
  exact law.injective

def smoothHere {X Y : Scheme} (f : X ⟶ Y) (x : X) : Prop :=
  (f.stalkMap x).hom.FormallySmooth

private theorem along_generic {X : Scheme} (f : X ⟶ Z)
    [LocallyOfFinitePresentation f] [Smooth (pullback.snd f genericMap)]
    (x : X) (hx : f x ∈ Set.range genericMap) : x ∈ f.smoothLocus := by
  have lift : x ∈ Set.range (pullback.fst f genericMap) := by
    rw [Scheme.Pullback.range_fst]
    exact hx
  obtain ⟨z,rfl⟩ := lift
  let a := pullback.fst f genericMap
  let b := pullback.snd f genericMap
  have ha := stalk_iso a z
  have hg := stalk_iso genericMap (b z)
  have hb : smoothHere b z := by
    change (b.stalkMap z).hom.FormallySmooth
    rw [← Scheme.Hom.mem_smoothLocus,Scheme.Hom.smoothLocus_eq_top]
    exact Set.mem_univ _
  have both : smoothHere (b ≫ genericMap) z := by
    unfold smoothHere at hb ⊢
    rw [Scheme.Hom.stalkMap_comp]
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      (genericMap.stalkMap (b z)) (b.stalkMap z)).mpr hb
  have eq : a ≫ f = b ≫ genericMap := pullback.condition
  rw [← eq] at both
  unfold smoothHere at both
  rw [Scheme.Hom.stalkMap_comp] at both
  exact (RingHom.FormallySmooth.respectsIso.cancel_right_isIso
    (f.stalkMap (a z)) (a.stalkMap z)).mp both

theorem integer_support (s : Set (PrimeSpectrum ℤ)) (hs : IsConstructible s)
    (x : PrimeSpectrum ℤ) (hx : x.asIdeal = ⊥) (miss : x ∉ s) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ v ∈ s, d ∈ v.asIdeal := by
  induction s, hs using IsConstructible.induction_of_isTopologicalBasis
      _ (PrimeSpectrum.isTopologicalBasis_basic_opens (R := ℤ)) with
  | isCompact_basis i => exact PrimeSpectrum.isCompact_basicOpen _
  | sdiff i t ht =>
    by_cases hi : i = 0
    · subst i
      exact ⟨1,one_ne_zero,fun v hv => (hv.1 (Ideal.zero_mem _)).elim⟩
    have mem : x ∈ ⋃ j ∈ t, (PrimeSpectrum.basicOpen j : Set (PrimeSpectrum ℤ)) := by
      by_contra h
      apply miss
      exact ⟨show i ∉ x.asIdeal by rw [hx]; exact hi,h⟩
    obtain ⟨j,hj,hj'⟩ := Set.mem_iUnion₂.mp mem
    refine ⟨j,fun e => hj' (e.symm ▸ Ideal.zero_mem _),?_⟩
    intro v hv
    by_contra ne
    exact hv.2 (Set.mem_iUnion₂.mpr ⟨j,hj,ne⟩)
  | union u hu v hv a b =>
    obtain ⟨i,hi,di⟩ := a (fun e => miss (Or.inl e))
    obtain ⟨j,hj,dj⟩ := b (fun e => miss (Or.inr e))
    refine ⟨i*j,mul_ne_zero hi hj,?_⟩
    rintro w (hw|hw)
    · exact w.asIdeal.mul_mem_right _ (di w hw)
    exact w.asIdeal.mul_mem_left _ (dj w hw)

variable {A : Over (base ℚ)} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (M : Model A)

theorem generic_smooth : Smooth (pullback.snd M.π genericMap) := by
  let : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  have smooth : Smooth A.hom := smooth_of_grpObj A.hom
  let e := (Over.forget (base ℚ)).mapIso M.generic
  have eq : e.hom ≫ A.hom = pullback.snd M.π genericMap := M.generic.hom.w
  rw [← eq]
  exact @smooth_comp _ _ e.hom _ A.hom inferInstance smooth

attribute [local instance] Model.finiteType Model.compact

theorem smooth_away :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x : M.X, d ∉ (M.π x : PrimeSpectrum ℤ).asIdeal →
      x ∈ M.π.smoothLocus := by
  have loc : IsLocallyNoetherian M.X := LocallyOfFiniteType.isLocallyNoetherian M.π
  have noeth : IsNoetherian M.X := { }
  have con : IsConstructible (M.π.smoothLocus : Set M.X) :=
    (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible M.π.smoothLocus.2
  let bad := M.π '' (M.π.smoothLocus : Set M.X)ᶜ
  have image : IsConstructible bad := M.π.isConstructible_image con.compl
  let u : PrimeSpectrum ℚ := ⟨⊥,inferInstance⟩
  let z : PrimeSpectrum ℤ := genericMap u
  have hz : z.asIdeal = ⊥ := by
    ext r
    change (algebraMap ℤ ℚ r = 0) ↔ r = 0
    simp
  have good := generic_smooth M
  have miss : z ∉ bad := by
    rintro ⟨x,hx,eq⟩
    exact hx (along_generic M.π x ⟨u,eq.symm⟩)
  obtain ⟨d,ne,cover⟩ := integer_support bad image z hz miss
  refine ⟨d,ne,fun x hx => ?_⟩
  by_contra h
  exact hx (cover _ ⟨x,h,rfl⟩)

theorem base_change_smooth {X Y T : Scheme} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (g : T ⟶ Y)
    (ok : ∀ x : X, f x ∈ Set.range g → x ∈ f.smoothLocus) :
    Smooth (pullback.snd f g) := by
  let U := f.smoothLocus
  have res : Smooth (U.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => x.property
  have full : Surjective (pullback.snd U.ι (pullback.fst f g)) := by
    constructor
    intro x
    change x ∈ Set.range (pullback.snd U.ι (pullback.fst f g))
    rw [Scheme.Pullback.range_snd,Scheme.Opens.range_ι]
    apply ok
    exact ⟨pullback.snd f g x,by rw [← Scheme.Hom.comp_apply,← pullback.condition,
      Scheme.Hom.comp_apply]⟩
  let e := pullbackRightPullbackFstIso f g U.ι
  let i := pullback.snd U.ι (pullback.fst f g)
  have : IsIso i := (isIso_iff_isOpenImmersion_and_surjective i).mpr ⟨inferInstance,full⟩
  have eq : (inv i ≫ e.hom) ≫ pullback.snd (U.ι ≫ f) g = pullback.snd f g := by
    rw [Category.assoc,pullbackRightPullbackFstIso_hom_snd]
    exact IsIso.inv_hom_id_assoc i _
  rw [← eq]
  exact smooth_comp _ _

/-- One integer works simultaneously for every residue field and extension. -/
theorem smooth_fibres :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (K : Type) [Field K], (d : K) ≠ 0 →
      Smooth (pullback.snd M.π (Spec.map (CommRingCat.ofHom (algebraMap ℤ K)))) := by
  obtain ⟨d,ne,good⟩ := smooth_away M
  refine ⟨d,ne,?_⟩
  intro K inst h
  apply base_change_smooth
  rintro x ⟨y,hy⟩
  apply good
  rw [← hy]
  change (algebraMap ℤ K d) ∉ (y : PrimeSpectrum K).asIdeal
  have nz : algebraMap ℤ K d ≠ 0 := by simpa using h
  exact fun hd => (y : PrimeSpectrum K).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hd (isUnit_iff_ne_zero.mpr nz))

#print axioms smooth_fibres
#print axioms generic_smooth
#print axioms smooth_away
#print axioms along_generic
#print axioms integer_support
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
