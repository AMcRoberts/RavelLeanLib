import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceChartMaps

/-! On the smooth locus, the integral transitions are open immersions. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped CategoryTheory.MonObj nonZeroDivisors Classical
noncomputable section

private theorem dominant : IsSchemeTheoreticallyDominant genericMap := by
  have dom : IsDominant genericMap := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap ℤ ℚ))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp
      (IsFractionRing.injective ℤ ℚ)]
    exact bot_le
  exact IsSchemeTheoreticallyDominant.of_isDominant _

private theorem cancel_generic {T X : Scheme} [IsAffine X] (π : T ⟶ Z) [Flat π]
    {a b : T ⟶ X} (agree : pullback.fst π genericMap ≫ a = pullback.fst π genericMap ≫ b) :
    a = b := by
  have := dominant
  let p := pullback.fst π genericMap
  have inj : Function.Injective p.appTop := p.app_injective ⊤
  let : Mono p.appTop := ConcreteCategory.mono_of_injective _ inj
  apply ext_of_isAffine
  apply (cancel_mono p.appTop).mp
  rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop]
  exact congrArg Scheme.Hom.appTop agree

namespace Atlas
variable {A : Over (base ℚ)} (a : Atlas A)

theorem chart_square (i : a.I) :
    IsPullback (a.lift i) (Spec.map (CommRingCat.ofHom (algebraMap ℚ (a.B i))))
      (a.π i) genericMap := by
  let : IsLocalization ((nonZeroDivisors ℤ).map (algebraMap ℤ (a.coord i))) (a.B i) :=
    a.coordLocal i
  apply isPullback_SpecMap_of_isPushout
  exact CommRingCat.isPushout_of_isLocalization (algebraMap ℤ (a.coord i))
    (algebraMap ℚ (a.B i)) (Subsingleton.elim _ _) (nonZeroDivisors ℤ)

instance smooth_base (i : a.I) : Smooth (a.π i) := by
  have al : IsLocalization.Away (a.d : ℤ) (awayRing a.d) := away_localization a.d a.positive
  have so : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap ℤ (awayRing a.d)))) := IsOpenImmersion.of_isLocalization (a.d : ℤ)
  have sc : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap (awayRing a.d) (a.coord i)))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (a.descends i).1)
  unfold π
  rw [IsScalarTower.algebraMap_eq ℤ (awayRing a.d) (a.coord i),CommRingCat.ofHom_comp,
    Spec.map_comp]
  exact smooth_comp _ _

theorem cancel_over_Q {i j : a.I} (h : a.U j ≤ a.U i) {T : Scheme} (x y : T ⟶ a.X j)
    (u : T ⟶ base ℚ) (eq : x ≫ a.π j = u ≫ genericMap)
    (same : x ≫ a.arrow h = y ≫ a.arrow h) : x = y := by
  have eq' : y ≫ a.π j = u ≫ genericMap := by
    rw [← eq,← a.triangle h,← Category.assoc,← Category.assoc,same]
  obtain ⟨b,hb,_⟩ := (a.chart_square j).exists_lift x u eq
  obtain ⟨c,hc,_⟩ := (a.chart_square j).exists_lift y u eq'
  rw [← hb,← hc,Category.assoc,Category.assoc,a.square h] at same
  have bc : b = c := (cancel_mono _).mp same
  rw [← hb,← hc,bc]

instance locallyNoetherianChart (i : a.I) : IsLocallyNoetherian (a.X i) :=
  LocallyOfFiniteType.isLocallyNoetherian (a.π i)

instance noetherianChart (i : a.I) : IsNoetherian (a.X i) := { }

instance arrowFp {i j : a.I} (h : a.U j ≤ a.U i) :
    LocallyOfFinitePresentation (a.arrow h) :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr (a.arrowFiniteType h)

theorem open_on {i j : a.I} (h : a.U j ≤ a.U i) (U : (a.X j).Opens)
    (inside : U ≤ (a.arrow h).smoothLocus) :
    IsOpenImmersion (U.ι ≫ a.arrow h) := by
  let f := U.ι ≫ a.arrow h
  have sm : Smooth f := by
    unfold f
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => inside x.property
  have mono : Mono f := by
    apply (mono_iff_fst_eq_snd (pullback.isLimit f f)).mpr
    let l := pullback.fst f f
    let r := pullback.snd f f
    change l = r
    apply (cancel_mono U.ι).mp
    let p := (l ≫ U.ι) ≫ a.π j
    apply cancel_generic p
    let b := pullback.fst p genericMap
    apply a.cancel_over_Q h _ _ (pullback.snd p genericMap)
    · rw [Category.assoc]
      exact pullback.condition
    rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc]
    exact congrArg (fun k => b ≫ k) (pullback.condition (f := f) (g := f))
  exact IsOpenImmersion.of_flat_of_mono f

theorem generic_transition {i j : a.I} (h : a.U j ≤ a.U i) (x : base (a.B j)) :
    a.lift j x ∈ (a.arrow h).smoothLocus := by
  let b := (a.chart j).hom ≫ A.left.homOfLE h ≫ (a.chart i).inv
  have sm : Smooth b := by unfold b; infer_instance
  have hl := stalk_iso (a.lift j) x
  have hr := stalk_iso (a.lift i) (b x)
  have hb : smoothHere b x := by
    change (b.stalkMap x).hom.FormallySmooth
    rw [← Scheme.Hom.mem_smoothLocus,Scheme.Hom.smoothLocus_eq_top]
    exact Set.mem_univ _
  have both : smoothHere (b ≫ a.lift i) x := by
    unfold smoothHere at hb ⊢
    rw [Scheme.Hom.stalkMap_comp]
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      ((a.lift i).stalkMap (b x)) (b.stalkMap x)).mpr hb
  have eq : a.lift j ≫ a.arrow h = b ≫ a.lift i := by
    unfold b
    rw [a.square,Category.assoc,Category.assoc]
  rw [← eq] at both
  unfold smoothHere at both
  rw [Scheme.Hom.stalkMap_comp] at both
  exact (RingHom.FormallySmooth.respectsIso.cancel_right_isIso
    ((a.arrow h).stalkMap (a.lift j x)) ((a.lift j).stalkMap x)).mp both

theorem opens_away {i j : a.I} (h : a.U j ≤ a.U i) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ U : (a.X j).Opens,
      (∀ x ∈ U, d ∉ (a.π j x : PrimeSpectrum ℤ).asIdeal) →
        IsOpenImmersion (U.ι ≫ a.arrow h) := by
  let V := (a.arrow h).smoothLocus
  have con : IsConstructible (V : Set (a.X j)) :=
    (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible V.2
  let bad := a.π j '' (V : Set (a.X j))ᶜ
  have image : IsConstructible bad := (a.π j).isConstructible_image con.compl
  let z : PrimeSpectrum ℤ := ⟨⊥,inferInstance⟩
  have miss : z ∉ bad := by
    rintro ⟨x,hx,e⟩
    have zero : (a.π j x : PrimeSpectrum ℤ).asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal e
    obtain ⟨y,rfl⟩ := a.range_lift j x zero
    exact hx (a.generic_transition h y)
  obtain ⟨d,ne,cover⟩ := integer_support bad image z rfl miss
  refine ⟨d,ne,fun U hu => a.open_on h U ?_⟩
  intro x hx
  by_contra failAt
  exact hu x hx (cover _ ⟨x,failAt,rfl⟩)

#print axioms opens_away
#print axioms chart_square
#print axioms smooth_base
#print axioms open_on
end Atlas
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
