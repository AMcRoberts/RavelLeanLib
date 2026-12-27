/- Ravel Project, various models
The deck character of a trivialized translation difference on the multiplication cover. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TranslationFrameRefinement
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TranslationTateForm
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.AlgebraicGeometry.Morphisms.Etale

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

noncomputable section

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

/-- The actual multiplication map reaches every scheme point. -/
theorem multiplication_surjective {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (n : ℕ) :
    Surjective (affineMap A (p ^ n) 0) := by
  have onto (k : ℕ) : Function.Surjective (fun x : Points A => p ^ k • x) := by
    induction k with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨z, hz⟩ := d.surjective y
      refine ⟨z, ?_⟩
      change p ^ (k + 1) • z = x
      change p • z = y at hz
      change p ^ k • y = x at hy
      rw [pow_succ, mul_smul, hz, hy]
  let f := affineMap A (p ^ n) 0
  have : IsFinite f := multiplication_finite A d n
  have closed : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have contains : Set.range (evaluate A) ⊆ Set.range f := by
    rintro z ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := onto n x
    change p ^ n • y = x at hy
    exact ⟨evaluate A y, by change affineMap A (p ^ n) 0 (evaluate A y) = _; rw [affine_on_point, add_zero, hy]⟩
  exact ⟨fun z => closure_minimal contains closed (by rw [(dense_eval A).closure_range]; trivial)⟩

/-- Two closed points of the multiplication cover are in one fibre exactly when
their difference is one of the actual torsion translations. -/
theorem multiplication_closed_fibre_iff (m : ℕ) (x y : Points A) :
    affineMap A m 0 (evaluate A x) = affineMap A m 0 (evaluate A y) ↔
      ∃ z : Points A, m • z = 0 ∧ translateG A z (evaluate A x) = evaluate A y := by
  rw [affine_on_point, affine_on_point, add_zero, add_zero]
  constructor
  · intro e
    have h := eval_inj A e
    refine ⟨y - x, by rw [smul_sub, h, sub_self], ?_⟩
    change affineMap A 1 (y - x) (evaluate A x) = _
    rw [affine_on_point, one_smul, add_comm x, sub_add_cancel]
  · rintro ⟨z, hz, e⟩
    change affineMap A 1 z (evaluate A x) = _ at e
    rw [affine_on_point, one_smul] at e
    rw [← eval_inj A e, smul_add, hz, add_zero]


private theorem translate_isIso (y : Points A) : IsIso (translateG A y) :=
  ⟨⟨translateG A (-y), by rw [translate_add, add_neg_cancel, translate_zero],
    by rw [translate_add, neg_add_cancel, translate_zero]⟩⟩

private theorem smoothLocus_post_iso {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso g] [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (f ≫ g)] :
    (f ≫ g).smoothLocus = f.smoothLocus := by
  ext x
  change x ∈ (f ≫ g).smoothLocus ↔ x ∈ f.smoothLocus
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp]
  change ((f.stalkMap x).hom.comp (g.stalkMap (f x)).hom).FormallySmooth ↔ _
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso (g.stalkMap (f x)) (f.stalkMap x)

private theorem smoothLocus_congr {X Y : Scheme} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (e : f = g) :
    f.smoothLocus = g.smoothLocus := by subst g; rfl

/-- Multiplication is smooth at the generic point and translation carries
that smooth locus across all closed points. -/
theorem multiplication_smooth {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (n : ℕ) :
    Smooth (affineMap A (p ^ n) 0) := by
  let X := baseExt A
  let f : X ⟶ X := affineMap A (p ^ n) 0
  have : IsFinite f := multiplication_finite A d n
  have : Surjective f := multiplication_surjective d n
  have : IsIntegral (baseExt A) :=
    GeometricallyIntegral.geometrically_isIntegral (f := A.hom)
      (K := Closure) geometricPoint.hom (forgetBase A) (projection A) (.of_hasPullback _ _)
  have : IsIntegral X := ‹IsIntegral (baseExt A)›
  have : IsProper (projection A) := projection_proper A
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (projection A)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (projection A)
  have e : f (genericPoint X) = genericPoint X := by
    apply ((genericPoint_spec X).eq _).symm
    convert (genericPoint_spec X).image f.continuous using 1
    rw [Set.image_univ, Set.range_eq_univ.mpr f.surjective, closure_univ]
  have gSmooth : genericPoint X ∈ f.smoothLocus := by
    let K := X.presheaf.stalk (f (genericPoint X))
    have hK : IsField K := Eq.mpr
      (congrArg (fun x => IsField (X.presheaf.stalk x)) e) (Field.toIsField X.functionField)
    let : Field K := hK.toField
    let : Field (X.presheaf.stalk (f (genericPoint X))) := this
    let scalar : Closure →+* K := ((Scheme.ΓSpecIso (.of Closure)).inv ≫
      (projection A).appTop ≫ X.presheaf.germ ⊤ (f (genericPoint X)) trivial).hom
    have : CharZero K := charZero_of_injective_ringHom scalar.injective
    have : CharZero (X.presheaf.stalk (f (genericPoint X))) := this
    rw [Scheme.Hom.mem_smoothLocus]
    let ρ := (f.stalkMap (genericPoint X)).hom
    let alg := ρ.toAlgebra
    have ft : @Algebra.EssFiniteType K X.functionField _ _ alg :=
      LocallyOfFiniteType.stalkMap f (genericPoint X)
    exact @Algebra.FormallySmooth.of_perfectField K X.functionField _ _ alg inferInstance ft
  obtain ⟨z, hz, cz⟩ := nonempty_inter_closedPoints
    ⟨genericPoint X, gSmooth⟩ f.smoothLocus.isOpen.isLocallyClosed
  obtain ⟨b, rfl⟩ := realize_closed A z cz
  apply f.smoothLocus_eq_top_iff.mp
  apply top_unique
  intro z _
  by_contra miss
  obtain ⟨w, hw, cw⟩ := nonempty_inter_closedPoints
    (Z := (f.smoothLocus : Set X)ᶜ) ⟨z, miss⟩ f.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨a, rfl⟩ := realize_closed A w cw
  let t := b - a
  have := translate_isIso t
  have := translate_isIso ((p ^ n) • t)
  have moved : translateG A t (evaluate A a) = evaluate A b := by
    change affineMap A 1 (b - a) (evaluate A a) = _
    rw [affine_on_point, one_smul, add_comm a, sub_add_cancel]
  have good : evaluate A a ∈ translateG A t ⁻¹ᵁ f.smoothLocus := by
    change translateG A t (evaluate A a) ∈ f.smoothLocus
    rwa [moved]
  have et : f ≫ translateG A ((p ^ n) • t) = translateG A t ≫ f :=
    translate_multiplication A (p ^ n) t
  rw [Scheme.Hom.preimage_smoothLocus_eq, ← smoothLocus_congr et, smoothLocus_post_iso] at good
  exact hw good

/-- The actual preimage of a downstairs chart under multiplication. -/
abbrev multiplicationChart (m : ℕ) (W : (baseExt A).Opens) :=
  (affineMap A m 0) ⁻¹ᵁ W

abbrev multiplicationOnChart (m : ℕ) (W : (baseExt A).Opens) :
    (multiplicationChart m W).toScheme ⟶ W.toScheme :=
  affineMap A m 0 ∣_ W

theorem multiplicationChart_stable (m : ℕ) (W : (baseExt A).Opens)
    (y : Points A) (hy : m • y = 0) :
    translateG A y ⁻¹ᵁ multiplicationChart m W = multiplicationChart m W := by
  change translateG A y ⁻¹ᵁ (affineMap A m 0 ⁻¹ᵁ W) = _
  rw [← Scheme.Hom.comp_preimage, translate_power A y hy]

abbrev multiplicationChartDeck (m : ℕ) (W : (baseExt A).Opens)
    (y : Points A) (hy : m • y = 0) :=
  chartMove A y (multiplicationChart_stable m W y hy)

private theorem multiplicationOnChart_base (m : ℕ) (W : (baseExt A).Opens) :
    multiplicationOnChart m W ≫ W.ι ≫ projection A =
      (multiplicationChart m W).ι ≫ projection A := by
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, affine_over]

theorem multiplicationOnChart_surjective {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : (baseExt A).Opens) : Surjective (multiplicationOnChart (p ^ n) W) := by
  let f := affineMap A (p ^ n) 0
  have onto := multiplication_surjective d n
  constructor
  intro z
  obtain ⟨x, hx⟩ := onto.surj (W.ι z)
  refine ⟨⟨x, ?_⟩, ?_⟩
  · change f x ∈ W
    rw [hx]
    exact z.property
  · apply Subtype.ext
    exact (morphismRestrict_base_coe f W _).trans hx

private theorem finite_smooth_domain_unramified {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain R] [IsDomain S] [CharZero R] [Module.Finite R S]
    [Algebra.Smooth R S] : Algebra.FormallyUnramified R S := by
  let S₀ := Localization.AtPrime (⊥ : Ideal S)
  have h₀ : Algebra.IsUnramifiedAt R (⊥ : Ideal S) := Algebra.isUnramifiedAt_bot
  let d := KaehlerDifferential.map R R S S₀
  have injective : Function.Injective d := by
    apply (IsLocalizedModule.injective_iff_isRegular (S := (⊥ : Ideal S).primeCompl) (f := d)).mpr
    intro s
    exact IsSMulRegular.of_ne_zero (M := Ω[S⁄R]) (fun h => s.property (by simpa [h]))
  have hs : Subsingleton Ω[S₀⁄R] := (Algebra.formallyUnramified_iff R S₀).mp h₀
  exact (Algebra.formallyUnramified_iff R S).mpr ⟨fun _ _ => injective (Subsingleton.elim _ _)⟩

/-- On the actual preimage of a nonempty affine open, multiplication is
finite étale. The finite smooth algebra has torsion-free differentials and
these vanish at the characteristic-zero generic point. -/
theorem multiplicationOnChart_etale {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : (baseExt A).Opens) (affine : IsAffineOpen W) [Nonempty W] :
    Etale (multiplicationOnChart (p ^ n) W) := by
  let f := affineMap A (p ^ n) 0
  let π := multiplicationOnChart (p ^ n) W
  have : IsFinite f := multiplication_finite A d n
  have : Smooth f := multiplication_smooth d n
  have : IsFinite π := inferInstanceAs (IsFinite (f ∣_ W))
  have : Smooth π := inferInstanceAs (Smooth (f ∣_ W))
  have : Surjective π := multiplicationOnChart_surjective d n W
  have : IsAffine W.toScheme := affine
  have : IsAffine (multiplicationChart (p ^ n) W).toScheme := affine.preimage f
  have : IsIntegral (baseExt A) :=
    GeometricallyIntegral.geometrically_isIntegral (f := A.hom)
      (K := Closure) geometricPoint.hom (forgetBase A) (projection A) (.of_hasPullback _ _)
  have : Nonempty (multiplicationChart (p ^ n) W).toScheme :=
    (π.surjective (Classical.choice ‹Nonempty W›)).nonempty
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsIntegral (multiplicationChart (p ^ n) W).toScheme :=
    isIntegral_of_isOpenImmersion (multiplicationChart (p ^ n) W).ι
  have : CharZero Γ(W.toScheme, ⊤) := by
    let s : Closure →+* Γ(W.toScheme, ⊤) := ((Scheme.ΓSpecIso (.of Closure)).inv ≫
      (W.ι ≫ projection A).appTop).hom
    exact charZero_of_injective_ringHom s.injective
  let f' := π.appTop.hom
  let := f'.toAlgebra
  have : Module.Finite Γ(W.toScheme, ⊤) Γ((multiplicationChart (p ^ n) W).toScheme, ⊤) :=
    π.finite_appTop
  have hs := (HasRingHomProperty.iff_of_isAffine (P := @Smooth) (f := π)).mp ‹Smooth π›
  have : Algebra.Smooth Γ(W.toScheme, ⊤) Γ((multiplicationChart (p ^ n) W).toScheme, ⊤) := hs
  apply (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := π)).mpr
  exact (RingHom.etale_iff_formallyUnramified_and_smooth f').mpr ⟨finite_smooth_domain_unramified, hs⟩

private theorem reduced_of_unramified_over_field {X : Scheme} {K : Type*} [Field K]
    (f : X ⟶ Spec (.of K)) [FormallyUnramified f] [LocallyOfFiniteType f] : IsReduced X := by
  let C := X.affineCover
  have each (i : C.I₀) : IsReduced (C.X i) := by
    have : IsAffine (C.X i) := inferInstance
    let g := C.f i ≫ f
    have : FormallyUnramified g := MorphismProperty.comp_mem _ _ _
      (inferInstanceAs (FormallyUnramified (C.f i))) ‹FormallyUnramified f›
    have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (C.f i ≫ f))
    let e := (Scheme.ΓSpecIso (.of K)).inv
    let g' := (e ≫ g.appTop).hom
    let := g'.toAlgebra
    have hg := (HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified) (f := g)).mp
      ‹FormallyUnramified g›
    have ht := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType) (f := g)).mp
      ‹LocallyOfFiniteType g›
    have : Algebra.FormallyUnramified K Γ(C.X i, ⊤) :=
      (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso e g.appTop).mpr hg
    have : Algebra.FiniteType K Γ(C.X i, ⊤) :=
      (RingHom.finiteType_respectsIso.cancel_left_isIso e g.appTop).mpr ht
    have : _root_.IsReduced Γ(C.X i, ⊤) :=
      Algebra.FormallyUnramified.isReduced_of_field K _
    exact isReduced_of_isAffine_isReduced (C.X i)
  exact IsReduced.of_openCover X C

/-- Multiplication is étale globally by the affine calculation at each point. -/
theorem multiplication_etale {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (n : ℕ) :
    Etale (affineMap A (p^n) 0) := by
  have : IsZariskiLocalAtTarget (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Etale.{0}) (Q := RingHom.Etale)
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Etale.{0})
  intro x
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : (baseExt A).Opens) from trivial)
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  exact ⟨U, hx, multiplicationOnChart_etale d n U hU⟩

private theorem geometricallyReduced_of_unramified {X Y : Scheme} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] : GeometricallyReduced f := by
  constructor
  intro K _ y Z u v pb
  have : FormallyUnramified v := MorphismProperty.of_isPullback pb ‹FormallyUnramified f›
  have : LocallyOfFiniteType v := MorphismProperty.of_isPullback pb ‹LocallyOfFiniteType f›
  exact reduced_of_unramified_over_field v

/-- The self-fibre product of the multiplication cover is reduced on these
charts, so equality on its closed points tests scheme morphisms. -/
theorem multiplicationOnChart_reducedPair {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : (baseExt A).Opens) :
    IsReduced (pullback (multiplicationOnChart (p ^ n) W) (multiplicationOnChart (p ^ n) W)) := by
  let π := multiplicationOnChart (p ^ n) W
  have : Etale (affineMap A (p ^ n) 0) := multiplication_etale d n
  have : Etale π := inferInstanceAs (Etale (affineMap A (p ^ n) 0 ∣_ W))
  have : GeometricallyReduced π := geometricallyReduced_of_unramified π
  have : IsIntegral (baseExt A) :=
    GeometricallyIntegral.geometrically_isIntegral (f := A.hom)
      (K := Closure) geometricPoint.hom (forgetBase A) (projection A) (.of_hasPullback _ _)
  have : IsProper (projection A) := projection_proper A
  have : IsLocallyNoetherian (baseExt A) := LocallyOfFiniteType.isLocallyNoetherian (projection A)
  have : IsLocallyNoetherian (multiplicationChart (p ^ n) W).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (multiplicationChart (p ^ n) W).ι
  exact inferInstanceAs (IsReduced (pullback π π))

/-- On the actual multiplication kernel pair, the two projections of a
geometric point differ by a deck translation. -/
theorem multiplicationChart_geometricPair (m : ℕ) (W : (baseExt A).Opens)
    (r : Spec (.of Closure) ⟶ pullback (multiplicationOnChart m W) (multiplicationOnChart m W))
    (hr : r ≫ pullback.fst _ _ ≫ (multiplicationChart m W).ι ≫ projection A = 𝟙 _) :
    ∃ (y : Points A) (hy : m • y = 0),
      r ≫ pullback.snd _ _ = (r ≫ pullback.fst _ _) ≫ multiplicationChartDeck m W y hy := by
  let π := multiplicationOnChart m W
  let V := multiplicationChart m W
  let u := (r ≫ pullback.fst π π) ≫ V.ι
  let v := (r ≫ pullback.snd π π) ≫ V.ι
  have hu : u ≫ projection A = 𝟙 _ := by simpa only [u, Category.assoc] using hr
  have eq : u ≫ affineMap A m 0 = v ≫ affineMap A m 0 := by
    calc
      _ = (r ≫ pullback.fst π π) ≫ π ≫ W.ι := by
        dsimp only [u]
        rw [Category.assoc, morphismRestrict_ι]
      _ = (r ≫ pullback.snd π π) ≫ π ≫ W.ι := by
        simp only [Category.assoc, pullback.condition_assoc]
      _ = _ := by
        dsimp only [v]
        rw [Category.assoc, morphismRestrict_ι]
        rfl
  have hv : v ≫ projection A = 𝟙 _ := by
    have e := congrArg (· ≫ projection A) eq
    simp only [Category.assoc, affine_over] at e
    exact e.symm.trans hu
  let a := descendPoint A u hu
  let b := descendPoint A v hv
  have ea : liftPoint A a = u := lift_descend A u hu
  have eb : liftPoint A b = v := lift_descend A v hv
  have en : m • a = m • b := by
    apply lift_inj A
    rw [← add_zero (m • a), ← add_zero (m • b)]
    simpa only [← affine_eval, ea, eb] using eq
  have killed : m • (b - a) = 0 := by rw [smul_sub, en, sub_self]
  refine ⟨b - a, killed, ?_⟩
  apply (cancel_mono V.ι).mp
  change v = ((r ≫ pullback.fst π π) ≫ multiplicationChartDeck m W (b - a) killed) ≫ V.ι
  rw [Category.assoc, show multiplicationChartDeck m W (b - a) killed ≫ V.ι =
    V.ι ≫ translateG A (b - a) from Scheme.Hom.resLE_comp_ι _ _, ← Category.assoc]
  change v = u ≫ affineMap A 1 (b - a)
  rw [← ea, affine_eval, one_smul, add_comm a, sub_add_cancel, eb]

/-- Invariant morphisms equalize the actual multiplication kernel pair when
that pair is reduced. The point calculation uses the deck translations. -/
theorem multiplicationChart_equalizes {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : (baseExt A).Opens) {Y : Scheme}
    (b : Y ⟶ Spec (.of Closure)) [IsSeparated b] [LocallyOfFiniteType b]
    (q : (multiplicationChart (p ^ n) W).toScheme ⟶ Y)
    (overBase : q ≫ b = (multiplicationChart (p ^ n) W).ι ≫ projection A)
    (fixed : ∀ y (hy : p ^ n • y = 0), multiplicationChartDeck (p ^ n) W y hy ≫ q = q)
    [IsReduced (pullback (multiplicationOnChart (p ^ n) W) (multiplicationOnChart (p ^ n) W))] :
    pullback.fst (multiplicationOnChart (p ^ n) W) (multiplicationOnChart (p ^ n) W) ≫ q =
      pullback.snd (multiplicationOnChart (p ^ n) W) (multiplicationOnChart (p ^ n) W) ≫ q := by
  let f := affineMap A (p ^ n) 0
  let π := multiplicationOnChart (p ^ n) W
  let V := multiplicationChart (p ^ n) W
  let l := pullback.fst π π
  let r := pullback.snd π π
  have : IsFinite f := multiplication_finite A d n
  have : IsFinite π := inferInstanceAs (IsFinite (f ∣_ W))
  have overEq : l ≫ V.ι ≫ projection A = r ≫ V.ι ≫ projection A := by
    rw [← multiplicationOnChart_base (p ^ n) W, ← Category.assoc, ← Category.assoc r,
      show l ≫ π = r ≫ π from pullback.condition]
  let base := l ≫ V.ι ≫ projection A
  have hbase : (l ≫ q) ≫ b = base := by rw [Category.assoc, overBase]
  have : IsProper (projection A) := projection_proper A
  have : LocallyOfFiniteType base := by dsimp [base, l, V]; infer_instance
  have : LocallyOfFiniteType ((l ≫ q) ≫ b) := hbase ▸ (‹LocallyOfFiniteType base› : _)
  apply ext_of_apply_eq b Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro z _ hz
    let a := pointOfClosedPoint base z hz
    have ha : a ≫ l ≫ V.ι ≫ projection A = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    obtain ⟨y, hy, eq⟩ := multiplicationChart_geometricPair (p ^ n) W a ha
    have e : a ≫ (l ≫ q) = a ≫ (r ≫ q) := by
      have e' := congrArg (· ≫ q) eq.symm
      simpa only [Category.assoc, fixed, l, r] using e'
    have ez := congrArg (fun h : Spec (.of Closure) ⟶ Y =>
      h (IsLocalRing.closedPoint Closure)) e
    have az : a (IsLocalRing.closedPoint Closure) = z :=
      pointOfClosedPoint_apply base z hz _
    change q (l z) = q (r z)
    rw [← az]
    exact ((Scheme.Hom.comp_apply a (l ≫ q) _).symm.trans ez).trans
      (Scheme.Hom.comp_apply a (r ≫ q) _)
  · simpa only [Category.assoc, overBase] using overEq

/-- A fixed section on the actual multiplication cover descends
uniquely to the downstairs open. -/
theorem multiplicationOnChart_descendSection {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : (baseExt A).Opens)
    (c : Γ((multiplicationChart (p ^ n) W).toScheme, ⊤))
    (fixed : ∀ y (hy : p ^ n • y = 0), (multiplicationChartDeck (p ^ n) W y hy).appTop c = c) :
    ∃! s : Γ(W.toScheme, ⊤), (multiplicationOnChart (p ^ n) W).appTop s = c := by
  let f := affineMap A (p ^ n) 0
  let V := multiplicationChart (p ^ n) W
  let π := multiplicationOnChart (p ^ n) W
  have : IsFinite f := multiplication_finite A d n
  have : IsFinite π := inferInstanceAs (IsFinite (f ∣_ W))
  have : Etale (affineMap A (p ^ n) 0) := multiplication_etale d n
  have : Etale π := inferInstanceAs (Etale (affineMap A (p ^ n) 0 ∣_ W))
  have : IsReduced (pullback π π) := multiplicationOnChart_reducedPair d n W


  have : Surjective π := multiplicationOnChart_surjective d n W
  let S := Spec (.of Closure)
  let g : V.toScheme ⟶ S := V.ι ≫ projection A
  let v : Unit → Γ(V.toScheme, ⊤) := fun _ => c
  let q := AffineSpace.homOfVector g v
  have qfixed (y : Points A) (hy : p ^ n • y = 0) :
      multiplicationChartDeck (p ^ n) W y hy ≫ q = q := by
    change _ ≫ AffineSpace.homOfVector g v = _
    rw [AffineSpace.comp_homOfVector, show multiplicationChartDeck (p ^ n) W y hy ≫ g = g
      from chart_over A y (multiplicationChart_stable _ _ _ hy)]
    congr 1
    funext i
    exact fixed y hy
  have : LocallyOfFinitePresentation (AffineSpace.over Unit S).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (AffineSpace Unit S ↘ S))
  have e : pullback.fst π π ≫ q = pullback.snd π π ≫ q :=
    multiplicationChart_equalizes d n W (AffineSpace.over Unit S).hom q
    (AffineSpace.homOfVector_over g v) qfixed
  have : EffectiveEpi π := inferInstance
  let r := EffectiveEpi.desc π q (fun g h eq => by
    let t := pullback.lift g h eq
    have he := congrArg (t ≫ ·) e
    simpa only [← Category.assoc, t, pullback.lift_fst, pullback.lift_snd] using he)
  have eq : π ≫ r = q := EffectiveEpi.fac _ _ _
  let s := r.appTop (AffineSpace.coord S ())
  have es : π.appTop s = c := by
    change π.appTop (r.appTop (AffineSpace.coord S ())) = _
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, eq,
      AffineSpace.homOfVector_appTop_coord]
  refine ⟨s, es, fun s' hs' => ?_⟩
  have : IsIntegral (baseExt A) :=
    GeometricallyIntegral.geometrically_isIntegral (f := A.hom)
      (K := Closure) geometricPoint.hom (forgetBase A) (projection A) (.of_hasPullback _ _)
  have : IsReduced W.toScheme := isReduced_of_isOpenImmersion W.ι
  have : IsDominant π := ⟨π.surjective.denseRange⟩
  have : IsSchemeTheoreticallyDominant π := .of_isDominant π
  exact π.app_injective ⊤ (hs'.trans es.symm)

/-- Invariants on a multiplication chart give exactly the downstairs
units, by descending both a unit and its inverse. -/
theorem multiplicationOnChart_descendUnit {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : (baseExt A).Opens)
    (c : Γ((multiplicationChart (p ^ n) W).toScheme, ⊤)ˣ)
    (fixed : ∀ y (hy : p ^ n • y = 0),
      Units.map (multiplicationChartDeck (p ^ n) W y hy).appTop.hom.toMonoidHom c = c) :
    ∃! s : Γ(W.toScheme, ⊤)ˣ,
      Units.map (multiplicationOnChart (p ^ n) W).appTop.hom.toMonoidHom s = c := by
  let π := multiplicationOnChart (p ^ n) W
  obtain ⟨s,hs,unique⟩ := multiplicationOnChart_descendSection d n W c.val
    (fun y hy => congrArg Units.val (fixed y hy))
  obtain ⟨t,ht,_⟩ := multiplicationOnChart_descendSection d n W (c⁻¹).val
    (fun y hy => congrArg Units.val (show
      Units.map (multiplicationChartDeck (p ^ n) W y hy).appTop.hom.toMonoidHom c⁻¹ = c⁻¹ by
        rw [map_inv, fixed y hy]))
  let q := π.appTop.hom
  have prod : q (s*t) = 1 := (q.map_mul s t).trans
    ((congrArg₂ (· * ·) hs ht).trans c.val_inv)
  have inv : s*t = 1 := by
    have h : q (s*t) = q 1 := prod.trans q.map_one.symm
    have : IsFinite (affineMap A (p ^ n) 0) := multiplication_finite A d n
    have : IsFinite π := inferInstanceAs (IsFinite (affineMap A (p ^ n) 0 ∣_ W))
    have : Surjective π := multiplicationOnChart_surjective d n W
    have : IsDominant π := ⟨π.surjective.denseRange⟩
    have : IsIntegral (baseExt A) :=
      GeometricallyIntegral.geometrically_isIntegral (f := A.hom)
        (K := Closure) geometricPoint.hom (forgetBase A) (projection A) (.of_hasPullback _ _)
    have : IsReduced W.toScheme := isReduced_of_isOpenImmersion W.ι
    have : IsSchemeTheoreticallyDominant π := .of_isDominant π
    exact π.app_injective ⊤ h
  refine ⟨⟨s,t,inv,(mul_comm t s).trans inv⟩, Units.ext hs, fun z hz => ?_⟩
  exact Units.ext (unique _ (congrArg Units.val hz))

namespace LineBundleFrames

private def topUnits {X : Scheme} (U : X.Opens) : Γ(X, U)ˣ →* Γ(U.toScheme, ⊤)ˣ :=
  Units.map U.topIso.inv.hom.toMonoidHom

private theorem topUnits_injective {X : Scheme} (U : X.Opens) : Function.Injective (topUnits U) :=
  Units.map_injective U.topIso.symm.commRingCatIsoToRingEquiv.injective

private theorem pullUnit_top {X : Scheme} (f : X ⟶ X) {U V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) (u : Γ(X, U)ˣ) :
    topUnits V (pullUnit f e u) =
      Units.map (f.resLE U V e).appTop.hom.toMonoidHom (topUnits U u) := by
  have square : f.appLE U V e ≫ V.topIso.inv =
      U.topIso.inv ≫ (f.resLE U V e).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  exact congrArg (fun r => Units.map r.hom.toMonoidHom u) square

/-- Invariant units descend in the open-section coordinates used by the
line-bundle cocycles. -/
theorem multiplicationPull_descendUnit {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : (baseExt A).Opens)
    (c : Γ(baseExt A, multiplicationChart (p ^ n) W)ˣ)
    (fixed : ∀ y (hy : p ^ n • y = 0),
      pullUnit (translateG A y) (multiplicationChart_stable (p ^ n) W y hy).ge c = c) :
    ∃ s : Γ(baseExt A, W)ˣ,
      pullUnit (affineMap A (p ^ n) 0) (V := W) le_rfl s = c := by
  let V := multiplicationChart (p ^ n) W
  have h (y : Points A) (hy : p ^ n • y = 0) :
      Units.map (multiplicationChartDeck (p ^ n) W y hy).appTop.hom.toMonoidHom (topUnits V c) =
        topUnits V c :=
    (pullUnit_top (translateG A y) (multiplicationChart_stable (p ^ n) W y hy).ge c).symm.trans
      (congrArg (topUnits V) (fixed y hy))
  obtain ⟨s,hs,_⟩ := multiplicationOnChart_descendUnit d n W (topUnits V c) h
  let s' := Units.map W.topIso.hom.hom.toMonoidHom s
  have hs' : topUnits W s' = s := by
    change Units.map (W.topIso.hom ≫ W.topIso.inv).hom.toMonoidHom s = _
    rw [Iso.hom_inv_id]
    rfl
  refine ⟨s', topUnits_injective V ?_⟩
  rw [pullUnit_top, Scheme.Hom.resLE_eq_morphismRestrict, hs']
  exact hs

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of units is injective on every open, including overlaps of
affine charts. -/
theorem multiplicationPull_injective {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : (baseExt A).Opens) :
    Function.Injective (pullUnit (affineMap A (p ^ n) 0) (V := W) le_rfl) := by
  let f := affineMap A (p ^ n) 0
  have : IsFinite f := multiplication_finite A d n
  have : Surjective f := multiplication_surjective d n
  have : IsDominant f := ⟨f.surjective.denseRange⟩
  have : IsIntegral (baseExt A) :=
    GeometricallyIntegral.geometrically_isIntegral (f := A.hom)
      (K := Closure) geometricPoint.hom (forgetBase A) (projection A) (.of_hasPullback _ _)
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  apply Units.map_injective
  intro u v e
  apply f.app_injective W
  change (f.app W).hom u = (f.app W).hom v
  rw [Scheme.Hom.app_eq_appLE]
  exact e

private theorem multiplicationPull_natural (m : ℕ) {U W : (baseExt A).Opens} (e : W ≤ U)
    (u : Γ(baseExt A, U)ˣ) :
    pullUnit (affineMap A m 0) (V := W) le_rfl (restrict e u) =
      restrict (by exact (Opens.map (affineMap A m 0).base).monotone e)
        (pullUnit (affineMap A m 0) (V := U) le_rfl u) := by
  apply Units.ext
  let f := affineMap A m 0
  change ((baseExt A).presheaf.map (homOfLE e).op ≫ f.appLE W _ le_rfl) u.val =
    (f.appLE U _ le_rfl ≫ (baseExt A).presheaf.map
      (homOfLE ((Opens.map f.base).monotone e)).op) u.val
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

private theorem pullOverlap_congr {X : Scheme} (f : X ⟶ X) {U V₁ V₂ W Z : X.Opens}
    (e : W = Z) (h₁ : W ≤ V₁) (h₂ : W ≤ V₂) (h : W ≤ f ⁻¹ᵁ U)
    (k₁ : Z ≤ V₁) (k₂ : Z ≤ V₂) (k : Z ≤ f ⁻¹ᵁ U)
    {s₁ : Γ(X, V₁)ˣ} {s₂ : Γ(X, V₂)ˣ} {a : Γ(X, U)ˣ}
    (eq : restrict h₁ s₁ = restrict h₂ s₂ * pullUnit f h a) :
    restrict k₁ s₁ = restrict k₂ s₂ * pullUnit f k a := by subst Z; exact eq

set_option backward.isDefEq.respectTransparency false in
/-- An invariant trivialization descends. The overlap equations follow by
injectivity of pullback on the actual preimages of the overlaps. -/
def descendMultiplicationTrivialization {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) {I : Type} {U : I → (baseExt A).Opens}
    (D : Cocycle U)
    (t : FrameIso ((D.pull (affineMap A (p ^ n) 0) (fun _ => le_rfl)).pow 0)
      (D.pull (affineMap A (p ^ n) 0) (fun _ => le_rfl)))
    (fixed : ∀ (y : Points A) (hy : p ^ n • y = 0) (i : I),
      pullUnit (translateG A y) (multiplicationChart_stable (p ^ n) (U i) y hy).ge
        (t.unit i) = t.unit i) : FrameIso (D.pow 0) D := by
  let h (i : I) := (multiplicationPull_descendUnit d n (U i)
    (t.unit i) (fun y hy => fixed y hy i)).choose
  have e (i : I) : pullUnit (affineMap A (p ^ n) 0) le_rfl (h i) = t.unit i :=
    (multiplicationPull_descendUnit d n (U i) (t.unit i)
      (fun y hy => fixed y hy i)).choose_spec
  refine { unit := h, overlap := ?_ }
  intro i j
  change restrict inf_le_left (h i) * (D.transition i j ^ 0) =
    restrict inf_le_right (h j) * D.transition i j
  rw [pow_zero, mul_one]
  apply multiplicationPull_injective d n (U i ⊓ U j)
  rw [map_mul, multiplicationPull_natural (e := inf_le_left),
    multiplicationPull_natural (e := inf_le_right), e i, e j]
  let f := affineMap A (p ^ n) 0
  have eq := (Scheme.Hom.preimage_inf f (U := U i) (V := U j)).symm
  let r : (f ⁻¹ᵁ U i) ⊓ (f ⁻¹ᵁ U j) ≤ f ⁻¹ᵁ (U i ⊓ U j) :=
    fun _ h => ⟨h.1,h.2⟩
  apply pullOverlap_congr f eq inf_le_left inf_le_right r _ _ _
  simpa only [Cocycle.pow, pow_zero, mul_one, Cocycle.pull] using t.overlap i j

variable {I : Type} {U V : I → (baseExt A).Opens}
variable {K : AddSubgroup (Points A)}
variable {L : Cocycle U}
variable {stable : ∀ (x : K) i, U i ≤ (translateG A x) ⁻¹ᵁ U i}
variable {stable' : ∀ (x : K) i, V i ≤ (translateG A x) ⁻¹ᵁ V i}

/-- A lift trivializes the translation-difference bundle using its frame units. -/
def TranslationLift.trivializeDifference {x : K} (f : TranslationLift L x stable) :
    FrameIso (L.pow 0) (L.translationDifference stable x) where
  unit := f.unit
  overlap i j := by
    change restrict inf_le_left (f.unit i) * (L.transition i j ^ 0) =
      restrict inf_le_right (f.unit j) *
        ((L.pull (translateG A x) (stable x)).transition i j * (L.transition i j)⁻¹)
    rw [pow_zero, mul_one, ← mul_assoc]
    exact eq_mul_inv_iff_mul_eq.mpr (f.overlap i j)

/-- Read the lift from a trivialization of its translated difference. -/
def TranslationLift.ofTrivializedDifference {x : K}
    (t : FrameIso (L.pow 0) (L.translationDifference stable x)) : TranslationLift L x stable where
  unit := t.unit
  overlap i j := by
    apply eq_mul_inv_iff_mul_eq.mp
    have e := t.overlap i j
    change restrict inf_le_left (t.unit i) * (L.transition i j ^ 0) =
      restrict inf_le_right (t.unit j) *
        ((L.pull (translateG A x) (stable x)).transition i j * (L.transition i j)⁻¹) at e
    rw [pow_zero, mul_one, ← mul_assoc] at e
    exact e

/-- Pullback of the identity lift is the canonical lift of a deck translation. -/
def multiplicationDeckLift (m : ℕ) (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i)
    {y : K} (killed : m • (y : Points A) = 0) :
    TranslationLift (L.pull (affineMap A m 0) h) y stable' :=
  (TranslationLift.zero (L := L) (stable := stable)).pullback (stable' := stable') h
    (by change affineMap A m 0 ≫ translateG A (0 : Points A) = _
        rw [translate_zero, Category.comp_id, translate_power A y killed])

@[simp] theorem multiplicationDeckLift_unit (m : ℕ)
    (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i)
    {y : K} (killed : m • (y : Points A) = 0) (i : I) :
    (multiplicationDeckLift (L := L) (stable := stable) (stable' := stable') m h killed).unit i = 1 :=
  map_one (pullUnit (affineMap A m 0) (h i))

variable (cover : ⊤ ≤ iSup V)

/-- The translated trivialization divided by the original one is the
commutator with the canonical deck lift in the first slot. -/
def multiplicationDeckCharacter (m : ℕ) (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i)
    {x y : K} (t : FrameIso ((L.pull (affineMap A m 0) h).pow 0)
      ((L.pull (affineMap A m 0) h).translationDifference stable' x))
    (killed : m • (y : Points A) = 0) : Γ(Spec (.of Closure), ⊤)ˣ :=
  commutatorScalar cover (multiplicationDeckLift (stable := stable) m h killed)
    (TranslationLift.ofTrivializedDifference t)

theorem multiplicationDeckCharacter_read (m : ℕ)
    (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i)
    {x y : K} (t : FrameIso ((L.pull (affineMap A m 0) h).pow 0)
      ((L.pull (affineMap A m 0) h).translationDifference stable' x))
    (killed : m • (y : Points A) = 0) (i : I) :
    scalarRestriction (W := V i) (multiplicationDeckCharacter (stable := stable) cover m h t killed) =
      pullUnit (translateG A y) (stable' y i) (t.unit i) / t.unit i := by
  rw [multiplicationDeckCharacter, commutatorScalar_spec]
  simp only [TranslationLift.comp, TranslationLift.ofTrivializedDifference,
    multiplicationDeckLift_unit, map_one, one_mul, mul_one]

theorem multiplicationDeckCharacter_independent (m : ℕ)
    (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i)
    {x y : K} (t t' : FrameIso ((L.pull (affineMap A m 0) h).pow 0)
      ((L.pull (affineMap A m 0) h).translationDifference stable' x))
    (killed : m • (y : Points A) = 0) :
    multiplicationDeckCharacter (stable := stable) cover m h t killed =
      multiplicationDeckCharacter (stable := stable) cover m h t' killed :=
  commutatorScalar_lift_independent cover _ _ _ _

theorem pullUnit_comp_eq {X : Scheme} {f g f' g' : X ⟶ X} {U V V' W : X.Opens}
    (comp : f ≫ g = f' ≫ g') (hf : W ≤ f ⁻¹ᵁ V) (hg : V ≤ g ⁻¹ᵁ U)
    (hf' : W ≤ f' ⁻¹ᵁ V') (hg' : V' ≤ g' ⁻¹ᵁ U) (u : Γ(X, U)ˣ) :
    pullUnit f hf (pullUnit g hg u) = pullUnit f' hf' (pullUnit g' hg' u) := by
  let h : W ≤ (f ≫ g) ⁻¹ᵁ U := fun _ z => hg (hf z)
  let h' : W ≤ (f' ≫ g') ⁻¹ᵁ U := fun _ z => hg' (hf' z)
  have step {s t : X ⟶ X} {P : X.Opens}
      (hs : W ≤ s ⁻¹ᵁ P) (ht : P ≤ t ⁻¹ᵁ U) (hc : W ≤ (s ≫ t) ⁻¹ᵁ U) :
      pullUnit s hs (pullUnit t ht u) = pullUnit (s ≫ t) hc u := by
    apply Units.ext
    change (t.appLE U P ht ≫ s.appLE P W hs) u.val = (s ≫ t).appLE U W hc u.val
    rw [Scheme.Hom.appLE_comp_appLE]
  have eq {s t : X ⟶ X} (e : s = t) (hs : W ≤ s ⁻¹ᵁ U) (ht : W ≤ t ⁻¹ᵁ U) :
      pullUnit s hs u = pullUnit t ht u := by subst t; rfl
  exact (step hf hg h).trans ((eq comp h h').trans (step hf' hg' h').symm)

/-- Pullback along multiplication carries the difference at the multiplied
point to the difference of the pulled-back bundle at the original point. -/
theorem Cocycle.multiplication_pull_difference (m : ℕ)
    (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i) (x : K) :
    (L.translationDifference stable (m • x)).pull (affineMap A m 0) h =
      (L.pull (affineMap A m 0) h).translationDifference stable' x := by
  unfold Cocycle.translationDifference Cocycle.tensor Cocycle.dual Cocycle.pull
  congr 1
  funext i j
  rw [map_mul, map_inv]
  congr 1
  exact pullUnit_comp_eq (translate_multiplication A m x) _ _ _ _ _

/-- Vanishing of the whole deck character descends the trivialized
translation difference through the actual multiplication cover. -/
def descendDifference_of_deckCharacter_one {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
    (n : ℕ) (W : I → (baseExt A).Opens) (coverW : ⊤ ≤ iSup (multiplicationChart (p ^ n) ∘ W))

    {B : Cocycle W} {s : ∀ (x : K) i, W i ≤ (translateG A x) ⁻¹ᵁ W i}
    {s' : ∀ (x : K) i, multiplicationChart (p ^ n) (W i) ≤
      (translateG A x) ⁻¹ᵁ multiplicationChart (p ^ n) (W i)}
    (x : K) (contains : ∀ y : Points A, p ^ n • y = 0 → y ∈ K)
    (t : FrameIso ((B.pull (affineMap A (p ^ n) 0) (fun _ => le_rfl)).pow 0)
      ((B.pull (affineMap A (p ^ n) 0) (fun _ => le_rfl)).translationDifference s' x))
    (trivial : ∀ (y : K) (hy : p ^ n • (y : Points A) = 0),
      multiplicationDeckCharacter (stable := s) coverW (p ^ n) (fun _ => le_rfl) t hy = 1) :
    FrameIso ((B.translationDifference s (p ^ n • x)).pow 0)
      (B.translationDifference s (p ^ n • x)) := by
  let F := affineMap A (p ^ n) 0
  let D := B.translationDifference s (p ^ n • x)
  let L' := B.pull F (fun _ => le_rfl)
  let D' := D.pull F (fun _ => le_rfl)
  have e : D' = L'.translationDifference s' x :=
    Cocycle.multiplication_pull_difference (stable := s) (stable' := s') (p ^ n)
      (fun _ => le_rfl) x
  have e₀ : D'.pow 0 = L'.pow 0 := by
    unfold Cocycle.pow
    congr 1
    funext i j
    rw [pow_zero, pow_zero]
  let t' := FrameIso.comp (FrameIso.comp (FrameIso.ofEq e₀) t) (FrameIso.ofEq e.symm)
  apply descendMultiplicationTrivialization d n D t'
  intro y hy i
  let z : K := ⟨y, contains y hy⟩
  have read := multiplicationDeckCharacter_read (stable := s) coverW (p ^ n) (fun _ => le_rfl) t
    (y := z) hy i
  rw [trivial z hy, map_one] at read
  change pullUnit (translateG A y) _ (1 * (t.unit i * 1)) = 1 * (t.unit i * 1)
  simpa only [mul_one, one_mul] using div_eq_one.mp read.symm

/-- Compute the deck character using any bundle decomposition on the cover.
The comparison isomorphism transports both lifts before reading the scalar. -/
theorem multiplicationDeckCharacter_of_comparison (m : ℕ)
    (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i) {B E : Cocycle V}
    (iso : FrameIso (L.pull (affineMap A m 0) h) (B.tensor E))
    {x y : K} (killed : m • (y : Points A) = 0)
    (bx : TranslationLift B x stable') (by' : TranslationLift B y stable')
    (ex : TranslationLift E x stable') (ey : TranslationLift E y stable') :
    multiplicationDeckCharacter (stable := stable) cover m h
      (TranslationLift.trivializeDifference ((TranslationLift.tensor bx ex).changeFrames iso.symm))
      killed =
        commutatorScalar cover by' bx * commutatorScalar cover ey ex := by
  let d := multiplicationDeckLift (stable := stable) (stable' := stable') (L := L) m h killed
  let g := (TranslationLift.tensor bx ex).changeFrames iso.symm
  let f := (TranslationLift.tensor by' ey).changeFrames iso.symm
  calc
    _ = commutatorScalar cover f g := commutatorScalar_lift_independent cover d f _ g
    _ = commutatorScalar cover (TranslationLift.tensor by' ey) (TranslationLift.tensor bx ex) :=
      commutatorScalar_changeFrames cover iso.symm _ _
    _ = _ := commutatorScalar_tensor cover by' bx ey ex

private theorem commutatorScalar_multiple_left {m : ℕ} {B : Cocycle V} {x y : K}
    (f : TranslationLift B x stable') (f' : TranslationLift B (m • x) stable')
    (g : TranslationLift B y stable') :
    commutatorScalar cover f' g = commutatorScalar cover f g ^ m := by
  let a : liftableTranslations (L := B) (stable := stable') := ⟨x, ⟨f⟩⟩
  let b : liftableTranslations (L := B) (stable := stable') := ⟨y, ⟨g⟩⟩
  let a' : liftableTranslations (L := B) (stable := stable') := ⟨m • x, ⟨f'⟩⟩
  have e : m • a = a' := Subtype.ext rfl
  have mul : (liftablePairing cover a' b).toMul = (liftablePairing cover a b).toMul ^ m := by
    rw [← e, map_nsmul, AddMonoidHom.nsmul_apply]
    rfl
  exact (commutatorScalar_lift_independent cover _ f' _ g).symm.trans
    (mul.trans (congrArg (· ^ m) (commutatorScalar_lift_independent cover _ f _ g)))

private def FrameIso.power {X : Scheme} {U : I → X.Opens} {A B : Cocycle U}
    (e : FrameIso A B) (m : ℕ) : FrameIso (A.pow m) (B.pow m) where
  unit i := e.unit i ^ m
  overlap i j := by
    simpa only [Cocycle.pow, map_pow, ← mul_pow] using
      congrArg (fun u : Γ(X, U i ⊓ U j)ˣ => u ^ m) (e.overlap i j)

private theorem Cocycle.pull_pow {X : Scheme} {U V : I → X.Opens} (B : Cocycle U)
    (f : X ⟶ X) (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) (m : ℕ) :
    (B.pow m).pull f h = (B.pull f h).pow m := by
  unfold Cocycle.pow Cocycle.pull
  congr 1
  funext i j
  exact map_pow _ _ _

private theorem Cocycle.tensor_pow {X : Scheme} {U : I → X.Opens} (B E : Cocycle U) (m : ℕ) :
    (B.tensor E).pow m = (B.pow m).tensor (E.pow m) := by
  unfold Cocycle.pow Cocycle.tensor
  congr 1
  funext i j
  exact mul_pow _ _ _

/-- The deck character of the divided translation is the lower commutator
in deck-first order. The only bundle comparison is the multiplication
pullback with its discrepancy; no equality of scalar pairings is assumed. -/
theorem multiplicationDeckCharacter_levelOne (coverL : ⊤ ≤ iSup U) (m : ℕ)
    (h : ∀ i, V i ≤ (affineMap A m 0) ⁻¹ᵁ U i) {B E : Cocycle V}
    (iso : FrameIso (L.pull (affineMap A m 0) h) (B.tensor E))
    {x y z z' : K} (hy : m • ((m • y : K) : Points A) = 0)
    (hx : m ^ 2 • y = 0) (hz : m • z = x) (hz' : m ^ 2 • z' = x)
    (bx : TranslationLift B x stable') (by' : TranslationLift B y stable')
    (bmy : TranslationLift B (m • y) stable')
    (ex : TranslationLift E x stable') (ey : TranslationLift E y stable')
    (emy : TranslationLift E (m • y) stable')
    (ez : TranslationLift E z stable') (ez' : TranslationLift E z' stable')
    (lx : TranslationLift (L.pow m) (m • x) stable)
    (lmy : TranslationLift (L.pow m) (m • y) stable) :
    multiplicationDeckCharacter (stable := stable) cover m h
      (TranslationLift.trivializeDifference ((TranslationLift.tensor bx ex).changeFrames iso.symm))
      hy = commutatorScalar coverL lmy lx := by
  rw [multiplicationDeckCharacter_of_comparison cover m h iso hy bx bmy ex emy]
  have killed : m • (m • y) = 0 := Subtype.ext hy
  rw [commutatorScalar_of_divisible_right cover emy ex ez killed hz, mul_one,
    commutatorScalar_multiple_left cover by' bmy bx]
  let F := affineMap A m 0
  let comparison := FrameIso.comp
    (FrameIso.comp (FrameIso.ofEq (L.pull_pow F h m)) (iso.power m))
    (FrameIso.ofEq (B.tensor_pow E m))
  exact commutatorScalar_division_of_discrepancy coverL m cover h comparison lmy lx by' bx
    (ey.tensorPower m) (ex.tensorPower m) (ez'.tensorPower m) hx hz'

section FiniteRadical

variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (n : ℕ)
variable {W : I → (baseExt A).Opens} (coverL : ⊤ ≤ iSup W)
  (coverU : ⊤ ≤ iSup (multiplicationChart (p ^ n) ∘ W))

variable {B : Cocycle W} {D E : Cocycle (multiplicationChart (p ^ n) ∘ W)}
variable {s : ∀ (y : K) i, W i ≤ (translateG A y) ⁻¹ᵁ W i}
variable {s' : ∀ (y : K) i, multiplicationChart (p ^ n) (W i) ≤ (translateG A y) ⁻¹ᵁ multiplicationChart (p ^ n) (W i)}
include d coverU

/-- Trivial commutators on the finite torsion imply a trivial downstairs
translation difference once the multiplication comparison and the discrepancy
lifts have been supplied. The comparison is through the actual deck character. -/
theorem downstairs_difference_of_trivial_commutators
    (iso : FrameIso (B.pull (affineMap A (p ^ n) 0) (fun _ => le_rfl)) (D.tensor E))
    (contains : ∀ y : Points A, (p ^ n) • y = 0 → y ∈ K)
    (divideDeck : ∀ y : K, (p ^ n) • y = 0 → ∃ z : K, (p ^ n) • z = y)
    {x z z' : K} (hx : (p ^ n)^2 • x = 0) (hz : (p ^ n) • z = x) (hz' : (p ^ n)^2 • z' = x)
    (low : ∀ (y : K), (p ^ n) • y = 0 → TranslationLift (B.pow (p ^ n)) y s)
    (upper : ∀ (y : K), (p ^ n)^2 • y = 0 → TranslationLift D y s')
    (difference : ∀ y : K, TranslationLift E y s')
    (trivial : ∀ (y : K) (hy : (p ^ n) • y = 0),
      commutatorScalar coverL (low y hy) (low ((p ^ n) • x) (by rw [← mul_smul, ← pow_two, hx])) = 1) :
    Nonempty (FrameIso ((B.translationDifference s ((p ^ n) • x)).pow 0)
      (B.translationDifference s ((p ^ n) • x))) := by
  let up := (TranslationLift.tensor (upper x hx) (difference x)).changeFrames iso.symm
  let frame := TranslationLift.trivializeDifference up
  refine ⟨descendDifference_of_deckCharacter_one d n W coverU x contains frame ?_⟩
  intro y hy
  have hy₀ : (p ^ n) • y = 0 := Subtype.ext hy
  obtain ⟨w, hw⟩ := divideDeck y hy₀
  subst y
  have hw₀ : (p ^ n)^2 • w = 0 := by rw [pow_two, mul_smul, hy₀]
  have hw₁ : (p ^ n)^2 • ((p ^ n) • w) = 0 := by rw [smul_comm, hw₀, smul_zero]
  have hx₀ : (p ^ n) • ((p ^ n) • x) = 0 := by rw [← mul_smul, ← pow_two, hx]
  exact (multiplicationDeckCharacter_levelOne coverU coverL (p ^ n) (fun _ => le_rfl) iso hy hw₀ hz hz'
    (upper x hx) (upper w hw₀) (upper ((p ^ n) • w) hw₁) (difference x) (difference w)
    (difference ((p ^ n) • w)) (difference z) (difference z') (low ((p ^ n) • x) hx₀) (low ((p ^ n) • w) hy₀)).trans
      (trivial ((p ^ n) • w) hy₀)

end FiniteRadical

end LineBundleFrames
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
