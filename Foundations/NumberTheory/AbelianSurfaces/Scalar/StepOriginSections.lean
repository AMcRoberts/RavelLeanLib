/- Ravel Project, various models
**Descent through the step chart, and the `𝒪_L`-closed canonical differentials.**

Part 1 (`stepOriginSections`). `stepOpenA = [p]⁻¹(originOpenA)` is affine (`[p]` is finite), giving
the box `stepBox`. The level-`(n+2)` origin chart *is* the level-`(n+1)` chart over `stepBox`
(`stepBox_eq`). The descent is proved generically (`boxDescend`, `chartPull_boxDescend`) for opaque
boxes `U V : QBox A` with `rationalBox U (p^(n+2)) = rationalBox V (p^(n+1))`, via mutually inverse
chart inclusions compatible with deck translations and Galois charts, and instantiated once at
`originBox`, `stepBox`. Applying the arithmetic chart construction to `stepBox` at depth `n+1`:
* `stepOpen n = fieldIn (n+1) stepBox ''ᵁ ⊤ ⊆ D_{n+1}` contains `0` (`identity_mem_stepOpen`);
* `stepSections n : Γ(D_{n+1}, stepOpen n) ≅ arithRing (n+1) stepBox`;
* `stepDescend`: every `HG`-invariant, `K_{n+1}`-fixed `x ∈ levelRing (originBox) (n+2)` descends to
  a section of `D_{n+1}` on `stepOpen n` whose level-`(n+2)` chart pullback is `x`
  (`chartPull_stepDescend`); for canonical `x` its germ at `0` is canonical
  (`stepDescend_germ_mem`) with value `evalZero x` (`stepDescend_eval`).

Part 2 (`𝒪_L`-closed differentials). `canVanishO n` consists of `c · (s - s(0))` for `c ∈ 𝒪_L`,
`s ∈ canSet n`; its ideal `vanIdealO n` maps under `ldiff` onto `diffSpan n`, the additive span of
`{c • ldiff s}`, which is an `𝒪_L`-submodule (`diffSpan_smul`) whose `𝒪_L`-predual is exactly `L_n`
(`mem_canTower_iff_diffSpan`). The induced `lcotMapO`, `cotStepO`, `stepLCotMapO` give the
`𝒪_L`-closed cotangent bridge into `L_n^*` and `L_n^* ⧸ L_{n+1}^*`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CodifferentDualIndex
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj
open MonoidalCategory CartesianMonoidalCategory
noncomputable section

/-- Pullback through a split morphism. -/
theorem appLE_section_inv {X Y Z : Scheme} (i : X ⟶ Y) (j : Y ⟶ X) (hij : i ≫ j = 𝟙 X)
    (g : Y ⟶ Z) (W : Z.Opens) (e : (⊤ : X.Opens) ≤ (i ≫ g) ⁻¹ᵁ W) (e' : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ W)
    (s : Γ(Z, W)) (x : Γ(X, ⊤)) (hs : (g.appLE W ⊤ e').hom s = j.appTop.hom x) :
    ((i ≫ g).appLE W ⊤ e).hom s = x := by
  rw [← Scheme.Hom.appLE_comp_appLE i g W ⊤ ⊤ e' le_top, CommRingCat.hom_comp, RingHom.comp_apply,
    hs, ← appTop_eq_appLE, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    hij]
  simp

section BoxDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (U V : QBox A) (n : ℕ) (hUV : rationalBox A U (p ^ (n + 2)) = rationalBox A V (p ^ (n + 1)))
local notation "H" => L.fixingSubgroup

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem chartInclusion_refl {W : Index → (baseExt A).Opens} (e : W ≤ W) :
    chartInclusion A e = 𝟙 _ := by
  rw [← cancel_mono (chartInclusion A (le_top : W ≤ ⊤)), chart_comp, Category.id_comp]

/-- The chart identification `[p^{n+2}]⁻¹ U → [p^{n+1}]⁻¹ V` given by `hUV`. -/
def boxIncl : rationalSpace A U (p ^ (n + 2)) ⟶ rationalSpace A V (p ^ (n + 1)) :=
  chartInclusion A hUV.le

/-- Its inverse. -/
def boxIncl' : rationalSpace A V (p ^ (n + 1)) ⟶ rationalSpace A U (p ^ (n + 2)) :=
  chartInclusion A hUV.ge

omit [Fact p.Prime] in
theorem boxIncl_inv : boxIncl A U V n hUV ≫ boxIncl' A U V n hUV = 𝟙 _ := by
  rw [boxIncl, boxIncl', chart_comp, chartInclusion_refl]

omit [Fact p.Prime] in
theorem boxIncl_inv' : boxIncl' A U V n hUV ≫ boxIncl A U V n hUV = 𝟙 _ := by
  rw [boxIncl, boxIncl', chart_comp, chartInclusion_refl]

omit [Fact p.Prime] in
theorem boxIncl_enter :
    boxIncl A U V n hUV ≫ rationalEnter A V (p ^ (n + 1)) = rationalEnter A U (p ^ (n + 2)) :=
  chart_comp _ _ _

omit [Fact p.Prime] in
theorem boxIncl'_enter :
    boxIncl' A U V n hUV ≫ rationalEnter A U (p ^ (n + 2)) = rationalEnter A V (p ^ (n + 1)) :=
  chart_comp _ _ _

/-- **`chartMap (n+2) (n+1)` on `U` factors through the level-`(n+1)` chart on `V`.** -/
theorem chartMap_boxIncl :
    chartMap A d L U (n + 2) (n + 1) = boxIncl A U V n hUV ≫ chartMap A d L V (n + 1) (n + 1) := by
  rw [chartMap, chartMap, ← Category.assoc (boxIncl A U V n hUV), boxIncl_enter]

/-- Deck translations are compatible with the chart identification. -/
theorem boxIncl'_deck (k : orbitKernel A d.basis (H) (n + 1))
    (k' : orbitKernel A d.basis (H) (n + 2)) (hk : k.val = k'.val) :
    (onFour A d.basis (H) (n + 1) (pre_stable (p := p) A (n + 1) (extendBox A V).val) k).left ≫
        boxIncl' A U V n hUV =
      boxIncl' A U V n hUV ≫
        (onFour A d.basis (H) (n + 2) (pre_stable (p := p) A (n + 2) (extendBox A U).val) k').left := by
  rw [← cancel_mono (rationalEnter A U (p ^ (n + 2)))]
  simp only [Category.assoc]
  rw [boxIncl'_enter, translate_enter A d.basis (H) (n + 1) (extendBox A V) k,
    translate_enter A d.basis (H) (n + 2) (extendBox A U) k', ← Category.assoc, boxIncl'_enter]
  congr 1
  exact congrArg (fun f => f.left) (onFour_level A d L (stable_top (p := p) A (n + 1))
    (stable_top (p := p) A (n + 2)) k k' hk)

theorem boxIncl'_deck_apply (k : orbitKernel A d.basis (H) (n + 1))
    (k' : orbitKernel A d.basis (H) (n + 2)) (hk : k.val = k'.val)
    (x : levelRing A U (p := p) (n + 2)) :
    (onFour A d.basis (H) (n + 1) (pre_stable (p := p) A (n + 1) (extendBox A V).val)
        k).left.appTop.hom ((boxIncl' A U V n hUV).appTop.hom x) =
      (boxIncl' A U V n hUV).appTop.hom ((onFour A d.basis (H) (n + 2)
        (pre_stable (p := p) A (n + 2) (extendBox A U).val) k').left.appTop.hom x) := by
  have h := congrArg (fun f => f.appTop.hom x) (boxIncl'_deck A d L U V n hUV k k' hk)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h

omit [Fact p.Prime] in
/-- Galois charts are compatible with the chart identification. -/
theorem boxIncl'_field (g : Galois) :
    fieldChart A V (p ^ (n + 1)) g ≫ boxIncl' A U V n hUV =
      boxIncl' A U V n hUV ≫ fieldChart A U (p ^ (n + 2)) g := by
  rw [← cancel_mono (rationalEnter A U (p ^ (n + 2)))]
  simp only [Category.assoc]
  rw [boxIncl'_enter, field_enter, field_enter, ← Category.assoc, boxIncl'_enter]

/-- The image of the level-`(n+1)` arithmetic chart over `V` in `D_{n+1}`. -/
def qboxOpen : (arithObject A d L (n + 1)).left.Opens := fieldIn A d L (n + 1) V ''ᵁ ⊤

theorem boxChart_le :
    (⊤ : (rationalSpace A V (p ^ (n + 1))).Opens) ≤
      chartMap A d L V (n + 1) (n + 1) ⁻¹ᵁ qboxOpen A d L V n := by
  intro x _
  rw [chartMap_self]
  exact ⟨_, trivial, rfl⟩

include hUV in
theorem boxChart_le_U :
    (⊤ : (rationalSpace A U (p ^ (n + 2))).Opens) ≤
      chartMap A d L U (n + 2) (n + 1) ⁻¹ᵁ qboxOpen A d L V n := fun x _ => by
  change chartMap A d L U (n + 2) (n + 1) x ∈ qboxOpen A d L V n
  rw [chartMap_boxIncl A d L U V n hUV, Scheme.Hom.comp_apply]
  exact boxChart_le A d L V n trivial

/-- **Sections of `D_{n+1}` on `qboxOpen` are the arithmetic chart ring over `V`.** -/
def boxSections :
    Γ((arithObject A d L (n + 1)).left, qboxOpen A d L V n) ≅
      CommRingCat.of (arithRing A d L (n + 1) V) :=
  (fieldIn A d L (n + 1) V).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

theorem boxSections_hom_inv (a : arithRing A d L (n + 1) V) :
    (boxSections A d L V n).hom.hom ((boxSections A d L V n).inv.hom a) = a := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    RingHom.id_apply]

/-- Sections on `qboxOpen`, read on the level-`(n+1)` chart over `V`. -/
def boxToLevel :
    Γ((arithObject A d L (n + 1)).left, qboxOpen A d L V n) →+* rationalRing A V (p ^ (n + 1)) :=
  ((geoRing A d L (n + 1) V).subtype.comp (arithRing A d L (n + 1) V).subtype).comp
    (boxSections A d L V n).hom.hom

/-- `boxToLevel` is pullback along the chart map. -/
theorem boxToLevel_eq_appLE (s : Γ((arithObject A d L (n + 1)).left, qboxOpen A d L V n)) :
    boxToLevel A d L V n s =
      ((chartMap A d L V (n + 1) (n + 1)).appLE (qboxOpen A d L V n) ⊤
        (boxChart_le A d L V n)).hom s := by
  have key : ∀ (f : rationalSpace A V (p ^ (n + 1)) ⟶ (arithObject A d L (n + 1)).left)
      (hf : f = chartMap A d L V (n + 1) (n + 1))
      (e : (⊤ : (rationalSpace A V (p ^ (n + 1))).Opens) ≤ f ⁻¹ᵁ qboxOpen A d L V n),
      (f.appLE (qboxOpen A d L V n) ⊤ e).hom s = boxToLevel A d L V n s := by
    intro f hf e
    rw [chartMap_self, ← Category.assoc] at hf
    subst hf
    unfold qboxOpen at e ⊢
    rw [appLE_through_fieldIn, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
    change (Scheme.ΓSpecIso _).hom.hom ((Spec.map _).appTop.hom
      (((fieldIn A d L (n + 1) V).appIso ⊤).hom.hom s)) = _
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    rfl
  exact (key _ rfl _).symm

attribute [local instance] levelAction

theorem levelSmul_eq (N : ℕ) (k : deckGroup A d.basis (H) N) (x : levelRing A U (p := p) N) :
    k • x = (onFour A d.basis (H) N (pre_stable (p := p) A N (extendBox A U).val)
      (Multiplicative.toAdd k)).left.appTop.hom x := rfl

/-- **`K_{n+1}`-fixed level-`(n+2)` functions on `U` are deck-invariant on the `V`-chart.** -/
theorem boxDescend_geo (x : levelRing A U (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1), k • x = x) :
    (boxIncl' A U V n hUV).appTop.hom x ∈ geoRing A d L (n + 1) V := by
  intro k
  let k' : orbitKernel A d.basis (H) (n + 2) :=
    ⟨(Multiplicative.toAdd k).val,
      kernel_mono A d.basis (H) (Nat.le_succ _) (Multiplicative.toAdd k).property⟩
  have hm : Multiplicative.ofAdd k' ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1) := by
    rw [mem_levelSubgroup, toAdd_ofAdd]
    exact (Multiplicative.toAdd k).property
  have hs := hK _ hm
  rw [levelSmul_eq, toAdd_ofAdd] at hs
  change (onFour A d.basis (H) (n + 1) (pre_stable (p := p) A (n + 1) (extendBox A V).val)
      (Multiplicative.toAdd k)).left.appTop.hom ((boxIncl' A U V n hUV).appTop.hom x) =
    (boxIncl' A U V n hUV).appTop.hom x
  exact (boxIncl'_deck_apply A d L U V n hUV (Multiplicative.toAdd k) k' rfl x).trans
    (congrArg (fun y => (boxIncl' A U V n hUV).appTop.hom y) hs)

omit [Fact p.Prime] in
/-- **`HG`-invariance transfers to the `V`-chart.** -/
theorem boxDescend_arith (x : levelRing A U (p := p) (n + 2))
    (hH : ∀ g : H, (fieldChart A U (p ^ (n + 2)) g.val).appTop.hom x = x) (g : H) :
    (fieldChart A V (p ^ (n + 1)) g.val).appTop.hom ((boxIncl' A U V n hUV).appTop.hom x) =
      (boxIncl' A U V n hUV).appTop.hom x := by
  have h := congrArg (fun f => f.appTop.hom x) (boxIncl'_field A U V n hUV g.val)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.trans (congrArg (fun y => (boxIncl' A U V n hUV).appTop.hom y) (hH g))

/-- The arithmetic `V`-chart element of an invariant level-`(n+2)` function on `U`. -/
def boxArith (x : levelRing A U (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1), k • x = x)
    (hH : ∀ g : H, (fieldChart A U (p ^ (n + 2)) g.val).appTop.hom x = x) :
    arithRing A d L (n + 1) V :=
  ⟨⟨(boxIncl' A U V n hUV).appTop.hom x, boxDescend_geo A d L U V n hUV x hK⟩,
    fun g => Subtype.ext (boxDescend_arith A L U V n hUV x hH g)⟩

/-- **Descent of an invariant level-`(n+2)` function on `U` to a section of `D_{n+1}`.** -/
def boxDescend (x : levelRing A U (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1), k • x = x)
    (hH : ∀ g : H, (fieldChart A U (p ^ (n + 2)) g.val).appTop.hom x = x) :
    Γ((arithObject A d L (n + 1)).left, qboxOpen A d L V n) :=
  (boxSections A d L V n).inv.hom (boxArith A d L U V n hUV x hK hH)

theorem boxToLevel_descend (x : levelRing A U (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1), k • x = x)
    (hH : ∀ g : H, (fieldChart A U (p ^ (n + 2)) g.val).appTop.hom x = x) :
    boxToLevel A d L V n (boxDescend A d L U V n hUV x hK hH) =
      (boxIncl' A U V n hUV).appTop.hom x := by
  show (geoRing A d L (n + 1) V).subtype ((arithRing A d L (n + 1) V).subtype
    ((boxSections A d L V n).hom.hom ((boxSections A d L V n).inv.hom
      (boxArith A d L U V n hUV x hK hH)))) = _
  rw [boxSections_hom_inv]
  rfl

/-- **The descended section pulls back to the original chart function.** -/
theorem chartPull_boxDescend (x : levelRing A U (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1), k • x = x)
    (hH : ∀ g : H, (fieldChart A U (p ^ (n + 2)) g.val).appTop.hom x = x) :
    ((chartMap A d L U (n + 2) (n + 1)).appLE (qboxOpen A d L V n) ⊤
      (boxChart_le_U A d L U V n hUV)).hom (boxDescend A d L U V n hUV x hK hH) = x := by
  have he' : (⊤ : (rationalSpace A U (p ^ (n + 2))).Opens) ≤
      (boxIncl A U V n hUV ≫ chartMap A d L V (n + 1) (n + 1)) ⁻¹ᵁ qboxOpen A d L V n := by
    rw [← chartMap_boxIncl]
    exact boxChart_le_U A d L U V n hUV
  exact (congrArg (fun φ => φ.hom (boxDescend A d L U V n hUV x hK hH))
    (appLE_eq_of_eq (chartMap_boxIncl A d L U V n hUV) _ _ (boxChart_le_U A d L U V n hUV) he')).trans
    (appLE_section_inv (boxIncl A U V n hUV) (boxIncl' A U V n hUV) (boxIncl_inv A U V n hUV) _ _ he'
      (boxChart_le A d L V n) _ x (by rw [← boxToLevel_eq_appLE, boxToLevel_descend]))

end BoxDescent

section StepBox
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "H" => L.fixingSubgroup

/-- `[p]⁻¹(originOpenA) ⊆ A`. -/
def stepOpenA : A.left.Opens := rationalPower A p ⁻¹ᵁ originOpenA A

theorem stepOpenA_affine (d : FirstLevel A p) : IsAffineOpen (stepOpenA A (p := p)) := by
  have h : IsFinite (rationalPower A (p ^ 1)) := rational_finite A d 1
  rw [pow_one] at h
  exact (originOpenA_affine A).preimage (rationalPower A p)

/-- **The step box** `[p]⁻¹(originOpenA)` in every coordinate. -/
def stepBox (d : FirstLevel A p) : QBox A := ⟨fun _ => stepOpenA A (p := p), fun _ => stepOpenA_affine A d⟩

/-- **The level-`(n+2)` origin chart is the level-`(n+1)` step chart.** -/
theorem stepBox_eq (n : ℕ) :
    rationalBox A (originBox A) (p ^ (n + 2)) = rationalBox A (stepBox A d) (p ^ (n + 1)) := by
  funext i
  change affineMap A (p ^ (n + 2)) 0 ⁻¹ᵁ ratPatch A (originOpenA A) =
    affineMap A (p ^ (n + 1)) 0 ⁻¹ᵁ ratPatch A (rationalPower A p ⁻¹ᵁ originOpenA A)
  rw [rat_pre, rat_pre, ← Scheme.Hom.comp_preimage, rationalPower_mul, ← pow_succ]


/-- The unit point of `D_m` is the image of the origin of `A⁴`. -/
theorem identity_eq_zeroPoint (m : ℕ) :
    ∃ u, identityPoint L (arithObject A d L m) = zeroPoint A d L m u := by
  obtain ⟨y, hy⟩ : ∃ y : (liftedTest (pointTest L)).left, forgetTest (pointTest L) y = pointBase L :=
    (forgetTest (pointTest L)).surjective (pointBase L)
  have h1 : identityPoint L (arithObject A d L m) =
      fieldProjection A d L m ((baseLift A d L m (pointTest L) 1).left y) := by
    have e := congrArg (fun f => f y) (lift_projection A d L m (pointTest L) 1)
    simp only [Scheme.Hom.comp_apply] at e
    refine Eq.trans ?_ e.symm
    exact (congrArg (fun x => (1 : pointTest L ⟶ arithObject A d L m).left x) hy).symm
  rw [lift_one] at h1
  have h2 : (1 : liftedTest (pointTest L) ⟶ closedOrbit A d L.fixingSubgroup m).left y =
      globalForward A d L.fixingSubgroup m ((nilFour A (𝟙_ ClosedVariety)).left
        ((toUnit (liftedTest (pointTest L))).left y)) := by
    change (toUnit _ ≫ targetZero A d L.fixingSubgroup m).left y = _
    rw [targetZero, Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    rfl
  refine ⟨(toUnit (liftedTest (pointTest L))).left y, ?_⟩
  rw [h1, h2]
  rfl

/-- **The step open** `fieldIn (n+1) stepBox ''ᵁ ⊤ ⊆ D_{n+1}`. -/
abbrev stepOpen (n : ℕ) : (arithObject A d L (n + 1)).left.Opens := qboxOpen A d L (stepBox A d) n

/-- **Sections of `D_{n+1}` on the step open are the arithmetic step-chart ring.** -/
abbrev stepSections (n : ℕ) :
    Γ((arithObject A d L (n + 1)).left, stepOpen A d L n) ≅
      CommRingCat.of (arithRing A d L (n + 1) (stepBox A d)) :=
  boxSections A d L (stepBox A d) n

theorem stepChart_le_origin (n : ℕ) :
    (⊤ : (rationalSpace A (originBox A) (p ^ (n + 2))).Opens) ≤
      chartMap A d L (originBox A) (n + 2) (n + 1) ⁻¹ᵁ stepOpen A d L n :=
  boxChart_le_U A d L (originBox A) (stepBox A d) n (stepBox_eq A d n)

/-- **The step open contains the identity of `D_{n+1}`.** -/
theorem identity_mem_stepOpen (n : ℕ) :
    identityPoint L (arithObject A d L (n + 1)) ∈ stepOpen A d L n := by
  obtain ⟨u, hu⟩ := identity_eq_zeroPoint A d L (n + 1)
  rw [hu, ← nilChart_chartMap A d L (n + 2) (n + 1), Scheme.Hom.comp_apply]
  exact stepChart_le_origin A d L n trivial

attribute [local instance] levelAction

/-- **Descent of an `HG`-invariant, `K_{n+1}`-fixed level-`(n+2)` origin-chart function to a
section of `D_{n+1}` on the step open.** -/
abbrev stepDescend (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1), k • x = x)
    (hH : ∀ g : H, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x) :
    Γ((arithObject A d L (n + 1)).left, stepOpen A d L n) :=
  boxDescend A d L (originBox A) (stepBox A d) n (stepBox_eq A d n) x hK hH

/-- **The descended section pulls back to the original chart function.** -/
theorem chartPull_stepDescend (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1), k • x = x)
    (hH : ∀ g : H, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x) :
    ((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE (stepOpen A d L n) ⊤
      (stepChart_le_origin A d L n)).hom (stepDescend A d L n x hK hH) = x :=
  chartPull_boxDescend A d L (originBox A) (stepBox A d) n (stepBox_eq A d n) x hK hH

/-- **Canonical chart functions descend to canonical germs.** -/
theorem stepDescend_germ_mem (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : x ∈ canFixed A d L (n + 2) (n + 1))
    (hH : ∀ g : H, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x) :
    ((arithObject A d L (n + 1)).left.presheaf.germ (stepOpen A d L n) _
      (identity_mem_stepOpen A d L n)).hom (stepDescend A d L n x (fun k hk => hx.2 k hk) hH) ∈
        canGerms A d L (n + 1) :=
  ⟨n + 2, stepOpen A d L n, identity_mem_stepOpen A d L n, stepChart_le_origin A d L n,
    stepDescend A d L n x (fun k hk => hx.2 k hk) hH,
    (chartPull_stepDescend A d L n x _ hH).symm ▸ hx, rfl⟩

/-- The value at `0` of the descended germ is `evalZero` of the chart function. -/
theorem stepDescend_eval (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hK : ∀ k ∈ levelSubgroup A d.basis (H) (n + 2) (n + 1), k • x = x)
    (hH : ∀ g : H, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x) :
    ((stalkEval L _ (((arithObject A d L (n + 1)).left.presheaf.germ (stepOpen A d L n) _
      (identity_mem_stepOpen A d L n)).hom (stepDescend A d L n x hK hH)) : L) : Closure) =
        evalZero A (p := p) (n + 2) x := by
  rw [← evalZero_chartPull A d L (n + 2) (n + 1) (stepOpen A d L n) (identity_mem_stepOpen A d L n)
    (stepChart_le_origin A d L n), chartPull_stepDescend]

end StepBox

section OClosedDifferentials
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

/-- The centred germ `s - s(0)`. -/
def cenGerm {G : FieldVariety L} [GrpObj G] (s : identityStalk L G) : identityStalk L G :=
  s - stalkBaseMap L G (stalkEval L G s)

omit [NumberField L] in
theorem stalkEval_cenGerm {G : FieldVariety L} [GrpObj G] (s : identityStalk L G) :
    stalkEval L G (cenGerm L s) = 0 := by
  rw [cenGerm, map_sub, stalkEval_baseScalar, sub_self]

omit [NumberField L] in
theorem stalkDeriv_const_mul_cen {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    (v : Additive (tangent (closedPoint L) G)) (c : L) (s : identityStalk L G) :
    stalkDeriv L G v (stalkBaseMap L G c * cenGerm L s) = c * stalkDeriv L G v s := by
  have hsub : stalkDeriv L G v (cenGerm L s) = stalkDeriv L G v s := by
    have h := stalkDeriv_add_right L v (cenGerm L s) (stalkBaseMap L G (stalkEval L G s))
    rw [cenGerm, sub_add_cancel, stalkDeriv_baseScalar, add_zero] at h
    exact h.symm
  rw [stalkDeriv_mul, stalkEval_baseScalar, stalkEval_cenGerm, zero_mul, add_zero, hsub]

/-- **`𝒪_L`-multiples of centred canonical germs.** -/
def canVanishO (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {z | ∃ c ∈ integralClosure ℤ L, ∃ s ∈ canSet A d L eq n,
    z = stalkBaseMap L _ c * cenGerm L s}

def canVanishOProd (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {z | ∃ a ∈ canVanishO A d L eq n, ∃ b ∈ canVanishO A d L eq n, z = a * b}

def vanIdealO (n : ℕ) : AddSubgroup (identityStalk L (arithObject A d L n)) :=
  AddSubgroup.closure (canVanishO A d L eq n ∪ canVanishOProd A d L eq n)

def vanSqO (n : ℕ) : AddSubgroup (identityStalk L (arithObject A d L n)) :=
  AddSubgroup.closure (canVanishOProd A d L eq n)

omit [NumberField L] in
theorem canVanishO_eval {n : ℕ} {z} (hz : z ∈ canVanishO A d L eq n) :
    stalkEval L _ z = 0 := by
  obtain ⟨c, -, s, -, rfl⟩ := hz
  rw [map_mul, stalkEval_cenGerm, mul_zero]

omit [NumberField L] in
theorem ldiff_canVanishO (n : ℕ) (c : L) (s : identityStalk L (arithObject A d L n)) :
    ldiff A d L eq n (stalkBaseMap L _ c * cenGerm L s) = c • ldiff A d L eq n s := by
  refine LinearMap.ext fun x => ?_
  change ldiffFun A d L eq n _ x = c * ldiffFun A d L eq n s x
  rw [ldiffFun_apply, ldiffFun_apply, stalkDeriv_const_mul_cen]

omit [NumberField L] in
theorem vanSqO_le (n : ℕ) : vanSqO A d L eq n ≤ vanIdealO A d L eq n :=
  AddSubgroup.closure_mono Set.subset_union_right

/-- **The `𝒪_L`-closed differential span** `⟨c • ldiff s | c ∈ 𝒪_L, s ∈ canSet n⟩`. -/
def diffSpan (n : ℕ) :
    AddSubgroup (Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :=
  AddSubgroup.closure {φ | ∃ c ∈ integralClosure ℤ L, ∃ s ∈ canSet A d L eq n,
    φ = c • ldiff A d L eq n s}

omit [NumberField L] in
/-- **The differential span is an `𝒪_L`-submodule.** -/
theorem diffSpan_smul (n : ℕ) {c : L} (hc : c ∈ integralClosure ℤ L) {φ}
    (hφ : φ ∈ diffSpan A d L eq n) : c • φ ∈ diffSpan A d L eq n := by
  have : diffSpan A d L eq n ≤ (diffSpan A d L eq n).comap
      (DistribSMul.toAddMonoidHom _ c) := by
    rw [diffSpan, AddSubgroup.closure_le]
    rintro _ ⟨c', hc', s, hs, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_comap]
    change c • c' • ldiff A d L eq n s ∈ _
    rw [smul_smul]
    exact AddSubgroup.subset_closure ⟨c * c', (integralClosure ℤ L).mul_mem hc hc', s, hs, rfl⟩
  exact this hφ

omit [NumberField L] in
/-- **`L_n` is the `𝒪_L`-predual of the differential span.** -/
theorem mem_canTower_iff_diffSpan (n : ℕ)
    (x : Additive (tangent (closedPoint L) (arithObject A d L 0))) :
    x ∈ canTowerLattice A d L eq n ↔ ∀ φ ∈ diffSpan A d L eq n, φ x ∈ integralClosure ℤ L := by
  constructor
  · intro hx φ hφ
    let P : AddSubgroup (Module.Dual L (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :=
      { carrier := {ψ | ψ x ∈ integralClosure ℤ L}
        zero_mem' := (integralClosure ℤ L).zero_mem
        add_mem' := fun h₁ h₂ => (integralClosure ℤ L).add_mem h₁ h₂
        neg_mem' := fun h => (integralClosure ℤ L).neg_mem h }
    have hle : diffSpan A d L eq n ≤ P := by
      rw [diffSpan, AddSubgroup.closure_le]
      rintro _ ⟨c, hc, s, hs, rfl⟩
      change c * ldiff A d L eq n s x ∈ integralClosure ℤ L
      exact (integralClosure ℤ L).mul_mem hc (ldiff_mem A d L eq n hs x hx)
    exact hle hφ
  · intro h s hs
    have h1 := h _ (AddSubgroup.subset_closure ⟨1, (integralClosure ℤ L).one_mem, s, hs, rfl⟩)
    rw [one_smul] at h1
    exact h1

omit [NumberField L] in
/-- **`ldiff` maps the `𝒪_L`-closed vanishing ideal onto the differential span.** -/
theorem vanIdealO_map_ldiff (n : ℕ) :
    (vanIdealO A d L eq n).map (ldiff A d L eq n) = diffSpan A d L eq n := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap, vanIdealO, AddSubgroup.closure_le]
    rintro z (⟨c, hc, s, hs, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap, ldiff_canVanishO]
      exact AddSubgroup.subset_closure ⟨c, hc, s, hs, rfl⟩
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap,
        ldiff_mul_vanish A d L eq n (canVanishO_eval A d L eq ha) (canVanishO_eval A d L eq hb)]
      exact zero_mem _
  · rw [diffSpan, AddSubgroup.closure_le]
    rintro _ ⟨c, hc, s, hs, rfl⟩
    exact ⟨_, AddSubgroup.subset_closure (Or.inl ⟨c, hc, s, hs, rfl⟩),
      ldiff_canVanishO A d L eq n c s⟩

omit [NumberField L] in
theorem diffSpan_le (n : ℕ) : diffSpan A d L eq n ≤ canLDual A d L eq n := by
  rw [diffSpan, AddSubgroup.closure_le]
  rintro _ ⟨c, hc, s, hs, rfl⟩ x hx
  change c * ldiff A d L eq n s x ∈ integralClosure ℤ L
  exact (integralClosure ℤ L).mul_mem hc (ldiff_mem A d L eq n hs x hx)

omit [NumberField L] in
theorem ldiff_vanIdealO (n : ℕ) {z} (hz : z ∈ vanIdealO A d L eq n) :
    ldiff A d L eq n z ∈ canLDual A d L eq n :=
  diffSpan_le A d L eq n (vanIdealO_map_ldiff A d L eq n ▸ ⟨z, hz, rfl⟩)

omit [NumberField L] in
theorem ldiff_vanSqO (n : ℕ) {z} (hz : z ∈ vanSqO A d L eq n) : ldiff A d L eq n z = 0 := by
  have : vanSqO A d L eq n ≤ (ldiff A d L eq n).ker := by
    rw [vanSqO, AddSubgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ldiff_mul_vanish A d L eq n (canVanishO_eval A d L eq ha) (canVanishO_eval A d L eq hb)
  exact this hz

/-- The `𝒪_L`-closed cotangent module. -/
abbrev canCotO (n : ℕ) :=
  vanIdealO A d L eq n ⧸ (vanSqO A d L eq n).addSubgroupOf (vanIdealO A d L eq n)

/-- **The `𝒪_L`-closed differential on the cotangent module**, onto `diffSpan n ⊆ L_n^*`. -/
def lcotMapO (n : ℕ) : canCotO A d L eq n →+ canLDual A d L eq n :=
  QuotientAddGroup.lift _
    (((ldiff A d L eq n).comp (vanIdealO A d L eq n).subtype).codRestrict _
      fun z => ldiff_vanIdealO A d L eq n z.2)
    (fun _ hz => Subtype.ext (ldiff_vanSqO A d L eq n hz))

omit [NumberField L] in
theorem lcotMapO_mk (n : ℕ) (z : vanIdealO A d L eq n) :
    (lcotMapO A d L eq n (QuotientAddGroup.mk z)).1 = ldiff A d L eq n z := rfl

omit [NumberField L] in
/-- **The image of `lcotMapO` is the `𝒪_L`-closed differential span.** -/
theorem lcotMapO_range (n : ℕ) :
    (lcotMapO A d L eq n).range.map (canLDual A d L eq n).subtype = diffSpan A d L eq n := by
  rw [← vanIdealO_map_ldiff]
  ext φ
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z using QuotientAddGroup.induction_on with
    | H z => exact ⟨z.1, z.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨QuotientAddGroup.mk ⟨z, hz⟩, rfl⟩, rfl⟩

omit [NumberField L] in
theorem step_canVanishO (n : ℕ) {z : identityStalk L (arithObject A d L (n + 1))}
    (hz : z ∈ canVanishO A d L eq (n + 1)) :
    (identityStalkMap L (stepIsogeny A d L n)).hom z ∈ canVanishO A d L eq n := by
  obtain ⟨c, hc, s, hs, rfl⟩ := hz
  refine ⟨c, hc, _, ⟨canGerms_step A d L n hs.1, canFilter_step A d L eq n hs.2⟩, ?_⟩
  rw [map_mul, identityStalkMap_baseScalar, cenGerm, cenGerm, map_sub, identityStalkMap_baseScalar,
    stalkEval_map]

omit [NumberField L] in
theorem step_vanIdealO (n : ℕ) :
    vanIdealO A d L eq (n + 1) ≤
      (vanIdealO A d L eq n).comap (identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom := by
  rw [vanIdealO, AddSubgroup.closure_le]
  rintro z (hz | ⟨a, ha, b, hb, rfl⟩)
  · exact AddSubgroup.subset_closure (Or.inl (step_canVanishO A d L eq n hz))
  · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
    change (identityStalkMap L (stepIsogeny A d L n)).hom (a * b) ∈ vanIdealO A d L eq n
    rw [map_mul]
    exact AddSubgroup.subset_closure (Or.inr ⟨_, step_canVanishO A d L eq n ha, _,
      step_canVanishO A d L eq n hb, rfl⟩)

omit [NumberField L] in
theorem step_vanSqO (n : ℕ) :
    vanSqO A d L eq (n + 1) ≤
      (vanSqO A d L eq n).comap (identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom := by
  rw [vanSqO, AddSubgroup.closure_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_comap]
  change (identityStalkMap L (stepIsogeny A d L n)).hom (a * b) ∈ vanSqO A d L eq n
  rw [map_mul]
  exact AddSubgroup.subset_closure ⟨_, step_canVanishO A d L eq n ha, _,
    step_canVanishO A d L eq n hb, rfl⟩

/-- `stepIsogeny^*` on the `𝒪_L`-closed cotangent modules. -/
def cotStepO (n : ℕ) : canCotO A d L eq (n + 1) →+ canCotO A d L eq n :=
  QuotientAddGroup.map _ _
    (((identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom.comp
      (vanIdealO A d L eq (n + 1)).subtype).codRestrict _ fun z => step_vanIdealO A d L eq n z.2)
    (fun _ hz => step_vanSqO A d L eq n hz)

omit [NumberField L] in
theorem lcotMapO_cotStepO_mem (n : ℕ) (z : canCotO A d L eq (n + 1)) :
    (lcotMapO A d L eq n (cotStepO A d L eq n z)).1 ∈ canLDual A d L eq (n + 1) := by
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    change ldiff A d L eq n ((identityStalkMap L (stepIsogeny A d L n)).hom z.1) ∈ _
    rw [ldiff_step]
    exact ldiff_vanIdealO A d L eq (n + 1) z.2

/-- The `𝒪_L`-closed step-cotangent module. -/
abbrev stepCotO (n : ℕ) := canCotO A d L eq n ⧸ (cotStepO A d L eq n).range

/-- **The `𝒪_L`-closed step-cotangent module maps to `L_n^* ⧸ L_{n+1}^*`**, a group of order
`p ^ canStepExp n` (`canLDual_step_card`). -/
def stepLCotMapO (n : ℕ) :
    stepCotO A d L eq n →+ canLDual A d L eq n ⧸
      (canLDual A d L eq (n + 1)).addSubgroupOf (canLDual A d L eq n) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (lcotMapO A d L eq n)) (by
    rintro _ ⟨z, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr (lcotMapO_cotStepO_mem A d L eq n z))

omit [NumberField L] in
/-- **The image of `stepLCotMapO` is the image of the differential span in `L_n^* ⧸ L_{n+1}^*`.** -/
theorem stepLCotMapO_range (n : ℕ)
    (w : canLDual A d L eq n ⧸ (canLDual A d L eq (n + 1)).addSubgroupOf (canLDual A d L eq n)) :
    w ∈ (stepLCotMapO A d L eq n).range ↔
      ∃ φ : canLDual A d L eq n, φ.1 ∈ diffSpan A d L eq n ∧ QuotientAddGroup.mk φ = w := by
  constructor
  · rintro ⟨z, rfl⟩
    induction z using QuotientAddGroup.induction_on with
    | H z =>
      refine ⟨lcotMapO A d L eq n z, ?_, rfl⟩
      rw [← lcotMapO_range]
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    rw [← lcotMapO_range] at hφ
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hφ
    have : lcotMapO A d L eq n z = φ := Subtype.ext hz
    exact ⟨QuotientAddGroup.mk z, by rw [← this]; rfl⟩

theorem stepLCotMapO_target_card (n : ℕ) :
    Nat.card (canLDual A d L eq n ⧸ (canLDual A d L eq (n + 1)).addSubgroupOf (canLDual A d L eq n)) =
      p ^ canStepExp A d L eq n :=
  canLDual_step_card A d L eq n

end OClosedDifferentials

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
