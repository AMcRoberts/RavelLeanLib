import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalChartStalk
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalTowerExponent
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DepthReturn

/-!
# Canonical-chart step maps and the origin tower

On the level-`N` chart `[p^N]⁻¹U` of `A⁴`, `chartMap N n` is the composite
`[p^N]⁻¹U → A⁴ → Y_n → D_n`.

* `chartMap_step`: `chartMap N (n+1) = chartMap N n ≫ stepIsogeny n`, and its ring form
  `chartPull_step` (pullback from `D_{n+1}` = pullback along `stepIsogeny n`, then to the chart).
* `chartMap_fixed` / `chartPull_fixed`: `chartMap N n` is invariant under `K_n ⊆ K_N`, so every
  pulled-back function lies in `towerFixedRing … N n`.
* `pChart`: multiplication by `p`, from `[p^{N+1}]⁻¹U` to `[p^N]⁻¹U`. `chartMap_back` and
  `pChart_pull` are the chart form of a back map `v_n` with `stepIsogeny n ≫ v_n = [p]`:
  `[p]^*` carries `K_n`-fixed pullbacks at level `N` to `K_{n+1}`-fixed ones at level `N+1`.
* `originToLevel_eq_appLE`: the origin section map is the pullback along `chartMap n n`.
* `originLattice_eq_stalkLattice`: the canonical-chart lattice is the stalk lattice of germs.
* `originTowerLattice`, `origin_tower_spec`, `origin_exponent_spec`: the tangent lattice tower
  on the canonical origin chart of `D_0`, with step exponents
  `originStepExp n + originDualExp n = dim_L T_0(D_0) · [L : ℚ]`.
-/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

theorem compareMap_proj {r m : ℕ} (f : arithObject A d L r ⟶ arithObject A d L m) :
    (compareMap A d L f).left ≫ fieldProjection A d L m =
      fieldProjection A d L r ≫ f.left := by
  change ((modelIso A d L r).hom ≫ ((Over.pullback (fieldExtension L)).map f).left ≫
    (modelIso A d L m).inv) ≫ (modelIso A d L m).hom ≫ toField A d L m =
      ((modelIso A d L r).hom ≫ toField A d L r) ≫ f.left
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  simp only [toField, Over.pullback_map_left]
  exact pullback.lift_fst _ _ _

local notation "H" => L.fixingSubgroup

/-- **The step isogeny on the orbit quotients.** `A⁴ → Y_{n+1} → D_{n+1}` equals
`A⁴ → Y_n → D_n → D_{n+1}`. -/
theorem forward_stepIsogeny (n : ℕ) :
    globalForward A d (H) (n + 1) ≫ fieldProjection A d L (n + 1) =
      globalForward A d (H) n ≫ fieldProjection A d L n ≫ (stepIsogeny A d L n).left := by
  have e := congrArg (fun f => f.left) (stepIsogeny_eval A d L n)
  change globalForward A d (H) n ≫ (compareMap A d L (stepIsogeny A d L n)).left =
    globalForward A d (H) (n + 1) at e
  rw [← e, Category.assoc, compareMap_proj]

/-- **Any back map of the step isogeny on the orbit quotients.** If `step ≫ v = [p]`, then
`A⁴ → Y_{n+1} → D_{n+1} → D_n` equals `[p] : A⁴ → A⁴` followed by `A⁴ → Y_n → D_n`. -/
theorem forward_stepBack (n : ℕ) (v : arithObject A d L (n + 1) ⟶ arithObject A d L n)
    (hv : stepIsogeny A d L n ≫ v = (𝟙 (arithObject A d L n)) ^ p) :
    globalForward A d (H) (n + 1) ≫ fieldProjection A d L (n + 1) ≫ v.left =
      ((𝟙 (totalObject A)) ^ p).left ≫ globalForward A d (H) n ≫ fieldProjection A d L n := by
  have hc : compareMap A d L (stepIsogeny A d L n) ≫ compareMap A d L v =
      (𝟙 (closedOrbit A d (H) n)) ^ p := by
    rw [← compareMap_comp, hv, compareMap_pow]
  have hq : forwardOver A d (H) (n + 1) ≫ compareMap A d L v =
      ((𝟙 (totalObject A)) ^ p) ≫ forwardOver A d (H) n := by
    rw [← stepIsogeny_eval A d L n, Category.assoc, hc, MonObj.comp_pow, Category.comp_id,
      MonObj.pow_comp, Category.id_comp]
  have e := congrArg (fun f => f.left ≫ fieldProjection A d L n) hq
  simp only [Over.comp_left, Category.assoc, compareMap_proj] at e
  exact e


variable (U : QBox A)

/-- **The canonical chart map of `D_n` at level `N`**: the level-`N` chart of `A⁴`, then
`A⁴ → Y_n → D_n`. -/
def chartMap (N n : ℕ) : rationalSpace A U (p ^ N) ⟶ (arithObject A d L n).left :=
  rationalEnter A U (p ^ N) ≫ globalForward A d (H) n ≫ fieldProjection A d L n

/-- **Chart form of `stepIsogeny`.** On the level-`N` chart, the depth-`n+1` chart map is the
depth-`n` chart map followed by `stepIsogeny n`. -/
theorem chartMap_step (N n : ℕ) :
    chartMap A d L U N (n + 1) = chartMap A d L U N n ≫ (stepIsogeny A d L n).left := by
  rw [chartMap, chartMap, forward_stepIsogeny, Category.assoc, Category.assoc]

/-- On its own level, the chart map is the arithmetic chart projection followed by `fieldIn`. -/
theorem chartMap_self (n : ℕ) :
    chartMap A d L U n n =
      (rationalSpace A U (p ^ n)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom ((geoRing A d L n U).subtype.comp
          (arithRing A d L n U).subtype)) ≫ fieldIn A d L n U := by
  have h1 : rationalEnter A U (p ^ n) ≫ globalForward A d (H) n =
      localForward A d (H) n (extendBox A U) ≫ boxMap A d (H) n (extendBox A U) :=
    forward_restrict A d (H) n (extendBox A U)
  have h2 : boxMap A d (H) n (extendBox A U) ≫ fieldProjection A d L n =
      arithProjection A d L n U ≫ fieldIn A d L n U := by
    rw [(changed_square A d L n U).w, ← oldChart_model]
    rfl
  rw [chartMap, ← Category.assoc, h1, Category.assoc, h2, localForward, chartProjection,
    Category.assoc, ← Category.assoc (Spec.map _), ← Spec.map_comp]
  rfl


/-- Pulling back along a map that factors through the origin chart. -/
theorem appLE_through_fieldIn (n : ℕ) {X : Scheme} (g : X ⟶ arithChart A d L n U)
    (e : (⊤ : X.Opens) ≤ (g ≫ fieldIn A d L n U) ⁻¹ᵁ (fieldIn A d L n U ''ᵁ ⊤)) :
    (g ≫ fieldIn A d L n U).appLE (fieldIn A d L n U ''ᵁ ⊤) ⊤ e =
      ((fieldIn A d L n U).appIso ⊤).hom ≫ g.appTop := by
  rw [← Scheme.Hom.appLE_comp_appLE g (fieldIn A d L n U) _ ⊤ ⊤
    (Scheme.Hom.preimage_image_eq _ _).ge le_top, ← Scheme.Hom.appIso_hom']
  congr 1
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]

/-- The origin chart map sends the whole level chart into the origin open. -/
theorem chartMap_le (n : ℕ) :
    (⊤ : (rationalSpace A (originBox A) (p ^ n)).Opens) ≤
      chartMap A d L (originBox A) n n ⁻¹ᵁ originOpen A d L n := by
  intro x _
  rw [chartMap_self]
  exact ⟨_, trivial, rfl⟩

/-- **`originToLevel` is pullback along the canonical chart map.** -/
theorem originToLevel_eq_appLE (n : ℕ) (s : Γ((arithObject A d L n).left, originOpen A d L n)) :
    originToLevel A d L n s =
      ((chartMap A d L (originBox A) n n).appLE (originOpen A d L n) ⊤
        (chartMap_le A d L n)).hom s := by
  have key : ∀ (f : rationalSpace A (originBox A) (p ^ n) ⟶ (arithObject A d L n).left)
      (hf : f = chartMap A d L (originBox A) n n) (e : (⊤ : (rationalSpace A (originBox A)
        (p ^ n)).Opens) ≤ f ⁻¹ᵁ originOpen A d L n),
      (f.appLE (originOpen A d L n) ⊤ e).hom s = originToLevel A d L n s := by
    intro f hf e
    rw [chartMap_self, ← Category.assoc] at hf
    subst hf
    unfold originOpen at e ⊢
    rw [appLE_through_fieldIn, Scheme.Hom.comp_appTop,
      Scheme.toSpecΓ_appTop]
    change (Scheme.ΓSpecIso _).hom.hom ((Spec.map _).appTop.hom
      (((fieldIn A d L n (originBox A)).appIso ⊤).hom.hom s)) = _
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    rfl
  exact (key _ rfl _).symm


theorem appLE_eq_of_eq {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (W : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ W) (e' : V ≤ g ⁻¹ᵁ W) : f.appLE W V e = g.appLE W V e' := by
  subst h; rfl

theorem appTop_eq_appLE {X Y : Scheme} (f : X ⟶ Y) : f.appTop = f.appLE ⊤ ⊤ le_top := by
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]

theorem onPatch_level {V : Betti.Index → (baseExt A).Opens} {N n : ℕ}
    (hN : fixedPatches (p := p) A N V) (hn : fixedPatches (p := p) A n V)
    (g : orbitKernel A d.basis (H) N) (g' : orbitKernel A d.basis (H) n) (e : g.val = g'.val) :
    onPatch A d.basis (H) N hN g = onPatch A d.basis (H) n hn g' := by
  obtain ⟨x, hx⟩ := g
  obtain ⟨y, hy⟩ := g'
  change x = y at e
  subst e
  funext i
  apply Over.OverMorphism.ext
  simp only [onPatch, Over.homMk_left]

theorem onFour_level {V : Betti.Index → (baseExt A).Opens} {N n : ℕ}
    (hN : fixedPatches (p := p) A N V) (hn : fixedPatches (p := p) A n V)
    (g : orbitKernel A d.basis (H) N) (g' : orbitKernel A d.basis (H) n) (e : g.val = g'.val) :
    onFour A d.basis (H) N hN g = onFour A d.basis (H) n hn g' := by
  rw [onFour, onFour, onPatch_level A d L hN hn g g' e]

/-- **The level-`N` chart map of `D_n` is `K_n`-invariant.** -/
theorem chartMap_fixed (N n : ℕ) (k : deckGroup A d.basis (H) N)
    (hk : k ∈ levelSubgroup A d.basis (H) N n) :
    (onFour A d.basis (H) N (pre_stable (p := p) A N (extendBox A U).val)
      (Multiplicative.toAdd k)).left ≫ chartMap A d L U N n = chartMap A d L U N n := by
  rw [chartMap, ← Category.assoc, translate_enter, Category.assoc]
  have hm : totalMove A d.basis (H) N (Multiplicative.toAdd k) =
      totalMove A d.basis (H) n ⟨(Multiplicative.toAdd k).val, hk⟩ :=
    congrArg (fun f => f.left) (onFour_level A d L (stable_top (p := p) A N)
      (stable_top (p := p) A n) _ _ rfl)
  rw [hm, ← Category.assoc (totalMove _ _ _ _ _), global_fixed A (H) n d]

/-- Generic form: pulling back along a composite. -/
theorem appLE_comp_apply {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hfg : h = f ≫ g)
    (W : Z.Opens) (e : (⊤ : X.Opens) ≤ h ⁻¹ᵁ W) (e' : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (g ⁻¹ᵁ W))
    (t : Γ(Z, W)) : (h.appLE W ⊤ e).hom t = (f.appLE (g ⁻¹ᵁ W) ⊤ e').hom ((g.app W).hom t) := by
  subst hfg
  change _ = (g.app W ≫ f.appLE (g ⁻¹ᵁ W) ⊤ e').hom t
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

/-- Generic form: pullbacks along an invariant map are fixed. -/
theorem appLE_fixed_apply {X Y : Scheme} (δ : X ⟶ X) (h : X ⟶ Y) (hδ : δ ≫ h = h)
    (W : Y.Opens) (e : (⊤ : X.Opens) ≤ h ⁻¹ᵁ W) (t : Γ(Y, W)) :
    (δ.appTop).hom ((h.appLE W ⊤ e).hom t) = (h.appLE W ⊤ e).hom t := by
  rw [appTop_eq_appLE]
  change (h.appLE W ⊤ e ≫ δ.appLE ⊤ ⊤ le_top).hom t = _
  rw [Scheme.Hom.appLE_comp_appLE, appLE_eq_of_eq hδ _ _ _ e]

attribute [local instance] levelAction

/-- **Pullbacks from `D_n` are `K_n`-fixed on the level-`N` chart.** -/
theorem chartPull_fixed (N n : ℕ) (W : (arithObject A d L n).left.Opens)
    (e : (⊤ : (rationalSpace A U (p ^ N)).Opens) ≤ chartMap A d L U N n ⁻¹ᵁ W)
    (t : Γ((arithObject A d L n).left, W)) :
    ((chartMap A d L U N n).appLE W ⊤ e).hom t ∈
      towerFixedRing A U d.basis (H) N n ⊤ :=
  ⟨trivial, fun k hk => appLE_fixed_apply _ _ (chartMap_fixed A d L U N n k hk) W e t⟩

/-- The step chart map lands where the depth-`n+1` chart map does. -/
theorem chartMap_step_le (N n : ℕ) (W : (arithObject A d L (n + 1)).left.Opens)
    (e : (⊤ : (rationalSpace A U (p ^ N)).Opens) ≤ chartMap A d L U N (n + 1) ⁻¹ᵁ W) :
    (⊤ : (rationalSpace A U (p ^ N)).Opens) ≤
      chartMap A d L U N n ⁻¹ᵁ ((stepIsogeny A d L n).left ⁻¹ᵁ W) := fun x hx => by
  have h : chartMap A d L U N (n + 1) x ∈ W := e hx
  rw [chartMap_step, Scheme.Hom.comp_apply] at h
  exact h

/-- **Chart form of `stepIsogeny` on rings.** Pulling a section of `D_{n+1}` back to the
level-`N` chart is the same as pulling it back along `stepIsogeny n` to `D_n` and then to
the chart. -/
theorem chartPull_step (N n : ℕ) (W : (arithObject A d L (n + 1)).left.Opens)
    (e : (⊤ : (rationalSpace A U (p ^ N)).Opens) ≤ chartMap A d L U N (n + 1) ⁻¹ᵁ W)
    (t : Γ((arithObject A d L (n + 1)).left, W)) :
    ((chartMap A d L U N (n + 1)).appLE W ⊤ e).hom t =
      ((chartMap A d L U N n).appLE ((stepIsogeny A d L n).left ⁻¹ᵁ W) ⊤
        (chartMap_step_le A d L U N n W e)).hom (((stepIsogeny A d L n).left.app W).hom t) :=
  appLE_comp_apply _ _ _ (chartMap_step A d L U N n) W e _ t

/-- **The canonical-chart lattice is a stalk lattice.** `originLattice R` is the stalk lattice
of the germs at the identity of the sections in `R`. -/
theorem originLattice_eq_stalkLattice (n : ℕ) (R : Subring (arithRing A d L n (originBox A))) :
    originLattice A d L n R =
      stalkLattice L (arithObject A d L n)
        ((fun r => ((arithObject A d L n).left.presheaf.germ (originOpen A d L n)
            (identityPoint L (arithObject A d L n)) (identity_mem_originOpen A d L n)).hom
          ((originSections A d L n).inv.hom r)) '' (R : Set (arithRing A d L n (originBox A)))) := by
  ext x
  rw [mem_originLattice]
  constructor
  · rintro h _ ⟨r, hr, rfl⟩
    rw [stalkDeriv_germ L (originOpen_affine A d L n) (identity_mem_originOpen A d L n)]
    exact h r hr
  · intro h r hr
    have := h _ ⟨r, hr, rfl⟩
    rw [stalkDeriv_germ L (originOpen_affine A d L n) (identity_mem_originOpen A d L n)] at this
    exact this

/-- A finite generating set of the origin-chart ring of `D_0`. -/
theorem exists_origin_generators :
    ∃ S : Finset Γ((arithObject A d L 0).left, originOpen A d L 0),
      @Algebra.adjoin L Γ((arithObject A d L 0).left, originOpen A d L 0) _ _
        (chartBaseMap L (originOpen A d L 0)).toAlgebra
        (S : Set Γ((arithObject A d L 0).left, originOpen A d L 0)) = ⊤ := by
  have hft1 : ((arithObject A d L 0).hom.appLE ⊤ (originOpen A d L 0) le_top).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE (arithObject A d L 0).hom
      (isAffineOpen_top (numberBase L)) (originOpen_affine A d L 0) le_top
  have hft2 : ((Scheme.ΓSpecIso (CommRingCat.of L)).inv).hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.symm.surjective
  have hft : (chartBaseMap L (originOpen A d L 0)).FiniteType := hft1.comp hft2
  let : Algebra L Γ((arithObject A d L 0).left, originOpen A d L 0) :=
    (chartBaseMap L (originOpen A d L 0)).toAlgebra
  have hftAlg : Algebra.FiniteType L Γ((arithObject A d L 0).left, originOpen A d L 0) := hft
  exact hftAlg.out

/-- Germs of structure constants are the stalk constants. -/
theorem germ_chartBaseMap {G : FieldVariety L} [GrpObj G] (U : G.left.Opens)
    (he : identityPoint L G ∈ U) (l : L) :
    (G.left.presheaf.germ U _ he).hom (chartBaseMap L U l) = stalkBaseMap L G l := by
  have h : chartBaseMap L U l = G.left.presheaf.map (homOfLE le_top).op (chartBaseMap L ⊤ l) := by
    unfold chartBaseMap
    rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE_map]
  rw [h, G.left.presheaf.germ_res_apply]
  rfl

/-- **Centred origin generators**: a finite generating set of the origin-chart ring of `D_0`
all of whose members vanish at the identity (`r ↦ r - r(0)`). -/
theorem exists_origin_generators_centred :
    ∃ S : Finset Γ((arithObject A d L 0).left, originOpen A d L 0),
      @Algebra.adjoin L Γ((arithObject A d L 0).left, originOpen A d L 0) _ _
        (chartBaseMap L (originOpen A d L 0)).toAlgebra
        (S : Set Γ((arithObject A d L 0).left, originOpen A d L 0)) = ⊤ ∧
      ∀ r ∈ S, stalkEval L (arithObject A d L 0)
        (((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
          (identity_mem_originOpen A d L 0)).hom r) = 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_origin_generators A d L
  let : Algebra L Γ((arithObject A d L 0).left, originOpen A d L 0) :=
    (chartBaseMap L (originOpen A d L 0)).toAlgebra
  let c : Γ((arithObject A d L 0).left, originOpen A d L 0) →
      Γ((arithObject A d L 0).left, originOpen A d L 0) := fun r =>
    r - chartBaseMap L (originOpen A d L 0) (stalkEval L (arithObject A d L 0)
      (((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
        (identity_mem_originOpen A d L 0)).hom r))
  refine ⟨S.image c, eq_top_iff.mpr ?_, ?_⟩
  · rw [← hS]
    refine Algebra.adjoin_le fun r hr => ?_
    have e : r = c r + algebraMap L _ (stalkEval L (arithObject A d L 0)
        (((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
          (identity_mem_originOpen A d L 0)).hom r)) := (sub_add_cancel _ _).symm
    rw [e]
    refine Subalgebra.add_mem _ (Algebra.subset_adjoin ?_) (Subalgebra.algebraMap_mem _ _)
    rw [Finset.coe_image]
    exact ⟨r, hr, rfl⟩
  · intro r hr
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hr
    simp only [c, map_sub, germ_chartBaseMap, stalkEval_baseScalar, sub_self]

/-- Multiplication by `p` on `A⁴` acts on each rational coordinate by `[p]`. -/
theorem power_coord (m : ℕ) (i : Index) :
    ((𝟙 (totalObject A)) ^ m).left ≫ rationalCoord A i = rationalCoord A i ≫ rationalPower A m := by
  have h := congrFun (coords_power A (𝟙 (totalObject A)) m) i
  have e := congrArg (fun a : Additive (rationalTest (totalObject A) ⟶ A) => a.toMul.left) h
  change (((𝟙 (totalObject A)) ^ m).left ≫ totalCoord A i) ≫ forgetBase A =
    ((m • sourceCoords A (totalObject A) (𝟙 _)) i).toMul.left at e
  rw [Category.assoc] at e
  refine e.trans ?_
  change ((sourceCoords A (totalObject A) (𝟙 _) i).toMul ^ m).left = _
  rw [← Category.comp_id (sourceCoords A (totalObject A) (𝟙 _) i).toMul, ← MonObj.comp_pow]
  rfl

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem rationalPower_mul (a b : ℕ) :
    rationalPower A a ≫ rationalPower A b = rationalPower A (a * b) := by
  change (((𝟙 A) ^ a) ≫ (𝟙 A) ^ b).left = ((𝟙 A) ^ (a * b)).left
  rw [MonObj.comp_pow, Category.comp_id, ← pow_mul]

omit [Fact p.Prime] in
theorem power_maps_chart (N : ℕ) :
    Set.range (rationalEnter A U (p ^ (N + 1)) ≫ ((𝟙 (totalObject A)) ^ p).left) ⊆
      Set.range (rationalEnter A U (p ^ N)) := by
  rintro _ ⟨y, rfl⟩
  have hy := (rational_member A U (p ^ (N + 1)) (rationalEnter A U (p ^ (N + 1)) y)).mp ⟨y, rfl⟩
  apply (rational_member A U (p ^ N) _).mpr
  intro i
  show rationalPower A (p ^ N) ((rationalEnter A U (p ^ (N + 1)) ≫ ((𝟙 (totalObject A)) ^ p).left ≫
    rationalCoord A i) y) ∈ U.val i
  rw [power_coord, ← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, rationalPower_mul,
    ← pow_succ']
  exact hy i

/-- **Multiplication by `p` between level charts**, `[p^{N+1}]⁻¹U → [p^N]⁻¹U`. -/
def pChart (N : ℕ) : rationalSpace A U (p ^ (N + 1)) ⟶ rationalSpace A U (p ^ N) :=
  IsOpenImmersion.lift (rationalEnter A U (p ^ N))
    (rationalEnter A U (p ^ (N + 1)) ≫ ((𝟙 (totalObject A)) ^ p).left) (power_maps_chart A U N)

omit [Fact p.Prime] in
theorem pChart_enter (N : ℕ) :
    pChart A U N ≫ rationalEnter A U (p ^ N) =
      rationalEnter A U (p ^ (N + 1)) ≫ ((𝟙 (totalObject A)) ^ p).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- **Chart form of the back map `v_n`.** If `stepIsogeny n ≫ v = [p]`, the depth-`n+1` chart
map at level `N+1` followed by `v` is `[p]` into the level-`N` chart followed by the depth-`n`
chart map. -/
theorem chartMap_back (N n : ℕ) (v : arithObject A d L (n + 1) ⟶ arithObject A d L n)
    (hv : stepIsogeny A d L n ≫ v = (𝟙 (arithObject A d L n)) ^ p) :
    chartMap A d L U (N + 1) (n + 1) ≫ v.left = pChart A U N ≫ chartMap A d L U N n := by
  rw [chartMap, chartMap, Category.assoc, Category.assoc, forward_stepBack A d L n v hv,
    ← Category.assoc (pChart A U N), pChart_enter, Category.assoc]

attribute [local instance] levelAction in
/-- **`[p]^*` carries `K_n`-fixed pullbacks to `K_{n+1}`-fixed functions.** For a section `t` of
`D_n`, pulling back to the level-`N` chart and then along `[p]` gives the pullback of `v^* t`
along the depth-`n+1` chart map at level `N+1`, which is `K_{n+1}`-fixed. -/
theorem pChart_pull (N n : ℕ) (v : arithObject A d L (n + 1) ⟶ arithObject A d L n)
    (hv : stepIsogeny A d L n ≫ v = (𝟙 (arithObject A d L n)) ^ p)
    (W : (arithObject A d L n).left.Opens)
    (e : (⊤ : (rationalSpace A U (p ^ N)).Opens) ≤ chartMap A d L U N n ⁻¹ᵁ W)
    (e' : (⊤ : (rationalSpace A U (p ^ (N + 1))).Opens) ≤
      chartMap A d L U (N + 1) (n + 1) ⁻¹ᵁ (v.left ⁻¹ᵁ W))
    (t : Γ((arithObject A d L n).left, W)) :
    ((pChart A U N).appTop).hom (((chartMap A d L U N n).appLE W ⊤ e).hom t) =
        ((chartMap A d L U (N + 1) (n + 1)).appLE (v.left ⁻¹ᵁ W) ⊤ e').hom
          ((v.left.app W).hom t) ∧
      ((pChart A U N).appTop).hom (((chartMap A d L U N n).appLE W ⊤ e).hom t) ∈
        towerFixedRing A U d.basis (H) (N + 1) (n + 1) ⊤ := by
  have key : ((pChart A U N).appTop).hom (((chartMap A d L U N n).appLE W ⊤ e).hom t) =
      ((chartMap A d L U (N + 1) (n + 1)).appLE (v.left ⁻¹ᵁ W) ⊤ e').hom
        ((v.left.app W).hom t) := by
    rw [appTop_eq_appLE]
    change ((chartMap A d L U N n).appLE W ⊤ e ≫ (pChart A U N).appLE ⊤ ⊤ le_top).hom t = _
    rw [Scheme.Hom.appLE_comp_appLE]
    exact appLE_comp_apply _ _ _ (chartMap_back A d L U N n v hv).symm W
      (fun x _ => e (show pChart A U N x ∈ ⊤ from trivial)) e' t
  exact ⟨key, key ▸ chartPull_fixed A d L U (N + 1) (n + 1) _ e' _⟩

set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false

/-- The chosen generators of the origin-chart ring of `D_0`. -/
def originGens : Finset Γ((arithObject A d L 0).left, originOpen A d L 0) :=
  (exists_origin_generators_centred A d L).choose

/-- The centred origin generators generate the origin-chart ring. -/
theorem originGens_adjoin_top :
    @Algebra.adjoin L Γ((arithObject A d L 0).left, originOpen A d L 0) _ _
      (chartBaseMap L (originOpen A d L 0)).toAlgebra
      (originGens A d L : Set Γ((arithObject A d L 0).left, originOpen A d L 0)) = ⊤ :=
  (exists_origin_generators_centred A d L).choose_spec.1

/-- **The origin generators vanish at the identity.** -/
theorem originGens_eval_zero : ∀ r ∈ originGens A d L, stalkEval L (arithObject A d L 0)
    (((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
      (identity_mem_originOpen A d L 0)).hom r) = 0 :=
  (exists_origin_generators_centred A d L).choose_spec.2

attribute [local instance] tangentModule

/-- **The tangent lattice tower on the canonical origin chart**, read in `T_0(D_0)`. -/
def originTowerLattice (n : ℕ) : AddSubgroup (Additive (isogenyTangent L A d 0)) :=
  towerLattice L p (arithObject A d L) (arithIsogeny A d L)
    (identity_mem_originOpen A d L 0) (originGens A d L) n

/-- The base of the canonical-chart tower is the chart lattice of the origin generators. -/
theorem originTowerLattice_zero (eq : L.fixingSubgroup = principalFrame A d.basis) :
    originTowerLattice A d L 0 =
      chartLattice L (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)
        (originGens A d L : Set Γ((arithObject A d L 0).left, originOpen A d L 0)) := by
  rw [← integralStalkSubring_lattice_eq L p (originOpen_affine A d L 0)
    (identity_mem_originOpen A d L 0) (originGens A d L)]
  obtain ⟨v0, hv0_hom, h0v, -⟩ := arithIsogeny_back_pair A d L 0 eq
  rw [pow_zero, pow_one] at h0v
  have := hv0_hom
  have hcomp0 : identityStalkMap L v0 ≫ identityStalkMap L (arithIsogeny A d L 0) =
      𝟙 (identityStalk L (arithObject A d L 0)) := by
    rw [← identityStalkMap_comp, identityStalkMap_congr L h0v, identityStalkMap_id]
  ext x
  rw [originTowerLattice, mem_towerLattice]
  constructor
  · intro hx s0 hs0
    have heq : (identityStalkMap L (arithIsogeny A d L 0)).hom
        ((identityStalkMap L v0).hom s0) = s0 := congrArg (fun u => u.hom s0) hcomp0
    have hmem := hx ((identityStalkMap L v0).hom s0) (by rw [heq]; exact hs0)
    rwa [heq] at hmem
  · intro hx t ht
    exact hx _ ht

/-- **The canonical-chart tower and its exponents.** Increasing, `p`-bounded, full rank, with
`[M_{n+1} : M_n] = p^{d_n}`, `[M_n : p M_{n+1}] = p^{d_n^∨}` and
`d_n + d_n^∨ = dim_ℚ T_0(D_0)`. Its base lattice is the chart lattice of the origin
generators. -/
theorem origin_tower_spec [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis) :
    originTowerLattice A d L 0 =
      chartLattice L (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)
        (originGens A d L : Set Γ((arithObject A d L 0).left, originOpen A d L 0)) ∧
    (∀ n, originTowerLattice A d L n ≤ originTowerLattice A d L (n + 1)) ∧
    (∀ n, smulSubgroup p (originTowerLattice A d L (n + 1)) ≤ originTowerLattice A d L n) ∧
    (∀ n, ∀ v : Additive (isogenyTangent L A d 0), ∃ m : ℕ, m ≠ 0 ∧
      m • v ∈ originTowerLattice A d L n) ∧
    (∀ n,
      Finite (originTowerLattice A d L (n + 1) ⧸
        (originTowerLattice A d L n).addSubgroupOf (originTowerLattice A d L (n + 1))) ∧
      Finite (originTowerLattice A d L n ⧸
        (smulSubgroup p (originTowerLattice A d L (n + 1))).addSubgroupOf
          (originTowerLattice A d L n)) ∧
      ∃ d_n d_nDual : ℕ,
        Nat.card (originTowerLattice A d L (n + 1) ⧸
          (originTowerLattice A d L n).addSubgroupOf (originTowerLattice A d L (n + 1))) =
            p ^ d_n ∧
        Nat.card (originTowerLattice A d L n ⧸
          (smulSubgroup p (originTowerLattice A d L (n + 1))).addSubgroupOf
            (originTowerLattice A d L n)) = p ^ d_nDual ∧
        d_n + d_nDual =
          Module.finrank L (Additive (isogenyTangent L A d 0)) * Module.finrank ℚ L) := by
  have : Module.Finite L (Additive (isogenyTangent L A d 0)) := isogenyTangent_finite A d L 0
  have h0_iso : ∃ v0 : arithObject A d L 0 ⟶ arithObject A d L 0,
      IsMonHom v0 ∧ arithIsogeny A d L 0 ≫ v0 = 𝟙 (arithObject A d L 0) := by
    obtain ⟨v0, hv0_hom, h0v, -⟩ := arithIsogeny_back_pair A d L 0 eq
    rw [pow_zero, pow_one] at h0v
    exact ⟨v0, hv0_hom, h0v⟩
  have hback : ∀ n, ∃ vn : arithObject A d L (n + 1) ⟶ arithObject A d L n,
      IsMonHom vn ∧ stepIsogeny A d L n ≫ vn = (𝟙 (arithObject A d L n)) ^ p := by
    intro n
    obtain ⟨vn, hvn_hom, hsv, -⟩ := step_back_pair A d L n eq
    exact ⟨vn, hvn_hom, hsv⟩
  obtain ⟨R_ring, M', hM, mono, step, span, bal⟩ := generic_fullRank_tower L
    (arithObject A d L) (arithIsogeny A d L) (stepIsogeny A d L) (arithIsogeny_step A d L)
    h0_iso hback (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)
    (originGens A d L) (originGens_adjoin_top A d L)
  have e : M' = originTowerLattice A d L := funext fun n => by
    rw [(hM n).2, (hM n).1]
    rfl
  subst e
  exact ⟨originTowerLattice_zero A d L eq, mono, step, span, bal⟩

/-- The step exponent `log_p [M_{n+1} : M_n]` of the canonical-chart tower. -/
def originStepExp (n : ℕ) : ℕ :=
  Nat.log p (Nat.card (originTowerLattice A d L (n + 1) ⧸
    (originTowerLattice A d L n).addSubgroupOf (originTowerLattice A d L (n + 1))))

/-- The dual step exponent `log_p [M_n : p M_{n+1}]` of the canonical-chart tower. -/
def originDualExp (n : ℕ) : ℕ :=
  Nat.log p (Nat.card (originTowerLattice A d L n ⧸
    (smulSubgroup p (originTowerLattice A d L (n + 1))).addSubgroupOf (originTowerLattice A d L n)))

/-- **Exact step exponents on the canonical chart.** -/
theorem origin_exponent_spec [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)
    (n : ℕ) :
    Nat.card (originTowerLattice A d L (n + 1) ⧸
        (originTowerLattice A d L n).addSubgroupOf (originTowerLattice A d L (n + 1))) =
      p ^ originStepExp A d L n ∧
    Nat.card (originTowerLattice A d L n ⧸
        (smulSubgroup p (originTowerLattice A d L (n + 1))).addSubgroupOf
          (originTowerLattice A d L n)) = p ^ originDualExp A d L n ∧
    originStepExp A d L n + originDualExp A d L n =
      Module.finrank L (Additive (isogenyTangent L A d 0)) * Module.finrank ℚ L := by
  obtain ⟨-, -, -, -, bal⟩ := origin_tower_spec A d L eq
  obtain ⟨-, -, a, b, ha, hb, hab⟩ := bal n
  have one : 1 < p := (Fact.out : p.Prime).one_lt
  have ea : originStepExp A d L n = a := by unfold originStepExp; rw [ha, Nat.log_pow one]
  have eb : originDualExp A d L n = b := by unfold originDualExp; rw [hb, Nat.log_pow one]
  rw [ea, eb]
  exact ⟨ha, hb, hab⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
