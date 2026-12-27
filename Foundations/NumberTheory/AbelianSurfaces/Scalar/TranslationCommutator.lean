/- Ravel Project, various models
Scalar comparison of local lifts of translations on a line bundle. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TranslationCharts
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped CategoryTheory.MonObj

noncomputable section

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

theorem translate_globalUnit (x : Points A) (u : Γ(baseExt A, ⊤)ˣ) :
    Units.map (translateG A x).appTop.hom.toMonoidHom u = u := by
  have overBase : translateG A x ≫ projection A = projection A := affine_over A 1 x
  have pullback : (projection A).appTop ≫ (translateG A x).appTop =
      (projection A).appTop := by rw [← Scheme.Hom.comp_appTop, overBase]
  let c := Units.map (liftPoint A 0).appTop.hom.toMonoidHom u
  calc
    _ = Units.map (translateG A x).appTop.hom.toMonoidHom
        (Units.map (projection A).appTop.hom.toMonoidHom c) :=
      congrArg _ (globalUnit_eq_pullback_origin A u).symm
    _ = Units.map ((projection A).appTop ≫ (translateG A x).appTop).hom.toMonoidHom c := rfl
    _ = u := by rw [pullback]; exact globalUnit_eq_pullback_origin A u

/-- The spectrum map induced by a field automorphism of the scalar field. -/
abbrev closureOnSpec (g : Galois) : Spec (.of Closure) ⟶ Spec (.of Closure) :=
  Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)

/-- Change scalars on the base change by the scheme map induced by a Galois element. -/
def baseExtOnSpec (g : Galois) : baseExt A ⟶ baseExt A :=
  pullback.lift (forgetBase A) (projection A ≫ closureOnSpec g) (by
    let structural : Spec (.of Closure) ⟶ Base := geometricPoint.hom
    have overBase : closureOnSpec g ≫ structural = structural := (onSpec g).w
    change forgetBase A ≫ A.hom = (projection A ≫ closureOnSpec g) ≫ structural
    exact (pullback.condition (f := A.hom) (g := geometricPoint.hom)).trans
      ((Category.assoc (projection A) (closureOnSpec g) structural).trans
        (congrArg (projection A ≫ ·) overBase)).symm)

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem baseExtOnSpec_projection (g : Galois) :
    baseExtOnSpec A g ≫ projection A = projection A ≫ closureOnSpec g :=
  pullback.lift_snd _ _ _

/-- Evaluation of a global unit at the lifted origin is semilinear. -/
theorem origin_eval_baseExtOnSpec (g : Galois) (u : Γ(baseExt A, ⊤)ˣ) :
    Units.map (liftPoint A 0).appTop.hom.toMonoidHom
      (Units.map (baseExtOnSpec A g).appTop.hom.toMonoidHom u) =
    Units.map (closureOnSpec g).appTop.hom.toMonoidHom
      (Units.map (liftPoint A 0).appTop.hom.toMonoidHom u) := by
  have h : liftPoint A 0 ≫ baseExtOnSpec A g = closureOnSpec g ≫ liftPoint A 0 := by
    apply pullback.hom_ext
    · rw [Category.assoc, show baseExtOnSpec A g ≫ forgetBase A = forgetBase A from
        pullback.lift_fst _ _ _, lift_fst, Category.assoc, lift_fst]
      have hz := congrArg (fun x : Points A => x.toMul.left) (map_zero (action A g))
      exact hz.symm
    · change (liftPoint A 0 ≫ baseExtOnSpec A g) ≫ projection A =
        (closureOnSpec g ≫ liftPoint A 0) ≫ projection A
      rw [Category.assoc, baseExtOnSpec_projection, ← Category.assoc (liftPoint A 0),
        lift_snd, Category.id_comp, Category.assoc, lift_snd, Category.comp_id]
  apply Units.ext
  change ((baseExtOnSpec A g).appTop ≫ (liftPoint A 0).appTop) u.val =
    ((liftPoint A 0).appTop ≫ (closureOnSpec g).appTop) u.val
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h]

private def baseExtOnSpecOver (g : Galois) : baseObject A ⟶ baseObject A :=
  Over.homMk (baseExtOnSpec A g) (by
    change baseExtOnSpec A g ≫ projection A ≫ geometricPoint.hom =
      projection A ≫ geometricPoint.hom
    have base : closureOnSpec g ≫ geometricPoint.hom = geometricPoint.hom := (onSpec g).w
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ geometricPoint.hom) (baseExtOnSpec_projection A g)).trans
        ((Category.assoc _ _ _).trans (congrArg (projection A ≫ ·) base))))

/-- The Galois base map conjugates actual scheme translations. -/
theorem translate_baseExtOnSpec (g : Galois) (x : Points A) :
    baseExtOnSpec A g ≫ translateG A x =
      translateG A (action A g x) ≫ baseExtOnSpec A g := by
  have universalEq : baseExtOnSpecOver A g ≫ universal A = universal A :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have baseEq : baseExtOnSpecOver A g ≫ baseMap A = baseMap A ≫ onSpec g :=
    Over.OverMorphism.ext (baseExtOnSpec_projection A g)
  have affineEq :
      baseExtOnSpecOver A g ≫ affinePoint A 1 x = affinePoint A 1 (action A g x) := by
    rw [affinePoint, MonObj.comp_mul, MonObj.comp_pow, universalEq, ← Category.assoc, baseEq,
      Category.assoc]
    rfl
  have first (y : Points A) : translateG A y ≫ forgetBase A = (affinePoint A 1 y).left :=
    pullback.lift_fst _ _ _
  have second (y : Points A) : translateG A y ≫ projection A = projection A := affine_over A 1 y
  apply pullback.hom_ext
  · change (baseExtOnSpec A g ≫ translateG A x) ≫ forgetBase A =
      (translateG A (action A g x) ≫ baseExtOnSpec A g) ≫ forgetBase A
    rw [Category.assoc, first, Category.assoc, show baseExtOnSpec A g ≫ forgetBase A =
      forgetBase A from pullback.lift_fst _ _ _, first]
    exact congrArg (fun f : baseObject A ⟶ A => f.left) affineEq
  · change (baseExtOnSpec A g ≫ translateG A x) ≫ projection A =
      (translateG A (action A g x) ≫ baseExtOnSpec A g) ≫ projection A
    rw [Category.assoc, second, baseExtOnSpec_projection, Category.assoc,
      baseExtOnSpec_projection, ← Category.assoc (translateG A (action A g x)), second]

/-- Multiplication carries a translation by `x` to translation by `m • x`. -/
theorem translate_multiplication (m : ℕ) (x : Points A) :
    affineMap A m 0 ≫ translateG A (m • x) = translateG A x ≫ affineMap A m 0 := by
  have overBase (n : ℕ) (t : Points A) : affineMap A n t ≫ projection A = projection A :=
    affine_over A n t
  change affineMap A m 0 ≫ affineMap A 1 (m • x) =
    affineMap A 1 x ≫ affineMap A m 0
  apply ext_points A
  · rw [Category.assoc, overBase, overBase]
  · rw [Category.assoc, overBase, overBase]
  · intro z
    change affineMap A 1 (m • x) (affineMap A m 0 (evaluate A z)) =
      affineMap A m 0 (affineMap A 1 x (evaluate A z))
    simp only [affine_on_point, one_smul, add_zero, smul_add]

namespace LineBundleFrames

variable {X : Scheme} {I : Type}

def restrict {U V : X.Opens} (h : V ≤ U) : Γ(X, U)ˣ →* Γ(X, V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom

private theorem glueUnits (U : I → X.Opens) (cover : ⊤ ≤ iSup U)
    (u : ∀ i, Γ(X, U i)ˣ)
    (compatible : ∀ i j, restrict inf_le_left (u i) = restrict inf_le_right (u j)) :
    ∃! v : Γ(X, ⊤)ˣ, ∀ i, restrict le_top v = u i := by
  have glue (s : ∀ i, Γ(X, U i)ˣ)
      (hs : ∀ i j, restrict inf_le_left (s i) = restrict inf_le_right (s j)) :=
    X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) cover
      (fun i => (s i : Γ(X, U i))) (fun i j => congrArg Units.val (hs i j))
  obtain ⟨v, hv, unique⟩ := glue u compatible
  obtain ⟨w, hw, _⟩ := glue (fun i => (u i)⁻¹) (fun i j => by rw [map_inv, map_inv, compatible])
  change ∀ i, (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom v = (u i).val at hv
  change ∀ i, (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom w = ((u i)⁻¹).val at hw
  have inverse : v * w = 1 := by
    obtain ⟨one, _, uniq⟩ := glue (fun _ => 1) (fun _ _ => by simp)
    have h₁ : (1 : Γ(X, ⊤)) = one := uniq 1 (fun i =>
      map_one (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom)
    have h₂ : v * w = one := uniq (v * w) (fun i => by
      change (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom (v * w) = _
      let r := (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom
      exact (r.map_mul v w).trans
        ((congrArg₂ (· * ·) (hv i) (hw i)).trans (u i).val_inv))
    exact h₂.trans h₁.symm
  refine ⟨⟨v, w, inverse, (mul_comm (w : Γ(X, ⊤)) v).trans inverse⟩, ?_, ?_⟩
  · intro i
    exact Units.ext (hv i)
  · intro v' h
    apply Units.ext
    exact unique _ (fun i => congrArg Units.val (h i))

/-- Transition units of a line bundle in local frames. -/
structure Cocycle (U : I → X.Opens) where
  transition (i j : I) : Γ(X, U i ⊓ U j)ˣ
  cocycle (i j k : I) :
    restrict (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left) (transition i j) *
      restrict (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right) (transition j k) =
    restrict (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right) (transition i k)

/-- An isomorphism in local frames, with source and target on a common cover. -/
structure FrameIso {U : I → X.Opens} (source target : Cocycle U) where
  unit (i : I) : Γ(X, U i)ˣ
  overlap (i j : I) :
    restrict inf_le_left (unit i) * source.transition i j =
      restrict inf_le_right (unit j) * target.transition i j

variable {U : I → X.Opens} {source target : Cocycle U}

/-- The two coordinate expressions of the ratio coincide on every overlap. -/
theorem frameRatio_overlap (f g : FrameIso source target) (i j : I) :
    restrict inf_le_left (f.unit i / g.unit i) =
      restrict inf_le_right (f.unit j / g.unit j) := by
  rw [map_div, map_div, div_eq_div_iff_mul_eq_mul]
  apply mul_right_cancel (b := source.transition i j)
  calc
    _ = restrict inf_le_right (g.unit j) *
        (restrict inf_le_left (f.unit i) * source.transition i j) := by ac_rfl
    _ = restrict inf_le_right (f.unit j) *
        (restrict inf_le_right (g.unit j) * target.transition i j) := by
          rw [f.overlap]; ac_rfl
    _ = _ := by rw [← g.overlap]; ac_rfl

/-- The ratio of two isomorphisms between the same line bundles is a unique global unit. -/
theorem existsUnique_frameRatio (cover : ⊤ ≤ iSup U) (f g : FrameIso source target) :
    ∃! u : Γ(X, ⊤)ˣ, ∀ i, restrict le_top u = f.unit i / g.unit i :=
  glueUnits U cover _ (frameRatio_overlap f g)

/-- Compose isomorphisms between line bundles on the same cover. -/
def FrameIso.comp {middle : Cocycle U} (f : FrameIso source middle)
    (g : FrameIso middle target) : FrameIso source target where
  unit i := g.unit i * f.unit i
  overlap i j := by
    simp only [map_mul, mul_assoc]
    rw [f.overlap, ← mul_assoc, mul_comm (restrict inf_le_left (g.unit i)), mul_assoc,
      g.overlap, ← mul_assoc, mul_comm (restrict inf_le_right (f.unit j)), mul_assoc]

/-- Inverse in the same local frames. -/
def FrameIso.symm (f : FrameIso source target) : FrameIso target source where
  unit i := (f.unit i)⁻¹
  overlap i j := by
    rw [map_inv, map_inv]
    let a : Γ(X, U i ⊓ U j)ˣ := restrict inf_le_left (f.unit i)
    let b : Γ(X, U i ⊓ U j)ˣ := restrict inf_le_right (f.unit j)
    apply mul_left_cancel (a := a * b)
    calc
      _ = (a * a⁻¹) * (b * target.transition i j) := by ac_rfl
      _ = b * target.transition i j := by rw [mul_inv_cancel, one_mul]
      _ = a * source.transition i j := (f.overlap i j).symm
      _ = (b * b⁻¹) * (a * source.transition i j) := by rw [mul_inv_cancel, one_mul]
      _ = _ := by ac_rfl


def pullUnit (f : X ⟶ X) {V W : X.Opens} (stable : W ≤ f ⁻¹ᵁ V) :
    Γ(X, V)ˣ →* Γ(X, W)ˣ :=
  Units.map (f.appLE V W stable).hom.toMonoidHom

private theorem pullUnit_restrict (f : X ⟶ X) {V V' W W' : X.Opens}
    (h : V' ≤ V) (h' : W' ≤ W)
    (v : W ≤ f ⁻¹ᵁ V) (w : W' ≤ f ⁻¹ᵁ V') (u : Γ(X, V)ˣ) :
    pullUnit f w (restrict h u) = restrict h' (pullUnit f v u) := by
  apply Units.ext
  change (X.presheaf.map (homOfLE h).op ≫ f.appLE V' W' w) (u : Γ(X, V)) =
    (f.appLE V W v ≫ X.presheaf.map (homOfLE h').op) (u : Γ(X, V))
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

private theorem pullUnit_comp (f g : X ⟶ X) {U V W : X.Opens}
    (hf : W ≤ f ⁻¹ᵁ V) (hg : V ≤ g ⁻¹ᵁ U) (hfg : W ≤ (f ≫ g) ⁻¹ᵁ U)
    (u : Γ(X, U)ˣ) :
    pullUnit f hf (pullUnit g hg u) = pullUnit (f ≫ g) hfg u := by
  apply Units.ext
  change (g.appLE U V hg ≫ f.appLE V W hf) (u : Γ(X, U)) =
    (f ≫ g).appLE U W hfg (u : Γ(X, U))
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem inf_stable (f : X ⟶ X) {V W V' W' : X.Opens}
    (v : V' ≤ f ⁻¹ᵁ V) (w : W' ≤ f ⁻¹ᵁ W) : V' ⊓ W' ≤ f ⁻¹ᵁ (V ⊓ W) :=
  fun _ h => ⟨v h.1, w h.2⟩

/-- The tensor power in the specified local frames. -/
def Cocycle.pow (L : Cocycle U) (m : ℕ) : Cocycle U where
  transition i j := L.transition i j ^ m
  cocycle i j k := by simp only [map_pow, ← mul_pow, L.cocycle]

/-- Pullback of the transition functions along the scheme map. -/
def Cocycle.pull (L : Cocycle U) (f : X ⟶ X) {W : I → X.Opens}
    (stable : ∀ i, W i ≤ f ⁻¹ᵁ U i) : Cocycle W where
  transition i j := pullUnit f (inf_stable f (stable i) (stable j)) (L.transition i j)
  cocycle i j k := by
    let h := inf_stable f (inf_stable f (stable i) (stable j)) (stable k)
    rw [← pullUnit_restrict f (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j) inf_le_left _ h,
      ← pullUnit_restrict f
        (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right) _ _ h,
      ← pullUnit_restrict f
        (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right) _ _ h, ← map_mul, L.cocycle]

/-- Pullback of local frame isomorphisms uses the structure sheaf map. -/
def FrameIso.pull (e : FrameIso source target) (f : X ⟶ X) {W : I → X.Opens}
    (stable : ∀ i, W i ≤ f ⁻¹ᵁ U i) : FrameIso (source.pull f stable) (target.pull f stable) where
  unit i := pullUnit f (stable i) (e.unit i)
  overlap i j := by
    let h := inf_stable f (stable i) (stable j)
    simp only [Cocycle.pull]
    rw [← pullUnit_restrict f (inf_le_left : U i ⊓ U j ≤ U i) inf_le_left _ h,
      ← pullUnit_restrict f (inf_le_right : U i ⊓ U j ≤ U j) inf_le_right _ h,
      ← map_mul, e.overlap, map_mul]

private theorem Cocycle.pull_comp (L : Cocycle U) (f g : X ⟶ X) {V W : I → X.Opens}
    (hf : ∀ i, W i ≤ f ⁻¹ᵁ V i) (hg : ∀ i, V i ≤ g ⁻¹ᵁ U i)
    (hfg : ∀ i, W i ≤ (f ≫ g) ⁻¹ᵁ U i) :
    (L.pull g hg).pull f hf = L.pull (f ≫ g) hfg := by
  unfold Cocycle.pull
  congr 1
  funext i j
  apply pullUnit_comp

private theorem Cocycle.pull_congr (L : Cocycle U) {f g : X ⟶ X} (e : f = g)
    {W : I → X.Opens} (hf : ∀ i, W i ≤ f ⁻¹ᵁ U i) (hg : ∀ i, W i ≤ g ⁻¹ᵁ U i) :
    L.pull f hf = L.pull g hg := by subst g; rfl

variable {A}
variable {V : I → (baseExt A).Opens} {K : AddSubgroup (Points A)}

/-- A lift in frames of a translation preserving the opens of the chosen cover. -/
abbrev TranslationLift (L : Cocycle V) (x : K)
    (stable : ∀ (t : K) i, V i ≤ (translateG A t) ⁻¹ᵁ V i) :=
  FrameIso L (L.pull (translateG A x) (stable x))

/-- Composition multiplies the first lift by the translated second lift. -/
def TranslationLift.comp {L : Cocycle V}
    {stable : ∀ (t : K) i, V i ≤ (translateG A t) ⁻¹ᵁ V i}
    {x y : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable) :
    TranslationLift L (x + y) stable where
  unit i := pullUnit (translateG A x) (stable x i) (g.unit i) * f.unit i
  overlap i j := by
    let xy := FrameIso.comp f (FrameIso.pull g (translateG A x) (stable x))
    let e : translateG A x ≫ translateG A y = translateG A (x + y : K) :=
      translate_add A x y
    have h := (L.pull_comp _ _ (stable x) (stable y) (e.symm ▸ stable (x + y))).trans
      (L.pull_congr e _ (stable (x + y)))
    exact (xy.overlap i j).trans (congrArg (fun C =>
      restrict inf_le_right (xy.unit j) * C.transition i j) h)

private def FrameIso.retarget {target' : Cocycle U} (f : FrameIso source target)
    (e : target = target') : FrameIso source target' where
  unit := f.unit
  overlap i j := by rw [← e]; exact f.overlap i j

/-- A scalar unit read in the ring of sections on a chart. -/
def scalarRestriction {W : (baseExt A).Opens} :
    Γ(Spec (.of Closure), ⊤)ˣ →* Γ(baseExt A, W)ˣ :=
  (restrict le_top).comp (Units.map (projection A).appTop.hom.toMonoidHom)

/-- Compare the two actual translated products in frames and read their scalar
at the origin. The cocycle is allowed to be the tensor power of a nontrivial bundle. -/
theorem translation_commutator_scalar {L : Cocycle V}
    (cover : ⊤ ≤ iSup V)
    {stable : ∀ (t : K) i, V i ≤ (translateG A t) ⁻¹ᵁ V i}
    {x y : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable) :
    ∃! c : Γ(Spec (.of Closure), ⊤)ˣ, ∀ i,
      scalarRestriction (W := V i) c =
        (TranslationLift.comp f g).unit i / (TranslationLift.comp g f).unit i := by
  have e : (translateG A (y + x : K)) = translateG A (x + y : K) :=
    congrArg (fun t : K => translateG A t) (add_comm y x)
  obtain ⟨u, hu, uniq⟩ := existsUnique_frameRatio cover (TranslationLift.comp f g)
    ((TranslationLift.comp g f).retarget (L.pull_congr e _ _))
  let pull := Units.map (projection A).appTop.hom.toMonoidHom
  let eval := Units.map (liftPoint A 0).appTop.hom.toMonoidHom
  refine ⟨eval u, ?_, ?_⟩
  · intro i
    change restrict le_top (pull (eval u)) = _
    exact (congrArg (restrict le_top) (globalUnit_eq_pullback_origin A u)).trans (hu i)
  · intro c hc
    have he : pull c = u := uniq _ hc
    have sectionIdentity (z : Γ(Spec (.of Closure), ⊤)ˣ) : eval (pull z) = z := by
      apply Units.ext
      exact (projectionAppTopEquiv A).symm_apply_apply z.val
    exact (sectionIdentity c).symm.trans (congrArg eval he)

variable {L : Cocycle V} (cover : ⊤ ≤ iSup V)
variable {stable : ∀ (t : K) i, V i ≤ (translateG A t) ⁻¹ᵁ V i}

/-- Scalar of the finite translation commutator in local frames. -/
def commutatorScalar {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) : Γ(Spec (.of Closure), ⊤)ˣ :=
  (translation_commutator_scalar cover f g).exists.choose

theorem commutatorScalar_spec {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (i : I) :
    scalarRestriction (W := V i) (commutatorScalar cover f g) =
      (TranslationLift.comp f g).unit i / (TranslationLift.comp g f).unit i :=
  (translation_commutator_scalar cover f g).exists.choose_spec i

private theorem commutatorScalar_eq {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (c : Γ(Spec (.of Closure), ⊤)ˣ)
    (h : ∀ i, scalarRestriction (W := V i) c =
        (TranslationLift.comp f g).unit i / (TranslationLift.comp g f).unit i) :
    commutatorScalar cover f g = c :=
  (translation_commutator_scalar cover f g).unique
    (commutatorScalar_spec cover f g) h

theorem commutatorScalar_self {x : K} (f : TranslationLift L x stable) :
    commutatorScalar cover f f = 1 := by
  apply commutatorScalar_eq
  intro i
  rw [map_one, div_self']

theorem commutatorScalar_swap {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) :
    commutatorScalar cover g f = (commutatorScalar cover f g)⁻¹ := by
  apply commutatorScalar_eq
  intro i
  rw [map_inv, commutatorScalar_spec cover f g, inv_div]

private theorem translate_restrict_global (x : Points A) {W : (baseExt A).Opens}
    (hs : W ≤ (translateG A x) ⁻¹ᵁ W) (u : Γ(baseExt A, ⊤)ˣ) :
    pullUnit (translateG A x) hs (restrict le_top u) = restrict le_top u := by
  have htop : (⊤ : (baseExt A).Opens) ≤ (translateG A x) ⁻¹ᵁ ⊤ := le_rfl
  have h : pullUnit (translateG A x) htop u = u := by
    have eq : (translateG A x).appLE ⊤ ⊤ htop = (translateG A x).appTop :=
      (Scheme.Hom.app_eq_appLE _).symm
    exact (congrArg (fun r => Units.map r.hom.toMonoidHom u) eq).trans
      (translate_globalUnit A x u)
  rw [pullUnit_restrict _ le_top le_top htop hs, h]

private theorem translate_restrict_scalar (x : Points A) {W : (baseExt A).Opens}
    (hs : W ≤ (translateG A x) ⁻¹ᵁ W) (c : Γ(Spec (.of Closure), ⊤)ˣ) :
    pullUnit (translateG A x) hs (scalarRestriction c) = scalarRestriction c :=
  translate_restrict_global x hs _

private theorem pullUnit_congr {f g : X ⟶ X} (e : f = g) {V W : X.Opens}
    (hf : W ≤ f ⁻¹ᵁ V) (hg : W ≤ g ⁻¹ᵁ V) (u : Γ(X, V)ˣ) :
    pullUnit f hf u = pullUnit g hg u := by subst g; rfl

private theorem translate_unit_add (x y : K) (i : I) (u : Γ(baseExt A, V i)ˣ) :
    pullUnit (translateG A x) (stable x i) (pullUnit (translateG A y) (stable y i) u) =
      pullUnit (translateG A (x + y : K)) (stable (x + y) i) u := by
  let e : translateG A x ≫ translateG A y = translateG A (x + y : K) :=
    translate_add A x y
  exact (pullUnit_comp _ _ _ _ (e.symm ▸ stable (x + y) i) u).trans
    (pullUnit_congr e _ _ u)

private theorem commutatorScalar_product {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (i : I) :
    pullUnit (translateG A x) (stable x i) (g.unit i) * f.unit i =
      scalarRestriction (commutatorScalar cover f g) *
        (pullUnit (translateG A y) (stable y i) (f.unit i) * g.unit i) :=
  div_eq_iff_eq_mul.mp (commutatorScalar_spec cover f g i).symm

theorem commutatorScalar_add_left {x y z : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (h : TranslationLift L z stable) :
    commutatorScalar cover (TranslationLift.comp f g) h =
      commutatorScalar cover f h * commutatorScalar cover g h := by
  apply commutatorScalar_eq
  intro i
  let tx := pullUnit (translateG A x) (stable x i)
  let ty := pullUnit (translateG A y) (stable y i)
  let tz := pullUnit (translateG A z) (stable z i)
  let c := scalarRestriction (W := V i) (commutatorScalar cover f h)
  let d := scalarRestriction (W := V i) (commutatorScalar cover g h)
  have commuteXY : tx (ty (h.unit i)) =
      pullUnit (translateG A (x + y : K)) (stable (x + y) i) (h.unit i) :=
    translate_unit_add x y i _
  have commuteXZ : tx (tz (g.unit i)) = tz (tx (g.unit i)) := by
    dsimp [tx, tz]
    rw [translate_unit_add x z i, translate_unit_add z x i]
    exact pullUnit_congr (congrArg (fun t : K => translateG A t) (add_comm x z)) _ _ _
  have swapGH : tx (ty (h.unit i)) * tx (g.unit i) =
      d * (tx (tz (g.unit i)) * tx (h.unit i)) := by
    have e := congrArg tx (commutatorScalar_product cover g h i)
    change tx (ty (h.unit i) * g.unit i) = tx (d * (tz (g.unit i) * h.unit i)) at e
    simpa only [map_mul, show tx d = d from translate_restrict_scalar _ _ _] using e
  have swapFH : tx (h.unit i) * f.unit i = c * (tz (f.unit i) * h.unit i) :=
    commutatorScalar_product cover f h i
  rw [map_mul]
  apply eq_div_iff_mul_eq'.mpr
  change (c * d) * (tz (tx (g.unit i) * f.unit i) * h.unit i) =
    pullUnit (translateG A (x + y : K)) (stable (x + y) i) (h.unit i) *
      (tx (g.unit i) * f.unit i)
  rw [← commuteXY, map_mul]
  calc
    _ = d * (tz (tx (g.unit i)) * (c * (tz (f.unit i) * h.unit i))) := by ac_rfl
    _ = d * (tx (tz (g.unit i)) * (tx (h.unit i) * f.unit i)) := by
      rw [← swapFH, commuteXZ]
    _ = (d * (tx (tz (g.unit i)) * tx (h.unit i))) * f.unit i := by ac_rfl
    _ = _ := by rw [← swapGH, mul_assoc]

theorem commutatorScalar_add_right {x y z : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (h : TranslationLift L z stable) :
    commutatorScalar cover f (TranslationLift.comp g h) =
      commutatorScalar cover f g * commutatorScalar cover f h := by
  rw [commutatorScalar_swap cover (TranslationLift.comp g h), commutatorScalar_add_left,
    commutatorScalar_swap cover f g, commutatorScalar_swap cover f h, mul_inv, inv_inv, inv_inv]

theorem commutatorScalar_lift_independent_left {x y : K}
    (f f' : TranslationLift L x stable) (g : TranslationLift L y stable) :
    commutatorScalar cover f g = commutatorScalar cover f' g := by
  obtain ⟨u, hu, _⟩ := existsUnique_frameRatio cover f f'
  apply commutatorScalar_eq
  intro i
  rw [commutatorScalar_spec cover f' g]
  have hij : f.unit i = restrict le_top u * f'.unit i := div_eq_iff_eq_mul.mp (hu i).symm
  change (pullUnit _ _ (g.unit i) * f'.unit i) /
    (pullUnit _ _ (f'.unit i) * g.unit i) =
    (pullUnit _ _ (g.unit i) * f.unit i) / (pullUnit _ _ (f.unit i) * g.unit i)
  rw [hij, map_mul, translate_restrict_global]
  let a := pullUnit (translateG A x) (stable x i) (g.unit i) * f'.unit i
  let b := pullUnit (translateG A y) (stable y i) (f'.unit i) * g.unit i
  let c := restrict (le_top : V i ≤ ⊤) u
  calc
    a / b = (c * a) / (c * b) := (mul_div_mul_left_eq_div a b c).symm
    _ = _ := by dsimp only [a, b, c]; congr 1 <;> ac_rfl

theorem commutatorScalar_lift_independent {x y : K}
    (f f' : TranslationLift L x stable) (g g' : TranslationLift L y stable) :
    commutatorScalar cover f g = commutatorScalar cover f' g' := by
  calc
    _ = commutatorScalar cover f' g := commutatorScalar_lift_independent_left cover f f' g
    _ = (commutatorScalar cover g f')⁻¹ := commutatorScalar_swap cover g f'
    _ = (commutatorScalar cover g' f')⁻¹ :=
      congrArg Inv.inv (commutatorScalar_lift_independent_left cover g g' f')
    _ = _ := (commutatorScalar_swap cover g' f').symm

private theorem pullUnit_id {W : X.Opens} (f : X ⟶ X)
    (e : f = 𝟙 _) (h : W ≤ f ⁻¹ᵁ W) (u : Γ(X, W)ˣ) :
    pullUnit f h u = u := by
  subst f
  apply Units.ext
  change ((𝟙 X : X ⟶ X).appLE W W h) u.val = u.val
  have eq : (𝟙 X : X ⟶ X).app W = (𝟙 Γ(X, W)) := Scheme.Hom.id_app W
  have res : X.presheaf.map (homOfLE h).op = 𝟙 Γ(X, W) := X.presheaf.map_id (op W)
  have hmap : (𝟙 X : X ⟶ X).appLE W W h = 𝟙 Γ(X, W) :=
    (congrArg₂ (· ≫ ·) eq res).trans (Category.id_comp _)
  rw [hmap]
  rfl

/-- Identity on the line bundle is a lift of the zero translation. -/
def TranslationLift.zero : TranslationLift L (0 : K) stable where
  unit _ := 1
  overlap i j := by
    simp only [map_one, one_mul, Cocycle.pull]
    exact (pullUnit_id _ (translate_zero A) _ _).symm

private theorem Cocycle.pull_id (C : Cocycle U) (f : X ⟶ X) (e : f = 𝟙 _)
    (h : ∀ i, U i ≤ f ⁻¹ᵁ U i) : C.pull f h = C := by
  cases C
  unfold Cocycle.pull
  congr 1
  funext i j
  exact pullUnit_id f e _ _

/-- Invert a lift by pulling its inverse back along the opposite translation. -/
def TranslationLift.inv {x : K} (f : TranslationLift L x stable) :
    TranslationLift L (-x) stable := by
  let e : translateG A (-x : K) ≫ translateG A x = 𝟙 _ :=
    (translate_add A (-x : K) x).trans (by
      have e₀ : -x + x = (0 : K) := neg_add_cancel x
      exact (congrArg (fun t : K => translateG A t) e₀).trans (translate_zero A))
  let h : ∀ i, V i ≤ (translateG A (-x : K) ≫ translateG A x) ⁻¹ᵁ V i :=
    fun i _ hz => stable x i (stable (-x) i hz)
  have eq : (L.pull (translateG A x) (stable x)).pull (translateG A (-x : K)) (stable (-x)) = L :=
    (L.pull_comp _ _ _ _ h).trans (L.pull_id _ e h)
  let transported := FrameIso.pull f.symm (translateG A (-x : K)) (stable (-x))
  exact Eq.mp (congrArg (fun C => FrameIso C (L.pull (translateG A (-x : K)) (stable (-x)))) eq)
    transported

/-- The subgroup of translations preserving the isomorphism class of the
framed line bundle. Its closure operations construct the corresponding lifts. -/
def liftableTranslations : AddSubgroup K where
  carrier := {x | Nonempty (TranslationLift L x stable)}
  zero_mem' := ⟨TranslationLift.zero⟩
  add_mem' := fun ⟨f⟩ ⟨g⟩ => ⟨TranslationLift.comp f g⟩
  neg_mem' := fun ⟨f⟩ => ⟨f.inv⟩

theorem commutatorScalar_zero_left {y : K} (g : TranslationLift L y stable) :
    commutatorScalar cover (TranslationLift.zero (L := L)) g = 1 := by
  apply commutatorScalar_eq
  intro i
  change scalarRestriction (W := V i) 1 =
    (pullUnit (translateG A (0 : K)) (stable 0 i) (g.unit i) * 1) /
      (pullUnit (translateG A y) (stable y i) 1 * g.unit i)
  have e : translateG A (↑(0 : K) : Points A) = 𝟙 _ := translate_zero A
  rw [pullUnit_id _ e, map_one, map_one, mul_one, one_mul, div_self']

private def chosenLift (x : liftableTranslations (L := L) (stable := stable)) :
    TranslationLift L x.val stable :=
  x.property.some

/-- The actual commutators give a bilinear pairing on the subgroup for which
the bundle admits translation lifts. -/
def liftablePairing :
    liftableTranslations (L := L) (stable := stable) →+
      liftableTranslations (L := L) (stable := stable) →+
        Additive (Γ(Spec (.of Closure), ⊤)ˣ) where
  toFun x :=
    { toFun := fun y => Additive.ofMul (commutatorScalar cover (chosenLift x) (chosenLift y))
      map_zero' := by
        change commutatorScalar cover (chosenLift x) (chosenLift 0) = 1
        rw [commutatorScalar_swap cover (chosenLift 0),
          commutatorScalar_lift_independent_left cover (chosenLift 0) TranslationLift.zero,
          commutatorScalar_zero_left, inv_one]
      map_add' y z := by
        change commutatorScalar cover (chosenLift x) (chosenLift (y + z)) =
          commutatorScalar cover (chosenLift x) (chosenLift y) *
            commutatorScalar cover (chosenLift x) (chosenLift z)
        exact (commutatorScalar_lift_independent cover (chosenLift x) (chosenLift x)
          (chosenLift (y + z)) (TranslationLift.comp (chosenLift y) (chosenLift z))).trans
          (commutatorScalar_add_right cover (chosenLift x) (chosenLift y) (chosenLift z)) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change commutatorScalar cover (chosenLift 0) (chosenLift y) = 1
    rw [commutatorScalar_lift_independent_left cover (chosenLift 0) TranslationLift.zero,
      commutatorScalar_zero_left]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    change commutatorScalar cover (chosenLift (x + y)) (chosenLift z) =
      commutatorScalar cover (chosenLift x) (chosenLift z) *
        commutatorScalar cover (chosenLift y) (chosenLift z)
    exact (commutatorScalar_lift_independent_left cover (chosenLift (x + y))
      (TranslationLift.comp (chosenLift x) (chosenLift y)) (chosenLift z)).trans
      (commutatorScalar_add_left cover (chosenLift x) (chosenLift y) (chosenLift z))

theorem liftablePairing_self (x : liftableTranslations (L := L) (stable := stable)) :
    liftablePairing cover x x = 0 :=
  commutatorScalar_self cover (chosenLift x)

private theorem commutatorScalar_transport {x x' y : K} (e : x = x')
    (f : TranslationLift L x stable) (g : TranslationLift L y stable) :
    commutatorScalar cover (e ▸ f) g = commutatorScalar cover f g := by
  subst x'
  rfl

private theorem exists_powerLift {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (n : ℕ) :
    ∃ fn : TranslationLift L (n • x) stable,
      commutatorScalar cover fn g = commutatorScalar cover f g ^ n := by
  induction n with
  | zero =>
    let f0 : TranslationLift L (0 : K) stable := TranslationLift.zero
    let e : (0 : K) = (0 : ℕ) • x := (zero_nsmul x).symm
    refine ⟨(e ▸ f0 : TranslationLift L ((0 : ℕ) • x) stable), ?_⟩
    exact (commutatorScalar_transport cover e f0 g).trans
      ((commutatorScalar_zero_left cover g).trans (pow_zero _).symm)
  | succ n ih =>
    obtain ⟨fn, hn⟩ := ih
    let fn' : TranslationLift L (n • x + x) stable := TranslationLift.comp fn f
    let e : n • x + x = (n + 1) • x := (succ_nsmul x n).symm
    refine ⟨(e ▸ fn' : TranslationLift L ((n + 1) • x) stable), ?_⟩
    calc
      _ = commutatorScalar cover fn' g := commutatorScalar_transport cover e fn' g
      _ = commutatorScalar cover fn g * commutatorScalar cover f g :=
        commutatorScalar_add_left cover fn f g
      _ = commutatorScalar cover f g ^ n * commutatorScalar cover f g :=
        congrArg (· * commutatorScalar cover f g) hn
      _ = _ := (pow_succ _ n).symm

theorem commutatorScalar_pow_eq_one {m : ℕ} {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (killed : m • x = 0) :
    commutatorScalar cover f g ^ m = 1 := by
  obtain ⟨fm, hm⟩ := exists_powerLift cover f g m
  let f0 : TranslationLift L (0 : K) stable := killed ▸ fm
  let idLift : TranslationLift L (0 : K) stable := TranslationLift.zero
  calc
    _ = commutatorScalar cover fm g := hm.symm
    _ = commutatorScalar cover f0 g :=
      (commutatorScalar_transport cover killed fm g).symm
    _ = commutatorScalar cover idLift g :=
      commutatorScalar_lift_independent_left cover f0 idLift g
    _ = 1 := commutatorScalar_zero_left cover g

/-- Read the scalar as a root of unity in the field of definition of geometric points. -/
def commutatorRoot {m : ℕ} {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (killed : m • x = 0) : rootsOfUnity m Closure := by
  let read := Units.map (Scheme.ΓSpecIso (.of Closure)).hom.hom.toMonoidHom
  refine ⟨read (commutatorScalar cover f g), ?_⟩
  change read (commutatorScalar cover f g) ^ m = 1
  rw [← map_pow, commutatorScalar_pow_eq_one cover f g killed, map_one]

/-- A lift on a line bundle induces a lift on every tensor power. -/
def TranslationLift.tensorPower {x : K} (f : TranslationLift L x stable) (m : ℕ) :
    TranslationLift (L.pow m) x stable where
  unit i := f.unit i ^ m
  overlap i j := by
    simpa only [Cocycle.pow, Cocycle.pull, map_pow, ← mul_pow] using
      congrArg (fun u : Γ(baseExt A, V i ⊓ V j)ˣ => u ^ m) (f.overlap i j)

/-- Taking a tensor power raises the commutator scalar to the same power. -/
theorem commutatorScalar_tensorPower {x y : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable) (m : ℕ) :
    commutatorScalar cover (f.tensorPower m) (g.tensorPower m) =
      commutatorScalar cover f g ^ m := by
  apply commutatorScalar_eq
  intro i
  have h := congrArg (fun u : Γ(baseExt A, V i)ˣ => u ^ m)
    (commutatorScalar_spec cover f g i)
  simpa only [TranslationLift.comp, TranslationLift.tensorPower, map_pow, mul_pow, div_pow] using h

section Pullback

variable {F : baseExt A ⟶ baseExt A} {W : I → (baseExt A).Opens}
variable (cover' : ⊤ ≤ iSup W) (Fstable : ∀ i, W i ≤ F ⁻¹ᵁ V i)
variable {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}

/-- Pull a framed lift back along a map intertwining its two translations. -/
def TranslationLift.pullback {x x' : K} (f : TranslationLift L x stable)
    (e : F ≫ translateG A x = translateG A x' ≫ F) :
    TranslationLift (L.pull F Fstable) x' stable' := by
  let h₁ : ∀ i, W i ≤ (F ≫ translateG A x) ⁻¹ᵁ V i :=
    fun i _ h => stable x i (Fstable i h)
  let h₂ : ∀ i, W i ≤ (translateG A x' ≫ F) ⁻¹ᵁ V i :=
    fun i _ h => Fstable i (stable' x' i h)
  let lifted := FrameIso.pull f F Fstable
  exact lifted.retarget ((L.pull_comp _ _ _ _ h₁).trans
    ((L.pull_congr e h₁ h₂).trans (L.pull_comp _ _ _ _ h₂).symm))

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem intertwine_pullUnit {x x' : K}
    (e : F ≫ translateG A x = translateG A x' ≫ F) (i : I) (u : Γ(baseExt A, V i)ˣ) :
    pullUnit F (Fstable i) (pullUnit (translateG A x) (stable x i) u) =
      pullUnit (translateG A x') (stable' x' i) (pullUnit F (Fstable i) u) := by
  let h₁ : W i ≤ (F ≫ translateG A x) ⁻¹ᵁ V i :=
    fun _ h => stable x i (Fstable i h)
  let h₂ : W i ≤ (translateG A x' ≫ F) ⁻¹ᵁ V i :=
    fun _ h => Fstable i (stable' x' i h)
  exact (pullUnit_comp _ _ _ _ h₁ _).trans
    ((pullUnit_congr e h₁ h₂ _).trans (pullUnit_comp _ _ _ _ h₂ _).symm)

variable {f₀ : Spec (.of Closure) ⟶ Spec (.of Closure)}
variable (overBase : F ≫ projection A = projection A ≫ f₀)
include overBase

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem pullUnit_scalarRestriction (i : I) (c : Γ(Spec (.of Closure), ⊤)ˣ) :
    pullUnit F (Fstable i) (scalarRestriction c) =
      scalarRestriction (W := W i) (Units.map f₀.appTop.hom.toMonoidHom c) := by
  let u := Units.map (projection A).appTop.hom.toMonoidHom c
  have htop : (⊤ : (baseExt A).Opens) ≤ F ⁻¹ᵁ ⊤ := le_rfl
  change pullUnit F (Fstable i) (restrict le_top u) = _
  rw [pullUnit_restrict _ le_top le_top htop]
  apply congrArg (restrict le_top)
  have e : F.appLE ⊤ ⊤ htop = F.appTop := (Scheme.Hom.app_eq_appLE _).symm
  have square : (projection A).appTop ≫ F.appTop = f₀.appTop ≫ (projection A).appTop := by
    rw [← Scheme.Hom.comp_appTop, overBase, Scheme.Hom.comp_appTop]
  calc
    _ = Units.map ((projection A).appTop ≫ F.appTop).hom.toMonoidHom c :=
      congrArg (fun r => Units.map r.hom.toMonoidHom u) e
    _ = _ := congrArg (fun r => Units.map r.hom.toMonoidHom c) square

/-- Pulling back the two lifts also pulls back their scalar commutator. -/
theorem commutatorScalar_pullback {x x' y y' : K} (f : TranslationLift L x stable)
    (g : TranslationLift L y stable)
    (ex : F ≫ translateG A x = translateG A x' ≫ F)
    (ey : F ≫ translateG A y = translateG A y' ≫ F) :
    commutatorScalar cover' (f.pullback (stable' := stable') Fstable ex)
      (g.pullback (stable' := stable') Fstable ey) =
      Units.map f₀.appTop.hom.toMonoidHom (commutatorScalar cover f g) := by
  apply commutatorScalar_eq
  intro i
  let pull := pullUnit F (Fstable i)
  have h := congrArg pull (commutatorScalar_spec cover f g i)
  change pull (scalarRestriction (commutatorScalar cover f g)) =
    pull ((pullUnit (translateG A x) (stable x i) (g.unit i) * f.unit i) /
      (pullUnit (translateG A y) (stable y i) (f.unit i) * g.unit i)) at h
  dsimp only [pull] at h
  rw [pullUnit_scalarRestriction Fstable overBase, map_div, map_mul, map_mul,
    intertwine_pullUnit (stable' := stable') Fstable ex,
    intertwine_pullUnit (stable' := stable') Fstable ey] at h
  exact h

end Pullback

/-- Galois equivariance for the pullback bundle, with lifts transported by
conjugation of the translations. -/
theorem commutatorScalar_galois (σ : Galois)
    {W : I → (baseExt A).Opens} (cover' : ⊤ ≤ iSup W)
    {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}
    (hσ : ∀ i, W i ≤ (baseExtOnSpec A σ) ⁻¹ᵁ V i)
    (closed : ∀ t : K, action A σ (t : Points A) ∈ K)
    {x y : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable) :
    commutatorScalar cover'
      (f.pullback (stable' := stable') hσ (x' := ⟨action A σ x, closed x⟩)
        (translate_baseExtOnSpec A σ x))
      (g.pullback (stable' := stable') hσ (x' := ⟨action A σ y, closed y⟩)
        (translate_baseExtOnSpec A σ y)) =
      Units.map (closureOnSpec σ).appTop.hom.toMonoidHom (commutatorScalar cover f g) :=
  commutatorScalar_pullback cover cover' hσ (baseExtOnSpec_projection A σ) f g _ _

/-- Pullback along multiplication reads the same scalar on lifts of the divided
points. This compares the pairing for the base bundle with its multiplication pullback. -/
theorem commutatorScalar_multiplication (m : ℕ)
    {W : I → (baseExt A).Opens} (cover' : ⊤ ≤ iSup W)
    {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}
    (hm : ∀ i, W i ≤ (affineMap A m 0) ⁻¹ᵁ V i)
    {x y : K} (f : TranslationLift L (m • x) stable) (g : TranslationLift L (m • y) stable) :
    commutatorScalar cover'
      (f.pullback (stable' := stable') hm (x' := x) (translate_multiplication A m x))
      (g.pullback (stable' := stable') hm (x' := y) (translate_multiplication A m y)) =
      commutatorScalar cover f g := by
  have overBase : affineMap A m 0 ≫ projection A =
      projection A ≫ (𝟙 (Spec (.of Closure))) :=
    (affine_over A m 0).trans (Category.comp_id _).symm
  rw [commutatorScalar_pullback cover cover' hm overBase, Scheme.Hom.id_appTop]
  rfl

/-- Transport a translation lift through an isomorphism of framed line bundles. -/
def TranslationLift.changeFrames {L' : Cocycle V} (a : FrameIso L L')
    {x : K} (f : TranslationLift L x stable) : TranslationLift L' x stable :=
  FrameIso.comp (FrameIso.comp a.symm f) (FrameIso.pull a (translateG A x) (stable x))

private theorem changeFrames_product {L' : Cocycle V} (a : FrameIso L L')
    {x y : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable) (i : I) :
    (TranslationLift.comp (f.changeFrames a) (g.changeFrames a)).unit i =
      (pullUnit (translateG A (x + y : K)) (stable (x + y) i) (a.unit i) *
        (a.unit i)⁻¹) * (TranslationLift.comp f g).unit i := by
  simp only [TranslationLift.comp, TranslationLift.changeFrames, FrameIso.pull, FrameIso.symm,
    FrameIso.comp, map_mul, map_inv, translate_unit_add x y i]
  let s := pullUnit (translateG A x) (stable x i) (a.unit i)
  let t := pullUnit (translateG A (x + y : K)) (stable (x + y) i) (a.unit i) *
    (a.unit i)⁻¹ * (pullUnit (translateG A x) (stable x i) (g.unit i) * f.unit i)
  calc
    _ = (s * s⁻¹) * t := by dsimp only [s, t]; ac_rfl
    _ = _ := by rw [mul_inv_cancel, one_mul]

/-- The scalar is invariant under a change of framed bundle. -/
theorem commutatorScalar_changeFrames {L' : Cocycle V} (a : FrameIso L L')
    {x y : K} (f : TranslationLift L x stable) (g : TranslationLift L y stable) :
    commutatorScalar cover (f.changeFrames a) (g.changeFrames a) =
      commutatorScalar cover f g := by
  apply commutatorScalar_eq
  intro i
  rw [commutatorScalar_spec cover f g i, changeFrames_product a f g,
    changeFrames_product a g f]
  have eq : pullUnit (translateG A (y + x : K)) (stable (y + x) i) (a.unit i) =
      pullUnit (translateG A (x + y : K)) (stable (x + y) i) (a.unit i) :=
    pullUnit_congr (congrArg (fun t : K => translateG A t) (add_comm y x)) _ _ _
  rw [eq, mul_div_mul_left_eq_div]

/-- The division law follows on a common cover when the actual multiplication
pullback of the lower bundle is identified with the tensor power of the upper bundle. -/
theorem commutatorScalar_division_of_bundleIso {W : I → (baseExt A).Opens}
    {upper : Cocycle W} (m : ℕ) (cover' : ⊤ ≤ iSup W)
    {stable' : ∀ (t : K) i, W i ≤ (translateG A t) ⁻¹ᵁ W i}
    (hm : ∀ i, W i ≤ (affineMap A m 0) ⁻¹ᵁ V i)
    (iso : FrameIso (L.pull (affineMap A m 0) hm) (upper.pow m))
    {x y : K} (lowerX : TranslationLift L (m • x) stable)
    (lowerY : TranslationLift L (m • y) stable)
    (upperX : TranslationLift upper x stable') (upperY : TranslationLift upper y stable') :
    commutatorScalar cover' upperX upperY ^ m = commutatorScalar cover lowerX lowerY := by
  let fx := lowerX.pullback (stable' := stable') hm (x' := x) (translate_multiplication A m x)
  let fy := lowerY.pullback (stable' := stable') hm (x' := y) (translate_multiplication A m y)
  calc
    _ = commutatorScalar cover' (upperX.tensorPower m) (upperY.tensorPower m) :=
      (commutatorScalar_tensorPower cover' upperX upperY m).symm
    _ = commutatorScalar cover' (fx.changeFrames iso) (fy.changeFrames iso) :=
      commutatorScalar_lift_independent cover' _ _ _ _
    _ = commutatorScalar cover' fx fy := commutatorScalar_changeFrames cover' iso fx fy
    _ = _ := commutatorScalar_multiplication cover m cover' hm lowerX lowerY

end LineBundleFrames
end

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
