/- Ravel Project, various models
The canonical cotangent bridge. The trace-differential of canonical germs vanishing at `0 ∈ D_n`
gives `I_n / I_n^{(2)} →+ Ω_n`, compatible with `stepIsogeny^*`, hence a map from the step-cotangent
module to `Ω_n ⧸ Ω_{n+1}` (order `p^{canStepExp n}`). Evaluation at the origin of the chart is
`stalkEval` at `0`, and `kerEval` at `1` is that evaluation. This joins
`augIdeal M k / (augIdeal M k)²` and `Ω_{M+k+1} ⧸ Ω_{M+k+2}` through the zigzag
`kernelCotangent M k → kerCot (M+k) ← repCot (M+k) → Ω_{M+k+1} ⧸ Ω_{M+k+2}`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalHeightBalance
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section StalkAdditive
variable (L : IntermediateField ℚ Closure)

theorem stalkDeriv_add_right {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    (v : Additive (tangent (closedPoint L) G)) (a b : identityStalk L G) :
    stalkDeriv L G v (a + b) = stalkDeriv L G v a + stalkDeriv L G v b := by
  change (stalkRingHom L v.toMul (a + b)).snd =
    (stalkRingHom L v.toMul a).snd + (stalkRingHom L v.toMul b).snd
  rw [RingHom.map_add (stalkRingHom L v.toMul) a b, TrivSqZeroExt.snd_add]

theorem stalkDeriv_zero_right {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    (v : Additive (tangent (closedPoint L) G)) : stalkDeriv L G v 0 = 0 := by
  change (stalkRingHom L v.toMul 0).snd = 0
  rw [RingHom.map_zero (stalkRingHom L v.toMul)]; rfl

end StalkAdditive

section CotangentBridge
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule

/-- `T_0(D_0)` as a `ℚ`-vector space (restriction of scalars along `ℚ → L`). -/
@[instance_reducible] def tangentQ :
    Module ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
  Module.compHom (Additive (tangent (closedPoint L) (arithObject A d L 0))) (algebraMap ℚ L)

attribute [local instance] tangentQ

instance tangentQ_tower : IsScalarTower ℚ L (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The canonical cotangent lattice `Ω_n = (L_n)^∨`. -/
abbrev canOmega (n : ℕ) :
    AddSubgroup (Module.Dual ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0)))) :=
  zDualLattice (canTowerLattice A d L eq n)

/-- The trace-differential of a germ at `0 ∈ D_n`, a `ℚ`-linear form on `T_0(D_0)`:
`x ↦ Tr_{L/ℚ}(∂_{d(canMap n) x} s)`. -/
def traceDiffFun (n : ℕ) (s : identityStalk L (arithObject A d L n)) :
    Module.Dual ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) :=
  (Algebra.trace ℚ L).comp
    (((LinearMap.proj s).comp ((stalkDeriv L (arithObject A d L n)).comp
      (tangentLinearMap L (canMap A d L eq n)))).restrictScalars ℚ)

omit [NumberField L] in
theorem traceDiffFun_apply (n : ℕ) (s : identityStalk L (arithObject A d L n))
    (x : Additive (tangent (closedPoint L) (arithObject A d L 0))) :
    traceDiffFun A d L eq n s x =
      Algebra.trace ℚ L (stalkDeriv L (arithObject A d L n)
        (tangentLinearMap L (canMap A d L eq n) x) s) := rfl

/-- **The trace-differential map** `𝒪_{D_n,0} →+ Hom_ℚ(T_0(D_0), ℚ)`. -/
def traceDiff (n : ℕ) :
    identityStalk L (arithObject A d L n) →+
      Module.Dual ℚ (Additive (tangent (closedPoint L) (arithObject A d L 0))) where
  toFun := traceDiffFun A d L eq n
  map_zero' := by
    ext x; rw [traceDiffFun_apply, stalkDeriv_zero_right, map_zero]; rfl
  map_add' a b := by
    ext x
    rw [LinearMap.add_apply, traceDiffFun_apply, traceDiffFun_apply, traceDiffFun_apply,
      stalkDeriv_add_right, map_add]

/-- Canonical germs have trace-differential in `Ω_n`. -/
theorem traceDiff_mem (n : ℕ) {s : identityStalk L (arithObject A d L n)}
    (hs : s ∈ canSet A d L eq n) : traceDiff A d L eq n s ∈ canOmega A d L eq n :=
  canGerms_traceDeriv_mem A d L eq n s hs

omit [NumberField L] in
/-- Products of germs vanishing at `0` have zero trace-differential. -/
theorem traceDiff_mul_vanish (n : ℕ) {a b : identityStalk L (arithObject A d L n)}
    (ha : stalkEval L _ a = 0) (hb : stalkEval L _ b = 0) : traceDiff A d L eq n (a * b) = 0 := by
  ext x
  change traceDiffFun A d L eq n (a * b) x = 0
  rw [traceDiffFun_apply, stalkDeriv_mul_vanishing L _ a b ha hb, map_zero]

omit [NumberField L] in
theorem tangent_canMap_step (n : ℕ) (x : Additive (tangent (closedPoint L) (arithObject A d L 0))) :
    tangentLinearMap L (stepIsogeny A d L n) (tangentLinearMap L (canMap A d L eq n) x) =
      tangentLinearMap L (canMap A d L eq (n + 1)) x := by
  apply Additive.toMul.injective
  change ((tangentMap (closedPoint L) (stepIsogeny A d L n)).comp
      (tangentMap (closedPoint L) (canMap A d L eq n))) x.toMul =
    tangentMap (closedPoint L) (canMap A d L eq (n + 1)) x.toMul
  rw [← tangent_comp, tangentMap_congr L (canMap_step A d L eq n)]

omit [NumberField L] in
/-- **The trace-differential is compatible with `stepIsogeny^*`.** -/
theorem traceDiff_step (n : ℕ) (s : identityStalk L (arithObject A d L (n + 1))) :
    traceDiff A d L eq n ((identityStalkMap L (stepIsogeny A d L n)).hom s) =
      traceDiff A d L eq (n + 1) s := by
  ext x
  change traceDiffFun A d L eq n _ x = traceDiffFun A d L eq (n + 1) s x
  rw [traceDiffFun_apply, traceDiffFun_apply, stalkDeriv_map, tangent_canMap_step]

/-- **The canonical vanishing germs at `0 ∈ D_n`.** -/
def canVanish (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {s | s ∈ canSet A d L eq n ∧ stalkEval L _ s = 0}

/-- Products of two canonical vanishing germs. -/
def canVanishProd (n : ℕ) : Set (identityStalk L (arithObject A d L n)) :=
  {s | ∃ a ∈ canVanish A d L eq n, ∃ b ∈ canVanish A d L eq n, s = a * b}

/-- **The canonical vanishing ideal** `I_n` (additively generated by canonical vanishing germs and
their pairwise products) and its square part `I_n^{(2)}`. -/
def vanIdeal (n : ℕ) : AddSubgroup (identityStalk L (arithObject A d L n)) :=
  AddSubgroup.closure (canVanish A d L eq n ∪ canVanishProd A d L eq n)

def vanSq (n : ℕ) : AddSubgroup (identityStalk L (arithObject A d L n)) :=
  AddSubgroup.closure (canVanishProd A d L eq n)

omit [NumberField L] in
theorem vanSq_le (n : ℕ) : vanSq A d L eq n ≤ vanIdeal A d L eq n :=
  AddSubgroup.closure_mono Set.subset_union_right

omit [NumberField L] in
theorem traceDiff_vanSq (n : ℕ) {s : identityStalk L (arithObject A d L n)}
    (hs : s ∈ vanSq A d L eq n) : traceDiff A d L eq n s = 0 := by
  have : vanSq A d L eq n ≤ (traceDiff A d L eq n).ker := by
    rw [vanSq, AddSubgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact traceDiff_mul_vanish A d L eq n ha.2 hb.2
  exact this hs

theorem traceDiff_vanIdeal (n : ℕ) {s : identityStalk L (arithObject A d L n)}
    (hs : s ∈ vanIdeal A d L eq n) : traceDiff A d L eq n s ∈ canOmega A d L eq n := by
  have : vanIdeal A d L eq n ≤ (canOmega A d L eq n).comap (traceDiff A d L eq n) := by
    rw [vanIdeal, AddSubgroup.closure_le]
    rintro s (hs | ⟨a, ha, b, hb, rfl⟩)
    · exact traceDiff_mem A d L eq n hs.1
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap, traceDiff_mul_vanish A d L eq n ha.2 hb.2]
      exact zero_mem _
  exact this hs

/-- **The canonical cotangent module** `I_n / I_n^{(2)}` at `0 ∈ D_n`. -/
abbrev canCot (n : ℕ) :=
  vanIdeal A d L eq n ⧸ (vanSq A d L eq n).addSubgroupOf (vanIdeal A d L eq n)

/-- **The trace-differential on the cotangent module**, `I_n / I_n^{(2)} →+ Ω_n`. -/
def cotMap (n : ℕ) : canCot A d L eq n →+ canOmega A d L eq n :=
  QuotientAddGroup.lift _
    (((traceDiff A d L eq n).comp (vanIdeal A d L eq n).subtype).codRestrict _
      fun s => traceDiff_vanIdeal A d L eq n s.2)
    (fun _ hs => Subtype.ext (traceDiff_vanSq A d L eq n hs))

theorem cotMap_mk (n : ℕ) (s : vanIdeal A d L eq n) :
    (cotMap A d L eq n (QuotientAddGroup.mk s)).1 = traceDiff A d L eq n s := rfl

omit [NumberField L] in
/-- `stepIsogeny^*` on canonical vanishing germs. -/
theorem step_canVanish (n : ℕ) {s : identityStalk L (arithObject A d L (n + 1))}
    (hs : s ∈ canVanish A d L eq (n + 1)) :
    (identityStalkMap L (stepIsogeny A d L n)).hom s ∈ canVanish A d L eq n :=
  ⟨⟨canGerms_step A d L n hs.1.1, canFilter_step A d L eq n hs.1.2⟩,
    by rw [stalkEval_map]; exact hs.2⟩

omit [NumberField L] in
theorem step_vanSq (n : ℕ) :
    vanSq A d L eq (n + 1) ≤
      (vanSq A d L eq n).comap (identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom := by
  rw [vanSq, AddSubgroup.closure_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_comap]
  change (identityStalkMap L (stepIsogeny A d L n)).hom (a * b) ∈ vanSq A d L eq n
  rw [map_mul]
  exact AddSubgroup.subset_closure ⟨_, step_canVanish A d L eq n ha, _,
    step_canVanish A d L eq n hb, rfl⟩

omit [NumberField L] in
theorem step_vanIdeal (n : ℕ) :
    vanIdeal A d L eq (n + 1) ≤
      (vanIdeal A d L eq n).comap (identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom := by
  rw [vanIdeal, AddSubgroup.closure_le]
  rintro s (hs | ⟨a, ha, b, hb, rfl⟩)
  · exact AddSubgroup.subset_closure (Or.inl (step_canVanish A d L eq n hs))
  · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
    change (identityStalkMap L (stepIsogeny A d L n)).hom (a * b) ∈ vanIdeal A d L eq n
    rw [map_mul]
    exact AddSubgroup.subset_closure (Or.inr ⟨_, step_canVanish A d L eq n ha, _,
      step_canVanish A d L eq n hb, rfl⟩)

/-- `stepIsogeny^*` on vanishing ideals. -/
def vanStep (n : ℕ) : vanIdeal A d L eq (n + 1) →+ vanIdeal A d L eq n :=
  ((identityStalkMap L (stepIsogeny A d L n)).hom.toAddMonoidHom.comp
    (vanIdeal A d L eq (n + 1)).subtype).codRestrict _ fun s => step_vanIdeal A d L eq n s.2

/-- **`stepIsogeny^*` on cotangent modules**, `I_{n+1}/I_{n+1}^{(2)} →+ I_n/I_n^{(2)}`. -/
def cotStep (n : ℕ) : canCot A d L eq (n + 1) →+ canCot A d L eq n :=
  QuotientAddGroup.map _ _ (vanStep A d L eq n) (fun _ hs => step_vanSq A d L eq n hs)

/-- **Step compatibility**: `cotMap n ∘ cotStep n = (Ω_{n+1} ≤ Ω_n) ∘ cotMap (n+1)`. -/
theorem cotMap_cotStep (n : ℕ) (z : canCot A d L eq (n + 1)) :
    (cotMap A d L eq n (cotStep A d L eq n z)).1 = (cotMap A d L eq (n + 1) z).1 := by
  induction z using QuotientAddGroup.induction_on with
  | H s =>
    change traceDiff A d L eq n ((identityStalkMap L (stepIsogeny A d L n)).hom s) =
      traceDiff A d L eq (n + 1) s
    exact traceDiff_step A d L eq n s

/-- The cotangent image lands in `Ω_{n+1} ≤ Ω_n` after `stepIsogeny^*`. -/
theorem cotMap_cotStep_mem (n : ℕ) (z : canCot A d L eq (n + 1)) :
    (cotMap A d L eq n (cotStep A d L eq n z)).1 ∈ canOmega A d L eq (n + 1) := by
  rw [cotMap_cotStep]
  exact (cotMap A d L eq (n + 1) z).2

/-- **The step-cotangent module** `(I_n/I_n^{(2)}) / stepIsogeny^*(I_{n+1}/I_{n+1}^{(2)})`. -/
abbrev stepCot (n : ℕ) := canCot A d L eq n ⧸ (cotStep A d L eq n).range

/-- The quotient map onto the step-cotangent module. -/
def stepCotMk (n : ℕ) : canCot A d L eq n →+ stepCot A d L eq n := QuotientAddGroup.mk' _

/-- **The canonical map from the step-cotangent module to `Ω_n ⧸ Ω_{n+1}`.** -/
def stepCotMap (n : ℕ) :
    stepCot A d L eq n →+ canOmega A d L eq n ⧸
      (canOmega A d L eq (n + 1)).addSubgroupOf (canOmega A d L eq n) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (cotMap A d L eq n)) (by
    rintro _ ⟨z, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr (cotMap_cotStep_mem A d L eq n z))

theorem stepCotMap_mk (n : ℕ) (s : vanIdeal A d L eq n) :
    stepCotMap A d L eq n (QuotientAddGroup.mk (QuotientAddGroup.mk s)) =
      QuotientAddGroup.mk (cotMap A d L eq n (QuotientAddGroup.mk s)) := rfl

/-- **The target of `stepCotMap` has order `p^{canStepExp n}`.** -/
theorem stepCotMap_target_card (n : ℕ) :
    Nat.card (canOmega A d L eq n ⧸
      (canOmega A d L eq (n + 1)).addSubgroupOf (canOmega A d L eq n)) =
        p ^ canStepExp A d L eq n :=
  (canCotangent_tower_spec A d L eq n).2.2

end CotangentBridge
section UnitEval
variable (L : IntermediateField ℚ Closure)

instance unitField_subsingleton : Subsingleton (𝟙_ (FieldVariety L)).left :=
  inferInstanceAs (Subsingleton (PrimeSpectrum L))

/-- On `Spec L` every germ at the point of a global section is a base scalar. -/
theorem unit_germ_top (r : Γ((𝟙_ (FieldVariety L)).left, ⊤)) :
    ((𝟙_ (FieldVariety L)).left.presheaf.germ ⊤ (identityPoint L (𝟙_ (FieldVariety L))) trivial).hom r =
      stalkBaseMap L (𝟙_ (FieldVariety L)) ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom r) := by
  unfold stalkBaseMap chartBaseMap
  rw [RingHom.comp_apply]
  congr 1
  change r = ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
    Scheme.Hom.appLE (𝟙 (numberBase L)) ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom r)
  have hid : Scheme.Hom.appLE (𝟙 (numberBase L)) ⊤ ⊤ le_top = 𝟙 _ := by simp [Scheme.Hom.appLE]
  rw [hid, Category.comp_id, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]

/-- **`stalkEval` is evaluation at the unit point.** -/
theorem stalkEval_germ (G : FieldVariety L) [GrpObj G] (W : G.left.Opens)
    (he : identityPoint L G ∈ W) (t : Γ(G.left, W)) :
    stalkEval L G ((G.left.presheaf.germ W (identityPoint L G) he).hom t) =
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
        ((η[G]).left.appLE W ⊤ (fun x _ => by
          rw [Subsingleton.elim x (identityPoint L (𝟙_ (FieldVariety L)))]
          exact identity_mem_preimage L η[G] he) |>.hom t) := by
  rw [← stalkEval_map L η[G], identityStalkMap_germ L η[G] W he t]
  have hle : (⊤ : (𝟙_ (FieldVariety L)).left.Opens) ≤ (η[G]).left ⁻¹ᵁ W := fun x _ => by
    rw [Subsingleton.elim x (identityPoint L (𝟙_ (FieldVariety L)))]
    exact identity_mem_preimage L η[G] he
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hle) _ trivial, unit_germ_top,
    stalkEval_baseScalar]
  rfl

end UnitEval

section ZeroEval
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

local notation "H" => L.fixingSubgroup

/-- The origin of `A⁴` mapped to `D_n`. -/
def zeroPoint (n : ℕ) : ClosedBase ⟶ (arithObject A d L n).left :=
  (nilFour A (𝟙_ ClosedVariety)).left ≫ globalForward A d (H) n ≫ fieldProjection A d L n

theorem nilChart_chartMap (N n : ℕ) :
    nilChart A (p := p) N ≫ chartMap A d L (originBox A) N n = zeroPoint A d L n := by
  rw [chartMap, ← Category.assoc, nilChart_enter]
  rfl

/-- **The zero of `A⁴` maps to the unit point of `D_n`**, after base change to `Closure`. -/
theorem unit_point_lift (n : ℕ) :
    (liftedTest (pointTest L)).hom ≫ (nilFour A (𝟙_ ClosedVariety)).left ≫
        globalForward A d (H) n ≫ fieldProjection A d L n =
      forgetTest (pointTest L) ≫ (η[arithObject A d L n]).left := by
  have e := lift_projection A d L n (pointTest L) 1
  rw [lift_one] at e
  have h1 : (1 : pointTest L ⟶ arithObject A d L n) = η[arithObject A d L n] := by
    change toUnit _ ≫ η = η
    rw [Subsingleton.elim (toUnit (𝟙_ (FieldVariety L))) (𝟙 _), Category.id_comp]
  rw [h1] at e
  refine Eq.trans ?_ e
  have hu : (toUnit (liftedTest (pointTest L))).left = (liftedTest (pointTest L)).hom := by
    simp
  change _ = (toUnit (liftedTest (pointTest L)) ≫ targetZero A d (H) n).left ≫ _
  rw [targetZero, Over.comp_left, Over.comp_left, hu, Category.assoc, Category.assoc]
  rfl

theorem forgetTest_point : forgetTest (pointTest L) =
    (liftedTest (pointTest L)).hom ≫ fieldExtension L := by
  exact (Category.comp_id (forgetTest (pointTest L))).symm.trans (test_square (pointTest L)).w

/-- **Evaluation at the origin of the chart is `stalkEval` at `0 ∈ D_n`.** For a section `t` of
`D_n` over `W ∋ 0` whose level-`N` chart pullback is defined, `evalZero` of the chart function is
the value of the germ of `t` at the identity. -/
instance pointTest_hom_iso : IsIso (pointTest L).hom := by
  change IsIso (𝟙 (numberBase L)); infer_instance

instance liftedTest_point_iso : IsIso (liftedTest (pointTest L)).hom := by
  change IsIso (pullback.snd (pointTest L).hom (fieldExtension L)); infer_instance

/-- **The origin of `A⁴` lands on the unit point of `D_n`**: `zeroPoint = (Spec Closure → Spec L) ≫ e`. -/
theorem zeroPoint_eq (n : ℕ) :
    zeroPoint A d L n = fieldExtension L ≫ (η[arithObject A d L n]).left := by
  rw [← cancel_epi (liftedTest (pointTest L)).hom, ← Category.assoc, ← forgetTest_point]
  exact unit_point_lift A d L n

/-- **Evaluation at the origin of the chart is `stalkEval` at `0 ∈ D_n`.** For a section `t` of
`D_n` over `W ∋ 0` whose level-`N` chart pullback is defined, `evalZero` of the chart function is
the value at the identity of the germ of `t`. -/
theorem evalZero_chartPull (N n : ℕ) (W : (arithObject A d L n).left.Opens)
    (he : identityPoint L (arithObject A d L n) ∈ W)
    (hW : (⊤ : (rationalSpace A (originBox A) (p ^ N)).Opens) ≤
      chartMap A d L (originBox A) N n ⁻¹ᵁ W)
    (t : Γ((arithObject A d L n).left, W)) :
    evalZero A (p := p) N (((chartMap A d L (originBox A) N n).appLE W ⊤ hW).hom t) =
      ((stalkEval L _ (((arithObject A d L n).left.presheaf.germ W _ he).hom t) : L) : Closure) := by
  rw [stalkEval_germ L _ W he t]
  have hle' : (⊤ : (𝟙_ (FieldVariety L)).left.Opens) ≤ (η[arithObject A d L n]).left ⁻¹ᵁ W :=
    fun x _ => by
      rw [Subsingleton.elim x (identityPoint L (𝟙_ (FieldVariety L)))]
      exact identity_mem_preimage L η[arithObject A d L n] he
  have hc : (⊤ : ClosedBase.Opens) ≤ (fieldExtension L ≫ (η[arithObject A d L n]).left) ⁻¹ᵁ W :=
    fun x _ => hle' (show fieldExtension L x ∈ ⊤ from trivial)
  have hx : (nilChart A (p := p) N).appTop.hom
      (((chartMap A d L (originBox A) N n).appLE W ⊤ hW).hom t) =
        (fieldExtension L).appTop.hom (((η[arithObject A d L n]).left.appLE W ⊤ hle').hom t) := by
    rw [appTop_eq_appLE, appTop_eq_appLE]
    change ((chartMap A d L (originBox A) N n).appLE W ⊤ hW ≫
      (nilChart A (p := p) N).appLE ⊤ ⊤ le_top).hom t =
        ((η[arithObject A d L n]).left.appLE W ⊤ hle' ≫ (fieldExtension L).appLE ⊤ ⊤ le_top).hom t
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ => φ.hom t) (appLE_eq_of_eq
      ((nilChart_chartMap A d L N n).trans (zeroPoint_eq A d L n)) W ⊤ _ _)
  unfold evalZero
  rw [CommRingCat.comp_apply, hx, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality,
    CommRingCat.comp_apply]
  rfl

end ZeroEval

section CotangentMap
/-- **Functoriality of augmentation cotangent modules.** A ring map of subrings compatible with
the augmentations induces `I₁/I₁² →+ I₂/I₂²`. -/
def subringCotMap {R₁ R₂ B₁ B₂ : Type*} [CommRing R₁] [CommRing R₂] [CommRing B₁] [CommRing B₂]
    (ev₁ : R₁ →+* B₁) (ev₂ : R₂ →+* B₂) (S₁ : Subring R₁) (S₂ : Subring R₂) (ψ : S₁ →+* S₂)
    (hψ : ∀ x : S₁, ev₁ x = 0 → ev₂ (ψ x) = 0) :
    subringCotangent ev₁ S₁ →+ subringCotangent ev₂ S₂ :=
  have hmap : (subringAugIdeal ev₁ S₁).map ψ ≤ subringAugIdeal ev₂ S₂ :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => hψ x hx
  QuotientAddGroup.map _ _
    { toFun := fun x => ⟨ψ x.1, Ideal.mem_map_of_mem ψ x.2 |> fun h => hmap h⟩
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun a b => Subtype.ext (map_add ψ a.1 b.1) }
    (fun x hx => by
      change ψ x.1 ∈ subringAugIdeal ev₂ S₂ ^ 2
      have h1 : ψ x.1 ∈ ((subringAugIdeal ev₁ S₁) ^ 2).map ψ := Ideal.mem_map_of_mem ψ hx
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_right_mono hmap 2 h1)
end CotangentMap

section KernelComparison
attribute [local instance] levelAction
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

local notation "HG" => L.fixingSubgroup

/-- **The canonical kernel-evaluation ring** at step `n`: the functions `G_n → Closure` obtained by
evaluating canonical depth-`(n+1)` chart functions of level `n+2` along the step kernel. -/
abbrev kerImage (n : ℕ) : Subring (stepDeckGroup A d L n → Closure) :=
  (kerEval A d L n (canRing A d L (n + 2))).range

/-- Evaluation at `1 ∈ G_n`. -/
abbrev kerEvalOne (n : ℕ) : (stepDeckGroup A d L n → Closure) →+* Closure :=
  Pi.evalRingHom _ 1

/-- The augmentation cotangent module of the kernel-evaluation ring. -/
abbrev kerCot (n : ℕ) := subringCotangent (kerEvalOne A d L n) (kerImage A d L n)

/-- **`kerEval` at the identity is `evalZero`.** -/
theorem kerEval_one (n : ℕ) (x : canFixed A d L (n + 2) (n + 1)) :
    kerEval A d L n (canRing A d L (n + 2)) x 1 = evalZero A (p := p) (n + 2) x.1 := by
  change kerEvalFun A d L n x.1 x.2.2 (QuotientGroup.mk 1) = _
  rw [kerEvalFun_mk]
  exact congrArg _ (one_smul _ _)

/-- Pull-up of functions on `G_M` to functions on `G_{M+k}` along `iterDeckHom`. -/
def iterPull (M k : ℕ) :
    (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) →+*
      (stepDeckGroup A d L (M + k) → Closure) :=
  RingHom.pi fun q => ((stepField A d L M).val.toRingHom.comp
    (algebraMap (NumberField.RingOfIntegers (stepField A d L M)) (stepField A d L M))).comp
      (Pi.evalRingHom _ (iterDeckHom A d L M k q))

theorem iterPull_apply (M k : ℕ)
    (φ : stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M))
    (q : stepDeckGroup A d L (M + k)) :
    iterPull A d L M k φ q = ((φ (iterDeckHom A d L M k q)).1 : Closure) := rfl

/-- The canonical step-kernel ring `R_k` pulls up into the kernel-evaluation ring at `M + k`. -/
theorem iterPull_mem (M k : ℕ) {φ} (hφ : φ ∈ integralKernelSubring A d L M k) :
    iterPull A d L M k φ ∈ kerImage A d L (M + k) := by
  obtain ⟨x, hx, -, h⟩ := hφ
  refine ⟨⟨x, hx⟩, funext fun q => ?_⟩
  rw [iterPull_apply, h q]
  rfl

/-- **The ring map `R_k →+* kerImage (M+k)`.** -/
def kernelToImage (M k : ℕ) : integralKernelSubring A d L M k →+* kerImage A d L (M + k) :=
  (iterPull A d L M k).restrict _ _ fun _ hφ => iterPull_mem A d L M k hφ

theorem kernelToImage_aug (M k : ℕ) (φ : integralKernelSubring A d L M k)
    (hφ : evalOneRingHom A d L M φ = 0) :
    kerEvalOne A d L (M + k) (kernelToImage A d L M k φ) = 0 := by
  change ((φ.1 (iterDeckHom A d L M k 1)).1 : Closure) = 0
  rw [map_one]
  change (((evalOneRingHom A d L M φ.1).1 : stepField A d L M) : Closure) = 0
  rw [hφ]; rfl

/-- **The step-kernel cotangent maps to the kernel-evaluation cotangent**:
`augIdeal M k / (augIdeal M k)² →+ kerCot (M + k)`. -/
def kernelCotToKerCot (M k : ℕ) : kernelCotangent A d L M k →+ kerCot A d L (M + k) :=
  subringCotMap _ _ _ _ (kernelToImage A d L M k) (kernelToImage_aug A d L M k)

end KernelComparison

section RepComparison
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)

attribute [local instance] tangentModule
attribute [local instance] tangentQ

/-- **Canonical vanishing representatives** at `0 ∈ D_{n+1}`: pairs (germ, level-`(n+2)` chart
function) of a section `t` of `D_{n+1}` whose chart function is canonical, whose germ lies in the
canonical filter, and whose value at `0` vanishes. -/
def canRep (n : ℕ) :
    Set (identityStalk L (arithObject A d L (n + 1)) × levelRing A (originBox A) (p := p) (n + 2)) :=
  {z | ∃ (W : (arithObject A d L (n + 1)).left.Opens)
    (he : identityPoint L (arithObject A d L (n + 1)) ∈ W)
    (hW : (⊤ : (rationalSpace A (originBox A) (p ^ (n + 2))).Opens) ≤
      chartMap A d L (originBox A) (n + 2) (n + 1) ⁻¹ᵁ W)
    (t : Γ((arithObject A d L (n + 1)).left, W)),
      ((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE W ⊤ hW).hom t ∈
        canFixed A d L (n + 2) (n + 1) ∧
      ((arithObject A d L (n + 1)).left.presheaf.germ W _ he).hom t ∈ canFilter A d L eq (n + 1) ∧
      stalkEval L _ (((arithObject A d L (n + 1)).left.presheaf.germ W _ he).hom t) = 0 ∧
      z = (((arithObject A d L (n + 1)).left.presheaf.germ W _ he).hom t,
        ((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE W ⊤ hW).hom t)}

def canRepProd (n : ℕ) :
    Set (identityStalk L (arithObject A d L (n + 1)) × levelRing A (originBox A) (p := p) (n + 2)) :=
  {z | ∃ a ∈ canRep A d L eq n, ∃ b ∈ canRep A d L eq n, z = a * b}

/-- The representative vanishing ideal and its square part. -/
def repIdeal (n : ℕ) := AddSubgroup.closure (canRep A d L eq n ∪ canRepProd A d L eq n)
def repSq (n : ℕ) := AddSubgroup.closure (canRepProd A d L eq n)

omit [NumberField L] in
theorem canRep_fst {n : ℕ} {z} (hz : z ∈ canRep A d L eq n) : z.1 ∈ canVanish A d L eq (n + 1) := by
  obtain ⟨W, he, hW, t, ht, hf, h0, rfl⟩ := hz
  exact ⟨⟨⟨n + 2, W, he, hW, t, ht, rfl⟩, hf⟩, h0⟩

omit [NumberField L] in
theorem canRep_snd {n : ℕ} {z} (hz : z ∈ canRep A d L eq n) :
    z.2 ∈ canFixed A d L (n + 2) (n + 1) ∧ evalZero A (p := p) (n + 2) z.2 = 0 := by
  obtain ⟨W, he, hW, t, ht, hf, h0, rfl⟩ := hz
  refine ⟨ht, ?_⟩
  change evalZero A (p := p) (n + 2) (((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE W ⊤ hW).hom t) = 0
  rw [evalZero_chartPull A d L _ _ W he hW t, h0]; rfl

omit [NumberField L] in
theorem repIdeal_fst (n : ℕ) : repIdeal A d L eq n ≤
    (vanIdeal A d L eq (n + 1)).comap (AddMonoidHom.fst _ _) := by
  rw [repIdeal, AddSubgroup.closure_le]
  rintro z (hz | ⟨a, ha, b, hb, rfl⟩)
  · exact AddSubgroup.subset_closure (Or.inl (canRep_fst A d L eq hz))
  · exact AddSubgroup.subset_closure (Or.inr ⟨_, canRep_fst A d L eq ha, _, canRep_fst A d L eq hb, rfl⟩)

omit [NumberField L] in
theorem repSq_fst (n : ℕ) : repSq A d L eq n ≤
    (vanSq A d L eq (n + 1)).comap (AddMonoidHom.fst _ _) := by
  rw [repSq, AddSubgroup.closure_le]
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact AddSubgroup.subset_closure ⟨_, canRep_fst A d L eq ha, _, canRep_fst A d L eq hb, rfl⟩

omit [NumberField L] in
theorem repSq_le (n : ℕ) : repSq A d L eq n ≤ repIdeal A d L eq n :=
  AddSubgroup.closure_mono Set.subset_union_right

/-- The additive subgroup of pairs whose chart coordinate is canonical and vanishes at the origin. -/
def chartVan (n : ℕ) :
    AddSubgroup (identityStalk L (arithObject A d L (n + 1)) × levelRing A (originBox A) (p := p) (n + 2)) :=
  (canFixed A d L (n + 2) (n + 1)).toAddSubgroup.comap (AddMonoidHom.snd _ _) ⊓
    ((evalZero A (p := p) (n + 2)).toAddMonoidHom.comp (AddMonoidHom.snd _ _)).ker

omit [NumberField L] in
theorem repIdeal_chartVan (n : ℕ) : repIdeal A d L eq n ≤ chartVan A d L n := by
  rw [repIdeal, AddSubgroup.closure_le]
  rintro z (hz | ⟨a, ha, b, hb, rfl⟩)
  · exact ⟨(canRep_snd A d L eq hz).1, (canRep_snd A d L eq hz).2⟩
  · refine ⟨(canFixed A d L (n + 2) (n + 1)).mul_mem (canRep_snd A d L eq ha).1
      (canRep_snd A d L eq hb).1, ?_⟩
    change evalZero A (p := p) (n + 2) (a.2 * b.2) = 0
    rw [map_mul, (canRep_snd A d L eq ha).2, zero_mul]

end RepComparison

section RepKernel
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)
attribute [local instance] levelAction

/-- The chart coordinate of a pair in `chartVan`, as a canonical chart function. -/
def chartVanSnd (n : ℕ) : chartVan A d L n →+ canFixed A d L (n + 2) (n + 1) :=
  ((AddMonoidHom.snd _ _).comp (chartVan A d L n).subtype).codRestrict
    (canFixed A d L (n + 2) (n + 1)).toAddSubgroup fun z => z.2.1

theorem kerEval_chartVanSnd_mem (n : ℕ) (z : chartVan A d L n) :
    (kerEval A d L n (canRing A d L (n + 2))).rangeRestrict (chartVanSnd A d L n z) ∈
      subringAugIdeal (kerEvalOne A d L n) (kerImage A d L n) := by
  change kerEval A d L n (canRing A d L (n + 2)) (chartVanSnd A d L n z) 1 = 0
  rw [kerEval_one]
  exact z.2.2

/-- **Kernel evaluation of representatives**, landing in the augmentation ideal of `kerImage n`. -/
def repToKer (n : ℕ) :
    repIdeal A d L eq n →+ subringAugIdeal (kerEvalOne A d L n) (kerImage A d L n) :=
  (((kerEval A d L n (canRing A d L (n + 2))).rangeRestrict.toAddMonoidHom.comp
    (chartVanSnd A d L n)).codRestrict
      (subringAugIdeal (kerEvalOne A d L n) (kerImage A d L n)).toAddSubgroup
      (kerEval_chartVanSnd_mem A d L n)).comp
    (AddSubgroup.inclusion (repIdeal_chartVan A d L eq n))

theorem repToKer_mul {n : ℕ} {a b} (ha : a ∈ canRep A d L eq n) (hb : b ∈ canRep A d L eq n) :
    ((repToKer A d L eq n ⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩ :
      kerImage A d L n)) =
      (repToKer A d L eq n ⟨a, AddSubgroup.subset_closure (Or.inl ha)⟩ : kerImage A d L n) *
        (repToKer A d L eq n ⟨b, AddSubgroup.subset_closure (Or.inl hb)⟩ : kerImage A d L n) := by
  apply Subtype.ext
  change kerEval A d L n (canRing A d L (n + 2)) ⟨a.2 * b.2, (canFixed A d L (n + 2) (n + 1)).mul_mem
      (canRep_snd A d L eq ha).1 (canRep_snd A d L eq hb).1⟩ =
    kerEval A d L n (canRing A d L (n + 2)) ⟨a.2, (canRep_snd A d L eq ha).1⟩ *
      kerEval A d L n (canRing A d L (n + 2)) ⟨b.2, (canRep_snd A d L eq hb).1⟩
  exact map_mul (kerEval A d L n (canRing A d L (n + 2))) ⟨a.2, (canRep_snd A d L eq ha).1⟩
    ⟨b.2, (canRep_snd A d L eq hb).1⟩

/-- **The representative cotangent module**. -/
abbrev repCot (n : ℕ) := repIdeal A d L eq n ⧸ (repSq A d L eq n).addSubgroupOf (repIdeal A d L eq n)

/-- **Representatives to the kernel-evaluation cotangent** `kerCot n`. -/
def repCotToKer (n : ℕ) : repCot A d L eq n →+ kerCot A d L n :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (repToKer A d L eq n)) (by
    have hle : repSq A d L eq n ≤ (((Submodule.comap (subringAugIdeal (kerEvalOne A d L n)
        (kerImage A d L n)).subtype
          (subringAugIdeal (kerEvalOne A d L n) (kerImage A d L n) ^ 2)).toAddSubgroup.comap
          (repToKer A d L eq n)).map (repIdeal A d L eq n).subtype) := by
      rw [repSq, AddSubgroup.closure_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩, ?_, rfl⟩
      change ((repToKer A d L eq n ⟨a * b, AddSubgroup.subset_closure (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩ :
        kerImage A d L n)) ∈ subringAugIdeal (kerEvalOne A d L n) (kerImage A d L n) ^ 2
      rw [repToKer_mul A d L eq ha hb, pow_two]
      exact Ideal.mul_mem_mul (repToKer A d L eq n _).2 (repToKer A d L eq n _).2
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hle hz
    have : w = z := Subtype.ext hwz
    subst this
    rw [AddMonoidHom.mem_ker]
    exact (QuotientAddGroup.eq_zero_iff (repToKer A d L eq n w)).mpr hw)

/-- **`kerEval` at `1 ∈ G_n` of the chart function of a section of `D_{n+1}` is the value at
`0 ∈ D_{n+1}` of its germ**: `kerEval (chart t) 1 = evalZero (chart t) = stalkEval (germ t)`. -/
theorem kerEval_chartPull_one (n : ℕ) (W : (arithObject A d L (n + 1)).left.Opens)
    (he : identityPoint L (arithObject A d L (n + 1)) ∈ W)
    (hW : (⊤ : (rationalSpace A (originBox A) (p ^ (n + 2))).Opens) ≤
      chartMap A d L (originBox A) (n + 2) (n + 1) ⁻¹ᵁ W)
    (t : Γ((arithObject A d L (n + 1)).left, W))
    (ht : ((chartMap A d L (originBox A) (n + 2) (n + 1)).appLE W ⊤ hW).hom t ∈
      canFixed A d L (n + 2) (n + 1)) :
    kerEval A d L n (canRing A d L (n + 2)) ⟨_, ht⟩ 1 =
      ((stalkEval L _ (((arithObject A d L (n + 1)).left.presheaf.germ W _ he).hom t) : L) :
        Closure) := by
  rw [kerEval_one]
  exact evalZero_chartPull A d L (n + 2) (n + 1) W he hW t

end RepKernel

section RepOmega
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  [NumberField L] (eq : L.fixingSubgroup = principalFrame A d.basis)
attribute [local instance] tangentModule
attribute [local instance] tangentQ

/-- **Representatives to the canonical cotangent of `D_{n+1}`.** -/
def repCotToCanCot (n : ℕ) : repCot A d L eq n →+ canCot A d L eq (n + 1) :=
  QuotientAddGroup.map _ _
    (((AddMonoidHom.fst _ _).comp (repIdeal A d L eq n).subtype).codRestrict _
      fun z => repIdeal_fst A d L eq n z.2)
    (fun _ hz => repSq_fst A d L eq n hz)

/-- **The representative cotangent maps to `Ω_{n+1} ⧸ Ω_{n+2}`** (through the step-cotangent
module of `D_{n+1}`), a group of order `p^{canStepExp (n+1)}`. -/
def repCotToOmega (n : ℕ) : repCot A d L eq n →+ canOmega A d L eq (n + 1) ⧸
    (canOmega A d L eq (n + 1 + 1)).addSubgroupOf (canOmega A d L eq (n + 1)) :=
  ((stepCotMap A d L eq (n + 1)).comp (stepCotMk A d L eq (n + 1))).comp (repCotToCanCot A d L eq n)

/-- On a representative `(germ t, chart t)`, `repCotToOmega` is the class of the trace-differential
of `t`, while `repCotToKer` is the class of its kernel evaluation, whose value at `1 ∈ G_n` is
`stalkEval (germ t) = 0`. -/
theorem repCotToOmega_mk (n : ℕ) (z : repIdeal A d L eq n) :
    repCotToOmega A d L eq n (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk ⟨traceDiff A d L eq (n + 1) z.1.1,
        traceDiff_vanIdeal A d L eq (n + 1) (repIdeal_fst A d L eq n z.2)⟩ := rfl

omit [NumberField L] in
theorem repCotToKer_mk (n : ℕ) (z : repIdeal A d L eq n) :
    repCotToKer A d L eq n (QuotientAddGroup.mk z) =
      Submodule.Quotient.mk (repToKer A d L eq n z) := rfl

end RepOmega
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
