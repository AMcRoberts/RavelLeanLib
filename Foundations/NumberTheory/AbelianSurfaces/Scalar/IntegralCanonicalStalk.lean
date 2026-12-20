/- Ravel Project, various models
**Integral canonical germs lie in the integral closure of `canIntegral`.**

* Generic-point injectivity (abstract schemes): ring maps out of the generic stalk of an integral
  scheme are injective (`stalk_generic_injective`), so generization followed by the stalk map of a
  morphism hitting the generic point is injective (`generic_stalk_injective`), and chart pullbacks
  have germs `germ_appLE_generic`.
* `chart_generic`: the level-`N` depth-`0` chart hits the generic point of `D_0` (the origin open
  is a chart image, `originOpen_chart_point`; `A⁴ → D_0` then sends generic point to generic point).
* `canRing_mem_pow`: `canRing N = [p^N]^*⟨originGens⟩` (deck translates of `[p]`-pullbacks are
  `[p]`-pullbacks, `pChartHom_smul`), and `[p^N]^*` of an origin section is a chart pullback of
  its `[p^N]`-pullback on `D_0` (`forward_power`, `chartMap_pChartPow`, `pChartPow_originToLevel`).
* `germ_originGens_mem`: with centred origin generators, their ring has germs in `canIntegral`.
* `intCanGerms_canMap_mem`: `(canMap n)^* s ∈ intClosureStalk` for every `s ∈ intCanGerms n`.
* `intClosureStalk_lattice_le`: the joined tower `L^{germ}_0` contains the stalk lattice of
  `intClosureStalk`, so its full rank reduces to bounded derivatives on `intClosureStalk`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalConormal
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section

section GenericPoint

/-- Ring maps out of the stalk at the generic point of an integral scheme are injective. -/
theorem stalk_generic_injective {Y : Scheme} [IsIntegral Y] {z : Y} (hz : z = genericPoint Y)
    {R : CommRingCat} [Nontrivial R] (φ : Y.presheaf.stalk z ⟶ R) : Function.Injective φ.hom := by
  subst hz
  let φ' : Y.functionField →+* R := φ.hom
  exact φ'.injective

/-- A map of irreducible schemes hitting the generic point sends generic point to generic point. -/
theorem map_genericPoint {X Y : Scheme} [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y)
    {x : X} (hx : f x = genericPoint Y) : f (genericPoint X) = genericPoint Y := by
  have h1 : f (genericPoint X) ⤳ genericPoint Y :=
    hx ▸ (genericPoint_specializes x).map f.continuous
  exact (h1.antisymm (genericPoint_specializes _)).eq

/-- The generic point of an irreducible scheme lies in the range of every open immersion
with nonempty source. -/
theorem genericPoint_mem_range {X Y : Scheme} [IrreducibleSpace Y] (i : X ⟶ Y)
    [IsOpenImmersion i] (x : X) : genericPoint Y ∈ Set.range i :=
  ((genericPoint_spec Y).mem_open_set_iff i.isOpenEmbedding.isOpen_range).mpr
    ⟨i x, trivial, x, rfl⟩

/-- **Generization to a generic image point, then the stalk map, is injective.** -/
theorem generic_stalk_injective {X Y : Scheme} [IsIntegral Y] (f : X ⟶ Y) (x : X)
    (hx : f x = genericPoint Y) {y₀ : Y} (h : f x ⤳ y₀) :
    Function.Injective (Y.presheaf.stalkSpecializes h ≫ f.stalkMap x).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨W, hy₀, a, rfl⟩ := Y.presheaf.exists_germ_eq s
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply] at hs
  have h1 := stalk_generic_injective hx (f.stalkMap x) (hs.trans (map_zero _).symm)
  have h2 := germ_injective_of_isIntegral Y (f x) (h.mem_open W.isOpen hy₀)
    (h1.trans (map_zero _).symm)
  rw [h2, map_zero]

/-- **Pullback germs at a generic chart point.** -/
theorem germ_appLE_generic {X Y : Scheme} (f : X ⟶ Y) (x : X) {y₀ : Y} (h : f x ⤳ y₀)
    (W : Y.Opens) (hy₀ : y₀ ∈ W) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ W) (a : Γ(Y, W)) :
    (X.presheaf.germ ⊤ x (show x ∈ (⊤ : X.Opens) from trivial)).hom ((f.appLE W ⊤ e).hom a) =
      (Y.presheaf.stalkSpecializes h ≫ f.stalkMap x).hom ((Y.presheaf.germ W y₀ hy₀).hom a) := by
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
    Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

end GenericPoint

section IntTransfer
variable {B C D : Type*} [CommRing B] [CommRing C] [CommRing D]

/-- **Integrality descends along an injective ring map.** -/
theorem mem_intClosure_of_injective (T : Subring D) (j : D →+* C) (hj : Function.Injective j)
    {s : D} (hs : j s ∈ subringIntClosure (T.map j)) : s ∈ subringIntClosure T := by
  obtain ⟨P, hPm, hPs⟩ := hs
  let ψ : T.map j →+* T := (Subring.equivMapOfInjective T j hj).symm.toRingHom
  refine ⟨P.map ψ, hPm.map ψ, hj ?_⟩
  have hcomp : (j.comp (algebraMap T D)).comp ψ = algebraMap (T.map j) C := by
    ext c
    exact congrArg Subtype.val ((Subring.equivMapOfInjective T j hj).apply_symm_apply c)
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcomp]
  exact hPs

/-- **Integrality through a chart and a generic stalk map.** If `Φ` carries `R` into `j(T)`
with `j` injective, an element integral over `R` with `Φ y = j s` gives `s` integral over `T`. -/
theorem intClosure_transfer (R : Subring B) (T : Subring D) (Φ : B →+* C) (j : D →+* C)
    (hj : Function.Injective j) (hR : ∀ r ∈ R, Φ r ∈ T.map j) {y : B}
    (hy : y ∈ subringIntClosure R) {s : D} (hys : Φ y = j s) : s ∈ subringIntClosure T :=
  mem_intClosure_of_injective T j hj (hys ▸ subringIntClosure_map R (T.map j) Φ hR hy)

end IntTransfer

section ChartGeneric
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup

/-- **`[p]` on the orbit quotients**: `A⁴ → Y_n → D_n → D_n` (`[p]`) equals `[p]` on `A⁴` then
`A⁴ → Y_n → D_n`. -/
theorem forward_power (n : ℕ) :
    globalForward A d (HG) n ≫ fieldProjection A d L n ≫ ((𝟙 (arithObject A d L n)) ^ p).left =
      ((𝟙 (totalObject A)) ^ p).left ≫ globalForward A d (HG) n ≫ fieldProjection A d L n := by
  have hq : forwardOver A d (HG) n ≫ compareMap A d L ((𝟙 (arithObject A d L n)) ^ p) =
      ((𝟙 (totalObject A)) ^ p) ≫ forwardOver A d (HG) n := by
    rw [compareMap_pow, MonObj.comp_pow, Category.comp_id, MonObj.pow_comp, Category.id_comp]
  have e := congrArg (fun f => f.left ≫ fieldProjection A d L n) hq
  simp only [Over.comp_left, Category.assoc, compareMap_proj] at e
  exact e

/-- **`[p]` on charts at depth `0`.** -/
theorem chartMap_pow (N : ℕ) :
    pChart A (originBox A) N ≫ chartMap A d L (originBox A) N 0 =
      chartMap A d L (originBox A) (N + 1) 0 ≫ ((𝟙 (arithObject A d L 0)) ^ p).left := by
  rw [chartMap, chartMap, Category.assoc, Category.assoc, forward_power A d L 0,
    ← Category.assoc (pChart A (originBox A) N), pChart_enter, Category.assoc]

/-- **`[p^N]` on charts at depth `0`.** -/
theorem chartMap_pChartPow (N : ℕ) :
    pChartPow A (originBox A) N ≫ chartMap A d L (originBox A) 0 0 =
      chartMap A d L (originBox A) N 0 ≫ ((𝟙 (arithObject A d L 0)) ^ (p ^ N)).left := by
  induction N with
  | zero =>
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp, show (𝟙 (arithObject A d L 0)) ^ (p ^ 0) = 𝟙 _ by rw [pow_zero, pow_one]]
    rfl
  | succ N ih =>
    change (pChart A (originBox A) N ≫ pChartPow A (originBox A) N) ≫ _ = _
    rw [Category.assoc, ih, ← Category.assoc, chartMap_pow, Category.assoc, ← Over.comp_left,
      MonObj.comp_pow, Category.comp_id, ← pow_mul, ← pow_succ']

/-- **Every point of the depth-`n` origin open is a level-`n` chart point.** -/
theorem originOpen_chart_point (n : ℕ) {y : (arithObject A d L n).left}
    (hy : y ∈ originOpen A d L n) : ∃ x, chartMap A d L (originBox A) n n x = y := by
  obtain ⟨z, -, rfl⟩ := hy
  obtain ⟨w, rfl⟩ := (arithProjection A d L n (originBox A)).surjective z
  have hsur := (local_spectrum A d.basis L.fixingSubgroup n
    (pre_stable (p := p) A n (extendBox A (originBox A)).val)).2.1.surjective
  obtain ⟨u, hu⟩ := hsur w
  have : IsAffine (rationalSpace A (originBox A) (p ^ n)) :=
    upstairs_affine (p := p) A d n (extendBox A (originBox A))
  obtain ⟨x, rfl⟩ := (rationalSpace A (originBox A) (p ^ n)).isoSpec.hom.surjective u
  refine ⟨x, ?_⟩
  rw [chartMap_self]
  simp only [Scheme.Hom.comp_apply]
  rw [← hu]
  rfl

instance arith_integral (n : ℕ) : IsIntegral (arithObject A d L n).left := field_integral A d L n

/-- **The level-`N` depth-`0` chart hits the generic point of `D_0`.** -/
theorem chart_generic (N : ℕ) :
    ∃ y, chartMap A d L (originBox A) N 0 y = genericPoint (arithObject A d L 0).left := by
  have hη : genericPoint (arithObject A d L 0).left ∈ originOpen A d L 0 :=
    ((genericPoint_spec _).mem_open_set_iff (originOpen A d L 0).isOpen).mpr
      ⟨_, trivial, identity_mem_originOpen A d L 0⟩
  obtain ⟨x₀, hx₀⟩ := originOpen_chart_point A d L 0 hη
  have : IsIntegral (totalSpace A) := total_integral A
  have : IsIntegral (fieldModel A d L 0) := field_integral A d L 0
  have hG := map_genericPoint (globalForward A d (HG) 0 ≫ fieldProjection A d L 0)
    (x := rationalEnter A (originBox A) (p ^ 0) x₀) (by exact hx₀)
  obtain ⟨y, hy⟩ := genericPoint_mem_range (rationalEnter A (originBox A) (p ^ N))
    ((nilChart A (p := p) N) (IsLocalRing.closedPoint Closure))
  refine ⟨y, ?_⟩
  have h2 := congrArg (fun z => (globalForward A d (HG) 0 ≫ fieldProjection A d L 0) z) hy
  exact h2.trans hG

end ChartGeneric
section CanRingPow
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

/-- **`canRing 0` is generated by the origin generators** (`K_0` is trivial). -/
theorem canRing_zero_mem {z : levelRing A (originBox A) (p := p) 0} (hz : z ∈ canRing A d L 0) :
    ∃ s ∈ Subring.closure (originGens A d L : Set Γ((arithObject A d L 0).left, originOpen A d L 0)),
      z = originToLevel A d L 0 s := by
  have hle : canRing A d L 0 ≤ (Subring.closure (originGens A d L :
      Set Γ((arithObject A d L 0).left, originOpen A d L 0))).map (originToLevel A d L 0) := by
    rw [canRing, stableHull, Subring.closure_le]
    intro w hw
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hw
    obtain ⟨x, ⟨r, hr, rfl⟩, rfl⟩ := hg
    refine ⟨r, Subring.subset_closure hr, ?_⟩
    change originToLevel A d L 0 r = g • originToLevel A d L 0 r
    rw [show g = 1 from Multiplicative.toAdd.injective (zeroKernel A d (HG) _), one_smul]
  obtain ⟨s, hs, rfl⟩ := hle hz
  exact ⟨s, hs, rfl⟩

/-- **`canRing (N+1) ⊆ [p]^* canRing N`**: deck translates of `[p]`-pullbacks are `[p]`-pullbacks
of deck translates (`pChartHom_smul`, `canRing_smul`). -/
theorem canRing_succ_mem (N : ℕ) {z : levelRing A (originBox A) (p := p) (N + 1)}
    (hz : z ∈ canRing A d L (N + 1)) :
    ∃ w ∈ canRing A d L N, z = pChartHom A (originBox A) N w := by
  have hle : canRing A d L (N + 1) ≤ (canRing A d L N).map (pChartHom A (originBox A) N) := by
    rw [canRing, stableHull, Subring.closure_le]
    intro v hv
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hv
    obtain ⟨x, ⟨w, hw, rfl⟩, rfl⟩ := hg
    exact ⟨_, canRing_smul A d L N _ hw, pChartHom_smul A d (HG) (originBox A) N g w⟩
  obtain ⟨w, hw, rfl⟩ := hle hz
  exact ⟨w, hw, rfl⟩

/-- **`canRing N = [p^N]^* canRing 0`**, generated by the origin generators. -/
theorem canRing_mem_pow (N : ℕ) {z : levelRing A (originBox A) (p := p) N}
    (hz : z ∈ canRing A d L N) :
    ∃ s ∈ Subring.closure (originGens A d L : Set Γ((arithObject A d L 0).left, originOpen A d L 0)),
      z = (pChartPow A (originBox A) N).appTop.hom (originToLevel A d L 0 s) := by
  induction N with
  | zero =>
    obtain ⟨s, hs, rfl⟩ := canRing_zero_mem A d L hz
    exact ⟨s, hs, rfl⟩
  | succ N ih =>
    obtain ⟨w, hw, rfl⟩ := canRing_succ_mem A d L N hz
    obtain ⟨s, hs, rfl⟩ := ih hw
    refine ⟨s, hs, ?_⟩
    change _ = (pChart A (originBox A) N ≫ pChartPow A (originBox A) N).appTop.hom _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

theorem chartMap_pow_le (N : ℕ) :
    (⊤ : (rationalSpace A (originBox A) (p ^ N)).Opens) ≤
      chartMap A d L (originBox A) N 0 ⁻¹ᵁ
        (((𝟙 (arithObject A d L 0)) ^ (p ^ N)).left ⁻¹ᵁ originOpen A d L 0) := fun x _ => by
  change (chartMap A d L (originBox A) N 0 ≫ ((𝟙 (arithObject A d L 0)) ^ (p ^ N)).left) x ∈
    originOpen A d L 0
  rw [← chartMap_pChartPow, Scheme.Hom.comp_apply]
  exact chartMap_le A d L 0 trivial

/-- **`[p^N]^*` of an origin section is the level-`N` chart pullback of its `[p^N]`-pullback.** -/
theorem pChartPow_originToLevel (N : ℕ) (s : Γ((arithObject A d L 0).left, originOpen A d L 0)) :
    (pChartPow A (originBox A) N).appTop.hom (originToLevel A d L 0 s) =
      ((chartMap A d L (originBox A) N 0).appLE
        (((𝟙 (arithObject A d L 0)) ^ (p ^ N)).left ⁻¹ᵁ originOpen A d L 0) ⊤
        (chartMap_pow_le A d L N)).hom
        ((((𝟙 (arithObject A d L 0)) ^ (p ^ N)).left.app (originOpen A d L 0)).hom s) := by
  rw [originToLevel_eq_appLE, appTop_eq_appLE]
  change ((chartMap A d L (originBox A) 0 0).appLE (originOpen A d L 0) ⊤ (chartMap_le A d L 0) ≫
    (pChartPow A (originBox A) N).appLE ⊤ ⊤ le_top).hom s = _
  rw [Scheme.Hom.appLE_comp_appLE]
  exact appLE_comp_apply _ _ _ (chartMap_pChartPow A d L N) _ _ _ s

/-- **Germs of the origin-generator ring lie in `canIntegral`** (centred generators). -/
theorem germ_originGens_mem {s : Γ((arithObject A d L 0).left, originOpen A d L 0)}
    (hs : s ∈ Subring.closure (originGens A d L :
      Set Γ((arithObject A d L 0).left, originOpen A d L 0))) :
    ((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
      (identity_mem_originOpen A d L 0)).hom s ∈ canIntegral A d L := by
  have hle : Subring.closure (originGens A d L :
      Set Γ((arithObject A d L 0).left, originOpen A d L 0)) ≤
      (canIntegral A d L).comap ((arithObject A d L 0).left.presheaf.germ (originOpen A d L 0) _
        (identity_mem_originOpen A d L 0)).hom := by
    refine Subring.closure_le.mpr fun r hr => Subring.subset_closure (Or.inr ⟨0, r, hr, ?_⟩)
    dsimp only
    rw [originGens_eval_zero A d L r hr, map_zero, sub_zero,
      identityStalkMap_congr L (show (𝟙 (arithObject A d L 0)) ^ (p ^ 0) = 𝟙 _ by
        rw [pow_zero, pow_one]), identityStalkMap_id]
    rfl
  exact hle hs

end CanRingPow

section IntCanGermsStalk
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (eq : L.fixingSubgroup = principalFrame A d.basis)
attribute [local instance] levelAction

/-- **Integral canonical germs are integral over `canIntegral`.** For `s ∈ intCanGerms n`, the
pullback `(canMap n)^* s` lies in `intClosureStalk`: its level-`N` chart function is integral
over `canRing N = [p^N]^*⟨originGens⟩`, and the generic-point stalk map of the chart is
injective. -/
theorem intCanGerms_canMap_mem (n : ℕ) {s : identityStalk L (arithObject A d L n)}
    (hs : s ∈ intCanGerms A d L n) :
    (identityStalkMap L (canMap A d L eq n)).hom s ∈ intClosureStalk A d L := by
  obtain ⟨N, W, he, hW, t, ht, rfl⟩ := hs
  obtain ⟨y, hy⟩ := chart_generic A d L N
  have hsp : chartMap A d L (originBox A) N 0 y ⤳ identityPoint L (arithObject A d L 0) :=
    hy ▸ genericPoint_specializes _
  have hj := generic_stalk_injective (chartMap A d L (originBox A) N 0) y hy hsp
  rw [identityStalkMap_germ]
  have hW' : (⊤ : (rationalSpace A (originBox A) (p ^ N)).Opens) ≤
      chartMap A d L (originBox A) N 0 ⁻¹ᵁ ((canMap A d L eq n).left ⁻¹ᵁ W) := fun x _ => by
    change (chartMap A d L (originBox A) N 0 ≫ (canMap A d L eq n).left) x ∈ W
    rw [← chartMap_canMap]
    exact hW trivial
  refine intClosureStalk_closed A d L (intClosure_transfer (canRing A d L N) (intClosureStalk A d L)
    ((rationalSpace A (originBox A) (p ^ N)).presheaf.germ ⊤ y
      (show y ∈ (⊤ : (rationalSpace A (originBox A) (p ^ N)).Opens) from trivial)).hom
    _ hj ?_ ht.1 ?_)
  · intro r hr
    obtain ⟨s₀, hs₀, rfl⟩ := canRing_mem_pow A d L N hr
    rw [pChartPow_originToLevel, germ_appLE_generic _ y hsp _
      (identity_mem_preimage L ((𝟙 (arithObject A d L 0)) ^ (p ^ N))
        (identity_mem_originOpen A d L 0))]
    refine ⟨_, ?_, rfl⟩
    rw [← identityStalkMap_germ L ((𝟙 (arithObject A d L 0)) ^ (p ^ N)) (originOpen A d L 0)
      (identity_mem_originOpen A d L 0) s₀]
    exact intClosureStalk_pow_stable A d L N
      (canIntegral_le_intClosureStalk A d L (germ_originGens_mem A d L hs₀))
  · rw [appLE_comp_apply _ _ _ (chartMap_canMap A d L eq (originBox A) N n) W hW hW' t]
    exact germ_appLE_generic _ y hsp _ _ _ _

attribute [local instance] tangentModule in
/-- **The joined tower contains the `intClosureStalk` lattice**: `L^{germ}_0 ⊇ Λ(intClosureStalk)`. -/
theorem intClosureStalk_lattice_le :
    stalkLattice L (arithObject A d L 0) (intClosureStalk A d L : Set (identityStalk L (arithObject A d L 0))) ≤
      intGermTowerLattice A d L eq 0 := by
  intro x hx
  rw [intGermTowerLattice, mem_setTower]
  simp_rw [← stalkDeriv_map, canMap_zero_stalk]
  intro s hs
  have h := intCanGerms_canMap_mem A d L eq 0 hs
  rw [canMap_zero_stalk] at h
  exact hx s h

end IntCanGermsStalk

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
