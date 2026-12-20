/- Ravel Project, various models
Raynaud–Faltings stabilization of the canonical step-kernel integral rings
on the `L`-rational isogeny tower `D_n = A⁴ / K_n`.

Because `originBox A` contains `0`, the level-`N` affine chart
`rationalSpace A (originBox A) (p ^ N) = [p^N]⁻¹(originBox A)` contains the
zero section `nilChart N : ClosedBase ⟶ rationalSpace A (originBox A) (p ^ N)`,
and hence all of `K_N ⊆ A⁴[p^N]` via deck translations `chartDeck k`.

Key results:
1. `evalZero N : levelRing N →+* Closure` is evaluation at `0`, compatible with
   `[p]^*` (`evalZero_pChart`) and Galois action `fieldChart g` (`evalZero_fieldChart`).
2. Beyond the stable depth `M`, `deckP` induces an `H`-equivariant group isomorphism
   `deckStepIso n : stepDeckGroup (n + 1) ≃* stepDeckGroup n` between the step-kernel
   quotients `G_n = K_{n+2} / K_{n+1}` (`kernel_saturated_of` + `kernel_descends`).
3. Evaluating `K_{n+1}`-fixed sections along `G_n` gives a ring homomorphism
   `kerEval n : towerFixedRing (n + 2) (n + 1) R →+* (G_n → Closure)` that intertwines
   `pChartHom` with `deckStepHom` (`kerEval_pChart`), sends `relTrace` to the sum over `G_n`
   (`kerEval_relTrace`), and sends `H`-fixed sections to `H`-equivariant functions
   (`kerEval_galois`).
4. Every `H`-equivariant function `G_M → Closure` lands in `G_M → F` for the single
   number field `F` fixing `K_{M+2}` pointwise (`stepField_number`).
5. **Noetherian Stabilization (`kernel_ring_stabilizes`)**: the transported integral
   canonical step-kernel subrings `R_n ⊆ (G_M → 𝒪_F)` form an ascending chain of
   `ℤ`-submodules of the Noetherian `ℤ`-module `G_M → 𝒪_F`, hence stabilize:
   `∃ N₀ ≥ M, ∀ n ≥ N₀, R_n = R_{N₀}`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DescendedStepTrace
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open MonoidalCategory
open scoped CategoryTheory.MonObj Topology
noncomputable section

section OriginEvaluation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom]

/-- The zero section `Spec Closure ⟶ rationalSpace A (originBox A) (p ^ N)`. -/
def nilChart (N : ℕ) : ClosedBase ⟶ rationalSpace A (originBox A) (p ^ N) :=
  IsOpenImmersion.lift (rationalEnter A (originBox A) (p ^ N))
    (nilFour A (𝟙_ ClosedVariety)).left (by
      rintro _ ⟨w, rfl⟩
      apply (rational_member A (originBox A) (p ^ N) _).mpr
      intro i
      show rationalPower A (p ^ N) (rationalCoord A i ((nilFour A (𝟙_ ClosedVariety)).left w)) ∈
        (originBox A).val i
      rw [nil_coord, power_origin]
      exact originPoint_mem A)

@[reassoc] theorem nilChart_enter (N : ℕ) :
    nilChart A (p := p) N ≫ rationalEnter A (originBox A) (p ^ N) =
      (nilFour A (𝟙_ ClosedVariety)).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- `nilFour` is fixed by `[p]` on `A⁴`. -/
theorem nilFour_pow (m : ℕ) :
    (nilFour A (𝟙_ ClosedVariety)).left ≫ ((𝟙 (totalObject A)) ^ m).left =
      (nilFour A (𝟙_ ClosedVariety)).left := by
  apply source_ext A
  · rw [Category.assoc, show ((𝟙 (totalObject A)) ^ m).left ≫ totalBase A = totalBase A from
      ((𝟙 (totalObject A)) ^ m).w]
  · intro i
    rw [Category.assoc, power_coord, ← Category.assoc]
    have hcoord : (nilFour A (𝟙_ ClosedVariety)).left ≫ rationalCoord A i =
        (1 : rationalTest (𝟙_ ClosedVariety) ⟶ A).left := by
      have h : (sourceCoords A (𝟙_ ClosedVariety) (nilFour A (𝟙_ ClosedVariety)) i).toMul = 1 := by
        show (sourceCoords A (𝟙_ ClosedVariety) ((sourceCoords A (𝟙_ ClosedVariety)).symm 0) i).toMul = 1
        rw [Equiv.apply_symm_apply]; rfl
      exact congrArg (fun f : rationalTest (𝟙_ ClosedVariety) ⟶ A => f.left) h
    rw [hcoord]
    change ((1 : rationalTest (𝟙_ ClosedVariety) ⟶ A) ≫ (𝟙 A) ^ m).left =
      (1 : rationalTest (𝟙_ ClosedVariety) ⟶ A).left
    rw [MonObj.comp_pow, Category.comp_id, one_pow]

/-- `pChart` maps `nilChart (N + 1)` to `nilChart N`. -/
@[reassoc] theorem nilChart_pChart (N : ℕ) :
    nilChart A (p := p) (N + 1) ≫ pChart A (originBox A) N = nilChart A (p := p) N := by
  apply (cancel_mono (rationalEnter A (originBox A) (p ^ N))).mp
  rw [Category.assoc, pChart_enter, ← Category.assoc, nilChart_enter, nilChart_enter, nilFour_pow]

/-- `fieldChart g` intertwines `nilChart N` with `baseMotion g`. -/
@[reassoc] theorem nilChart_fieldChart (N : ℕ) (g : Galois) :
    baseMotion g ≫ nilChart A (p := p) N =
      nilChart A (p := p) N ≫ fieldChart A (originBox A) (p ^ N) g := by
  apply (cancel_mono (rationalEnter A (originBox A) (p ^ N))).mp
  rw [Category.assoc, Category.assoc, field_enter, ← Category.assoc (nilChart A (p := p) N),
    nilChart_enter]
  apply source_ext A
  · rw [Category.assoc, Category.assoc, source_motion_base]
    have hw : (nilFour A (𝟙_ ClosedVariety)).left ≫ totalBase A = 𝟙 ClosedBase :=
      (nilFour A (𝟙_ ClosedVariety)).w
    rw [hw, Category.comp_id, ← Category.assoc, hw, Category.id_comp]
  · intro i
    rw [Category.assoc, Category.assoc, source_motion_coord]
    have hcoord : (nilFour A (𝟙_ ClosedVariety)).left ≫ rationalCoord A i =
        (1 : rationalTest (𝟙_ ClosedVariety) ⟶ A).left := by
      have h : (sourceCoords A (𝟙_ ClosedVariety) (nilFour A (𝟙_ ClosedVariety)) i).toMul = 1 := by
        show (sourceCoords A (𝟙_ ClosedVariety) ((sourceCoords A (𝟙_ ClosedVariety)).symm 0) i).toMul = 1
        rw [Equiv.apply_symm_apply]; rfl
      exact congrArg (fun f : rationalTest (𝟙_ ClosedVariety) ⟶ A => f.left) h
    rw [hcoord]
    have h1 : (1 : rationalTest (𝟙_ ClosedVariety) ⟶ A).left =
        geometricPoint.hom ≫ (1 : 𝟙_ Variety ⟶ A).left := rfl
    rw [h1, ← Category.assoc, show baseMotion g ≫ geometricPoint.hom = geometricPoint.hom from
      (onSpec g).w]

/-- Evaluation at the zero point `0 ∈ [p^N]⁻¹(originBox A)`. -/
def evalZero (N : ℕ) : levelRing A (originBox A) (p := p) N →+* Closure :=
  ((nilChart A (p := p) N).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom).hom

/-- Evaluation at `0` commutes with `[p]^*`. -/
theorem evalZero_pChart (N : ℕ) (x : levelRing A (originBox A) (p := p) N) :
    evalZero A (p := p) (N + 1) (pChartHom A (originBox A) N x) = evalZero A (p := p) N x := by
  unfold evalZero pChartHom
  change ((pChart A (originBox A) N).appTop ≫ (nilChart A (p := p) (N + 1)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom).hom x = _
  rw [← Category.assoc, ← Scheme.Hom.comp_appTop, nilChart_pChart]

/-- Evaluation at `0` is `Galois`-equivariant for `fieldChart g`. -/
theorem evalZero_fieldChart (N : ℕ) (g : Galois) (x : levelRing A (originBox A) (p := p) N) :
    evalZero A (p := p) N ((fieldChart A (originBox A) (p ^ N) g).appTop.hom x) =
      g (evalZero A (p := p) N x) := by
  unfold evalZero
  have h1 : (fieldChart A (originBox A) (p ^ N) g).appTop ≫ (nilChart A (p := p) N).appTop =
      (nilChart A (p := p) N).appTop ≫ (baseMotion g).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, nilChart_fieldChart]
  have hnat : (baseMotion g).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom ≫
        CommRingCat.ofHom g.toRingEquiv.toRingHom := by
    change (Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom = _
    exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.toRingEquiv.toRingHom)
  have hcomp : ((fieldChart A (originBox A) (p ^ N) g).appTop ≫ (nilChart A (p := p) N).appTop) ≫
      (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom =
      ((nilChart A (p := p) N).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom) ≫
        CommRingCat.ofHom g.toRingEquiv.toRingHom := by
    rw [h1, Category.assoc, hnat, ← Category.assoc]
  exact congrArg (fun φ => φ.hom x) hcomp

/-- `fieldChart g` commutes with `pChart N`. -/
@[reassoc] theorem fieldChart_pChart (N : ℕ) (g : Galois) :
    fieldChart A (originBox A) (p ^ (N + 1)) g ≫ pChart A (originBox A) N =
      pChart A (originBox A) N ≫ fieldChart A (originBox A) (p ^ N) g := by
  apply (cancel_mono (rationalEnter A (originBox A) (p ^ N))).mp
  rw [Category.assoc, Category.assoc, field_enter, pChart_enter,
    ← Category.assoc (fieldChart A (originBox A) (p ^ (N + 1)) g), field_enter,
    ← Category.assoc (pChart A (originBox A) N), pChart_enter]
  apply source_ext A
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      source_motion_base,
      show ((𝟙 (totalObject A)) ^ p).left ≫ totalBase A = totalBase A from ((𝟙 (totalObject A)) ^ p).w,
      source_motion_base, ← Category.assoc (((𝟙 (totalObject A)) ^ p).left),
      show ((𝟙 (totalObject A)) ^ p).left ≫ totalBase A = totalBase A from ((𝟙 (totalObject A)) ^ p).w]
  · intro i
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      source_motion_coord, power_coord, ← Category.assoc (sourceMotion A g), source_motion_coord]

end OriginEvaluation

section DeckStepIso
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup

/-- The step-kernel deck quotient `G_n := K_{n+2} / K_{n+1}` as a multiplicative group. -/
abbrev stepDeckGroup (n : ℕ) :=
  levelSubgroup A d.basis (HG) (n + 2) (n + 2) ⧸
    (levelSubgroup A d.basis (HG) (n + 2) (n + 1)).subgroupOf
      (levelSubgroup A d.basis (HG) (n + 2) (n + 2))

instance stepDeckGroup_finite (n : ℕ) : Finite (stepDeckGroup A d L n) := by
  have : Finite (orbitKernel A d.basis (HG) (n + 2)) := kernel_finite A d.basis (HG) (n + 2)
  have : Finite (deckGroup A d.basis (HG) (n + 2)) := inferInstance
  infer_instance

/-- The canonical group homomorphism `deckStepHom n : G_{n+1} →* G_n` induced by `deckP`. -/
def deckStepHom (n : ℕ) : stepDeckGroup A d L (n + 1) →* stepDeckGroup A d L n :=
  QuotientGroup.map
    ((levelSubgroup A d.basis (HG) (n + 3) (n + 2)).subgroupOf
      (levelSubgroup A d.basis (HG) (n + 3) (n + 3)))
    ((levelSubgroup A d.basis (HG) (n + 2) (n + 1)).subgroupOf
      (levelSubgroup A d.basis (HG) (n + 2) (n + 2)))
    { toFun := fun k => ⟨deckP A d.basis (HG) (n + 2) k.1,
        deckP_level A d.basis (HG) (n + 2) (n + 2) k.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
    (fun _ hk => deckP_level A d.basis (HG) (n + 2) (n + 1) hk)

theorem deckStepHom_mk (n : ℕ) (k : levelSubgroup A d.basis (HG) (n + 3) (n + 3)) :
    deckStepHom A d L n (QuotientGroup.mk k) =
      QuotientGroup.mk ⟨deckP A d.basis (HG) (n + 2) k.1,
        deckP_level A d.basis (HG) (n + 2) (n + 2) k.2⟩ := rfl

/-- `deckStepHom n` is always surjective (since `mulP : K_{n+3} → K_{n+2}` is surjective). -/
theorem deckStepHom_surjective (n : ℕ) : Function.Surjective (deckStepHom A d L n) := by
  intro q
  refine Quotient.inductionOn' q fun k => ?_
  have hmem : k.1.toAdd.val ∈ (orbitKernel A d.basis (HG) (n + 3)).map (mulP (p := p) A) := by
    rw [kernel_descends]; exact k.1.toAdd.property
  obtain ⟨y, hy, hyk⟩ := hmem
  let yk : deckGroup A d.basis (HG) (n + 3) := Multiplicative.ofAdd ⟨y, hy⟩
  refine ⟨QuotientGroup.mk ⟨yk, hy⟩, ?_⟩
  rw [deckStepHom_mk]
  congr 1
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change p • y = k.1.toAdd.val
  simpa [mulP_apply, pow_one] using hyk

/-- Beyond the stable depth `M`, `deckStepHom n : G_{n+1} →* G_n` is bijective
(`kernel_saturated_of`). -/
theorem deckStepHom_bijective (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ M : ℕ, ∀ n ≥ M, Function.Bijective (deckStepHom A d L n) := by
  obtain ⟨M, hsat⟩ := kernel_saturated_of A d L.fixingSubgroup eq
  refine ⟨M, fun n hn => ⟨?_, deckStepHom_surjective A d L n⟩⟩
  rw [injective_iff_map_eq_one]
  intro q
  refine Quotient.inductionOn' q fun k hq => ?_
  rw [deckStepHom_mk, QuotientGroup.eq_one_iff] at hq
  rw [QuotientGroup.eq_one_iff]
  exact hsat n hn k.1.toAdd.val k.1.toAdd.property hq

/-- The `HG`-conjugation automorphism on `stepDeckGroup n`. -/
def deckConjOnStep (n : ℕ) (g : HG) : stepDeckGroup A d L n →* stepDeckGroup A d L n :=
  QuotientGroup.map
    ((levelSubgroup A d.basis (HG) (n + 2) (n + 1)).subgroupOf
      (levelSubgroup A d.basis (HG) (n + 2) (n + 2)))
    ((levelSubgroup A d.basis (HG) (n + 2) (n + 1)).subgroupOf
      (levelSubgroup A d.basis (HG) (n + 2) (n + 2)))
    { toFun := fun k => ⟨deckConj A d L (n + 2) g k.1,
        deckConj_mem_levelSubgroup A d L (n + 2) (n + 2) g k.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
    (fun _ hk => deckConj_mem_levelSubgroup A d L (n + 2) (n + 1) g hk)

theorem deckConjOnStep_mk (n : ℕ) (g : HG) (k : levelSubgroup A d.basis (HG) (n + 2) (n + 2)) :
    deckConjOnStep A d L n g (QuotientGroup.mk k) =
      QuotientGroup.mk ⟨deckConj A d L (n + 2) g k.1,
        deckConj_mem_levelSubgroup A d L (n + 2) (n + 2) g k.2⟩ := rfl

/-- `deckStepHom n` is `HG`-equivariant. -/
theorem deckStepHom_conj (n : ℕ) (g : HG) (q : stepDeckGroup A d L (n + 1)) :
    deckStepHom A d L n (deckConjOnStep A d L (n + 1) g q) =
      deckConjOnStep A d L n g (deckStepHom A d L n q) := by
  refine Quotient.inductionOn' q fun k => ?_
  rw [deckConjOnStep_mk, deckStepHom_mk, deckStepHom_mk, deckConjOnStep_mk]
  congr 1
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change p • diagonalAction A g.val k.1.toAdd.val = diagonalAction A g.val (p • k.1.toAdd.val)
  funext i
  exact (map_nsmul (action A g.val) p (k.1.toAdd.val i)).symm

/-- Iterated step-kernel homomorphism `G_{M + k} →* G_M`. -/
def iterDeckHom (M : ℕ) : ∀ k : ℕ, stepDeckGroup A d L (M + k) →* stepDeckGroup A d L M
  | 0 => MonoidHom.id _
  | k + 1 => (iterDeckHom M k).comp (deckStepHom A d L (M + k))

theorem iterDeckHom_succ (M k : ℕ) (q : stepDeckGroup A d L (M + k + 1)) :
    iterDeckHom A d L M (k + 1) q = iterDeckHom A d L M k (deckStepHom A d L (M + k) q) := rfl

theorem iterDeckHom_conj (M : ℕ) (k : ℕ) (g : HG) (q : stepDeckGroup A d L (M + k)) :
    iterDeckHom A d L M k (deckConjOnStep A d L (M + k) g q) =
      deckConjOnStep A d L M g (iterDeckHom A d L M k q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterDeckHom A d L M k (deckStepHom A d L (M + k)
      (deckConjOnStep A d L ((M + k) + 1) g q)) = _
    rw [deckStepHom_conj, ih]
    rfl

theorem iterDeckHom_bijective (M : ℕ)
    (hbij : ∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) (k : ℕ) :
    Function.Bijective (iterDeckHom A d L M k) := by
  induction k with
  | zero => exact Function.bijective_id
  | succ k ih =>
    have hstep := hbij (M + k) (Nat.le_add_right M k)
    refine ⟨fun a b hab => hstep.1 (ih.1 hab), fun y => ?_⟩
    obtain ⟨z, rfl⟩ := ih.2 y
    obtain ⟨x, rfl⟩ := hstep.2 z
    exact ⟨x, rfl⟩

end DeckStepIso

section KernelEvaluation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup

attribute [local instance] levelAction

/-- Evaluation of a `K_{n+1}`-fixed section of `levelRing (n+2)` on the step-kernel
quotient `G_n = K_{n+2}/K_{n+1}`: `q = [k] ↦ evalZero (k • x)`. -/
def kerEvalFun (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : ∀ t ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), t • x = x) :
    stepDeckGroup A d L n → Closure :=
  Quotient.lift (fun k : levelSubgroup A d.basis (HG) (n + 2) (n + 2) =>
    evalZero A (p := p) (n + 2) (k.1 • x)) fun a b hab => by
    have hrel : a⁻¹ * b ∈ (levelSubgroup A d.basis (HG) (n + 2) (n + 1)).subgroupOf
        (levelSubgroup A d.basis (HG) (n + 2) (n + 2)) :=
      (QuotientGroup.leftRel_apply).mp hab
    have hmul : b.1 • x = a.1 • x := by
      have : b.1 = a.1 * (a⁻¹ * b).1 := by simp
      rw [this, mul_smul, hx (a⁻¹ * b).1 hrel]
    rw [hmul]

theorem kerEvalFun_mk (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : ∀ t ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), t • x = x)
    (k : levelSubgroup A d.basis (HG) (n + 2) (n + 2)) :
    kerEvalFun A d L n x hx (QuotientGroup.mk k) = evalZero A (p := p) (n + 2) (k.1 • x) := rfl

/-- Ring homomorphism form of `kerEvalFun` on `towerFixedRing (n + 2) (n + 1) R`. -/
def kerEval (n : ℕ) (R : Subring (levelRing A (originBox A) (p := p) (n + 2))) :
    towerFixedRing A (originBox A) d.basis (HG) (n + 2) (n + 1) R →+*
      (stepDeckGroup A d L n → Closure) where
  toFun x := kerEvalFun A d L n x.1 x.2.2
  map_one' := by
    funext q
    refine Quotient.inductionOn' q fun k => ?_
    rw [kerEvalFun_mk]
    change evalZero A (p := p) (n + 2) (k.1 • (1 : levelRing A (originBox A) (p := p) (n + 2))) = 1
    rw [smul_one, map_one]
  map_mul' x y := by
    funext q
    refine Quotient.inductionOn' q fun k => ?_
    rw [kerEvalFun_mk]
    change evalZero A (p := p) (n + 2) (k.1 • (x.1 * y.1)) =
      evalZero A (p := p) (n + 2) (k.1 • x.1) * evalZero A (p := p) (n + 2) (k.1 • y.1)
    rw [smul_mul', map_mul]
  map_zero' := by
    funext q
    refine Quotient.inductionOn' q fun k => ?_
    rw [kerEvalFun_mk]
    change evalZero A (p := p) (n + 2) (k.1 • (0 : levelRing A (originBox A) (p := p) (n + 2))) = 0
    rw [smul_zero, map_zero]
  map_add' x y := by
    funext q
    refine Quotient.inductionOn' q fun k => ?_
    rw [kerEvalFun_mk]
    change evalZero A (p := p) (n + 2) (k.1 • (x.1 + y.1)) =
      evalZero A (p := p) (n + 2) (k.1 • x.1) + evalZero A (p := p) (n + 2) (k.1 • y.1)
    rw [smul_add, map_add]

/-- **`[p]^*` intertwines `kerEval` with `deckStepHom`.** -/
theorem kerEval_pChart (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : ∀ t ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), t • x = x)
    (q : stepDeckGroup A d L (n + 1)) :
    kerEvalFun A d L (n + 1) (pChartHom A (originBox A) (n + 2) x)
      (pChartHom_fixed A d (HG) (originBox A) (n + 2) (n + 1) hx) q =
      kerEvalFun A d L n x hx (deckStepHom A d L n q) := by
  refine Quotient.inductionOn' q fun k => ?_
  rw [deckStepHom_mk, kerEvalFun_mk, kerEvalFun_mk,
    ← pChartHom_smul A d (HG) (originBox A) (n + 2) k.1 x, evalZero_pChart]

/-- **The sum of `kerEval` over `G_n` equals `evalZero (relTrace x)`.** -/
theorem kerEval_relTrace (n : ℕ) [Fintype (stepDeckGroup A d L n)]
    (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : ∀ t ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), t • x = x) :
    ∑ q : stepDeckGroup A d L n, kerEvalFun A d L n x hx q =
      evalZero A (p := p) (n + 2)
        (relTrace (levelSubgroup_mono A d.basis (HG) (n + 2) (Nat.le_succ (n + 1))) x hx) := by
  rw [relTrace_eq, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Quotient.inductionOn' q fun k => ?_
  rfl

/-- **Galois equivariance of `kerEval` on `HG`-fixed sections.** -/
theorem kerEval_galois (n : ℕ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : ∀ t ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), t • x = x)
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x)
    (g : HG) (q : stepDeckGroup A d L n) :
    kerEvalFun A d L n x hx (deckConjOnStep A d L n g q) =
      g.val (kerEvalFun A d L n x hx q) := by
  refine Quotient.inductionOn' q fun k => ?_
  rw [deckConjOnStep_mk, kerEvalFun_mk, kerEvalFun_mk, ← evalZero_fieldChart]
  congr 1
  have hc := congrArg (fun u => u.appTop.hom x)
    (chart_conjugacy A d L (n + 2) (originBox A) g k.1.toAdd)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hc
  change (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom
      ((chartDeck A d L (n + 2) (originBox A) k.1.toAdd).appTop.hom x) =
    (chartDeck A d L (n + 2) (originBox A) (shiftConjugate A d (HG) (n + 2) g k.1.toAdd)).appTop.hom
      ((fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x) at hc
  rw [hH g] at hc
  exact hc.symm

end KernelEvaluation

section KernelRingStabilization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup

attribute [local instance] levelAction

/-- The subgroup of `HG` fixing every point of `K_{M+2}` pointwise. -/
def stepFixSubgroup (M : ℕ) : Subgroup Galois where
  carrier := {g : Galois | g ∈ HG ∧ ∀ k ∈ orbitKernel A d.basis (HG) (M + 2),
    diagonalAction A g k = k}
  mul_mem' := by
    rintro a b ⟨haH, ha⟩ ⟨hbH, hb⟩
    refine ⟨L.fixingSubgroup.mul_mem haH hbH, fun k hk => ?_⟩
    funext i
    have hm := congrArg (fun f : Points A →+ Points A => f (k i)) ((action A).map_mul a b)
    change action A (a * b) (k i) = k i
    rw [hm]
    change action A a (diagonalAction A b k i) = k i
    rw [hb k hk]
    exact congrFun (ha k hk) i
  one_mem' := ⟨L.fixingSubgroup.one_mem, fun k _ => by
    funext i
    exact congrArg (fun f : Points A →+ Points A => f (k i)) (action A).map_one⟩
  inv_mem' := by
    rintro a ⟨haH, ha⟩
    refine ⟨L.fixingSubgroup.inv_mem haH, fun k hk => ?_⟩
    funext i
    have h1 := congrFun (ha k hk) i
    have hm := congrArg (fun f : Points A →+ Points A => f (k i)) ((action A).map_mul a⁻¹ a)
    rw [inv_mul_cancel, map_one] at hm
    change action A a⁻¹ (k i) = k i
    conv_lhs => rw [← h1]
    exact hm.symm

/-- When `L.fixingSubgroup = principalFrame A d.basis`, `stepFixSubgroup M` is open in `Galois`. -/
theorem stepFixSubgroup_open (eq : L.fixingSubgroup = principalFrame A d.basis) (M : ℕ) :
    IsOpen (stepFixSubgroup A d L M : Set Galois) := by
  have hHopen : IsOpen (HG : Set Galois) := by
    rw [eq]; exact principal_open A d.basis
  have hKfin : Finite (orbitKernel A d.basis (HG) (M + 2)) := kernel_finite A d.basis (HG) (M + 2)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have h1 : ∀ᶠ g in 𝓝 (1 : Galois), g ∈ HG := hHopen.mem_nhds L.fixingSubgroup.one_mem
  have h2 : ∀ᶠ g in 𝓝 (1 : Galois), ∀ k : orbitKernel A d.basis (HG) (M + 2),
      ∀ i : Index, action A g (k.1 i) = k.1 i := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro i
    have := point_orbit A 1 (k.1 i)
    simpa [map_one] using this
  filter_upwards [h1, h2] with g hg1 hg2
  exact ⟨hg1, fun k hk => funext fun i => hg2 ⟨k, hk⟩ i⟩

/-- The finite number field `F_M := fixedField (stepFixSubgroup M)` splitting `G_M`. -/
abbrev stepField (M : ℕ) : IntermediateField ℚ Closure :=
  fixedField (stepFixSubgroup A d L M)

theorem stepField_number (eq : L.fixingSubgroup = principalFrame A d.basis) (M : ℕ) :
    NumberField (stepField A d L M) := by
  have := (field_degree (stepFixSubgroup_open A d L eq M)).1
  exact NumberField.of_module_finite ℚ _

/-- Every `HG`-equivariant function `f : G_M → Closure` takes values in `stepField M`. -/
theorem equivariant_mem_stepField (M : ℕ) (f : stepDeckGroup A d L M → Closure)
    (heq : ∀ g : HG, ∀ q, f (deckConjOnStep A d L M g q) = g.val (f q))
    (q : stepDeckGroup A d L M) : f q ∈ stepField A d L M := by
  intro ⟨g, hgH, hgK⟩
  have hfix : deckConjOnStep A d L M ⟨g, hgH⟩ q = q := by
    refine Quotient.inductionOn' q fun k => ?_
    rw [deckConjOnStep_mk]
    congr 1
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact hgK k.1.toAdd.val k.1.toAdd.property
  have h := heq ⟨g, hgH⟩ q
  rw [hfix] at h
  exact h.symm

/-- The canonical transported integral step-kernel submodule at depth `M + k`
inside `G_M → 𝒪_{F_M}`: functions arising as `kerEval` of `HG`-fixed elements of
`canFixed (M + k + 2) (M + k + 1)` whose values on `G_{M+k}` are integral over `ℤ`. -/
def integralKernelSubmodule (M : ℕ) (k : ℕ) :
    Submodule ℤ (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) where
  carrier :=
    {φ | ∃ (x : levelRing A (originBox A) (p := p) (M + k + 2))
      (hx : x ∈ canFixed A d L (M + k + 2) (M + k + 1)),
      (∀ g : HG, (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x = x) ∧
      ∀ q : stepDeckGroup A d L (M + k),
        ((φ (iterDeckHom A d L M k q)).1 : Closure) =
          kerEvalFun A d L (M + k) x (fun t ht => hx.2 t ht) q}
  zero_mem' := by
    refine ⟨0, (canFixed A d L (M + k + 2) (M + k + 1)).zero_mem, fun g => map_zero _, fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    rw [kerEvalFun_mk]
    change (0 : Closure) = evalZero A (p := p) (M + k + 2) (t.1 • 0)
    rw [smul_zero, map_zero]
  add_mem' := by
    rintro φ₁ φ₂ ⟨x₁, hx₁, hH₁, h₁⟩ ⟨x₂, hx₂, hH₂, h₂⟩
    refine ⟨x₁ + x₂, (canFixed A d L (M + k + 2) (M + k + 1)).add_mem hx₁ hx₂,
      fun g => by rw [map_add, hH₁ g, hH₂ g], fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    have e₁ := h₁ (QuotientGroup.mk t)
    have e₂ := h₂ (QuotientGroup.mk t)
    rw [kerEvalFun_mk] at e₁ e₂ ⊢
    change ((φ₁ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) +
      ((φ₂ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) = _
    rw [e₁, e₂, smul_add, map_add]
  smul_mem' := by
    rintro c φ ⟨x, hx, hH, hφ⟩
    refine ⟨c • x, (canFixed A d L (M + k + 2) (M + k + 1)).zsmul_mem hx c,
      fun g => by rw [map_zsmul, hH g], fun q => ?_⟩
    refine Quotient.inductionOn' q fun t => ?_
    have e := hφ (QuotientGroup.mk t)
    rw [kerEvalFun_mk] at e ⊢
    change c • ((φ (iterDeckHom A d L M k (QuotientGroup.mk t))).1 : Closure) =
      evalZero A (p := p) (M + k + 2) (t.1 • (c • x))
    rw [e, smul_comm, map_zsmul]

/-- **Monotonicity**: `[p]^*` (`pChartHom`) maps `integralKernelSubmodule M k` into
`integralKernelSubmodule M (k + 1)`. -/
theorem integralKernelSubmodule_mono (M : ℕ) (k : ℕ) :
    integralKernelSubmodule A d L M k ≤ integralKernelSubmodule A d L M (k + 1) := by
  rintro φ ⟨x, hx, hH, hφ⟩
  refine ⟨pChartHom A (originBox A) (M + k + 2) x, pChart_canFixed A d L (M + k + 2) (M + k + 1) hx,
    fun g => ?_, fun q => ?_⟩
  · unfold pChartHom
    have hc : (pChart A (originBox A) (M + k + 2)).appTop ≫
        (fieldChart A (originBox A) (p ^ (M + k + 3)) g.val).appTop =
        (fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop ≫
          (pChart A (originBox A) (M + k + 2)).appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, fieldChart_pChart]
    have hpx := congrArg (fun u => u.hom x) hc
    change (fieldChart A (originBox A) (p ^ (M + k + 3)) g.val).appTop.hom
        ((pChart A (originBox A) (M + k + 2)).appTop.hom x) =
      (pChart A (originBox A) (M + k + 2)).appTop.hom
        ((fieldChart A (originBox A) (p ^ (M + k + 2)) g.val).appTop.hom x) at hpx
    change (fieldChart A (originBox A) (p ^ (M + k + 3)) g.val).appTop.hom
        ((pChart A (originBox A) (M + k + 2)).appTop.hom x) = _
    rw [hpx, hH g]
  · change ((φ (iterDeckHom A d L M k (deckStepHom A d L (M + k) q))).1 : Closure) =
      kerEvalFun A d L (M + k + 1) (pChartHom A (originBox A) (M + k + 2) x) _ q
    rw [hφ (deckStepHom A d L (M + k) q), ← kerEval_pChart]

/-- **Raynaud–Faltings Stabilization of the Canonical Step-Kernel Rings.**
Beyond the stable depth `M`, the ascending chain of integral canonical step-kernel
submodules `R_k ⊆ (G_M → 𝒪_{F_M})` stabilizes: `∃ k₀, ∀ k ≥ k₀, R_k = R_{k₀}`. -/
theorem kernel_ring_stabilizes (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ (M : ℕ), (∀ n ≥ M, Function.Bijective (deckStepHom A d L n)) ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀,
        integralKernelSubmodule A d L M k = integralKernelSubmodule A d L M k₀ := by
  obtain ⟨M, hbij⟩ := deckStepHom_bijective A d L eq
  have : NumberField (stepField A d L M) := stepField_number A d L eq M
  have : Finite (stepDeckGroup A d L M) := stepDeckGroup_finite A d L M
  have : Module.Finite ℤ (NumberField.RingOfIntegers (stepField A d L M)) := inferInstance
  have : IsNoetherian ℤ (NumberField.RingOfIntegers (stepField A d L M)) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have : IsNoetherian ℤ (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) :=
    isNoetherian_pi
  let chain : ℕ →o Submodule ℤ
      (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) :=
    ⟨integralKernelSubmodule A d L M,
      monotone_nat_of_le_succ (integralKernelSubmodule_mono A d L M)⟩
  obtain ⟨k₀, hk₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  exact ⟨M, hbij, k₀, fun k hk => (hk₀ k hk).symm⟩

end KernelRingStabilization

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
