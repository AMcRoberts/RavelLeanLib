/- Ravel Project, various models
Point separation and finiteness for the integral canonical step-kernel rings.

1. `deckPoint N k = k · 0` is a Closure-point of the level-`N` chart, and distinct deck
   elements give distinct points (`deckPoint_injective`, read off from `sourceCoords`).
   Since the chart is affine, distinct points are separated by chart functions
   (`evalZero_deck_sep`).
2. `orbit_separating`: a norm over a finite subgroup `T` turns pointwise separation into
   a `T`-fixed function that is `0` at `a` and `1` at `b` whenever `a⁻¹ b ∉ T`.
3. `invariant_sep` (Galois descent via `trace_span` + `source_fixed_span`): if all
   `HG`-invariant `T`-fixed functions agree at `a` and `b`, so do all `T`-fixed ones.
4. Consequences for `G_n = K_{n+2}/K_{n+1}`: `intCanFixed (n+2) (n+1)` separates the points
   of `G_n` by `HG`-invariant elements, and for `q ≠ 1` some `HG`-invariant element vanishes
   at `1` but not at `q`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalFull
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

section OrbitSeparating
variable {G R K : Type*} [Group G] [CommRing R] [Field K] [MulSemiringAction G R]

theorem smul_prod_univ {J : Type*} [Fintype J] (g : G) (f : J → R) :
    g • ∏ i, f i = ∏ i, g • f i :=
  map_prod (MulSemiringAction.toRingHom G R g) f Finset.univ

/-- **Norm separation of orbits.** If evaluations at translates separate the elements of `G`,
then for `a⁻¹ b ∉ T` some `T`-fixed element is `0` at `a` and `1` at `b`. -/
theorem orbit_separating (T : Subgroup G) [Finite T] (ev : R →+* K) (c : K →+* R)
    (hc : ∀ (g : G) (a : K), ev (g • c a) = a)
    (hsep : ∀ g h : G, g ≠ h → ∃ x : R, ev (g • x) ≠ ev (h • x))
    {a b : G} (hab : a⁻¹ * b ∉ T) :
    ∃ y : R, (∀ t ∈ T, t • y = y) ∧ ev (a • y) = 0 ∧ ev (b • y) = 1 := by
  classical
  let := Fintype.ofFinite T
  have hne : ∀ t : T, a ≠ b * t := fun t h => hab (by
    rw [h, mul_inv_rev, inv_mul_cancel_right]; exact T.inv_mem t.2)
  choose z hz using fun t : T => hsep a (b * t) (hne t)
  let w : T → R := fun t =>
    (z t - c (ev (a • z t))) * c ((ev ((b * t) • z t) - ev (a • z t))⁻¹)
  have hw0 : ∀ t : T, ev (a • w t) = 0 := by
    intro t
    simp only [w, smul_mul', smul_sub, map_mul, map_sub, hc, sub_self, zero_mul]
  have hw1 : ∀ t : T, ev ((b * t) • w t) = 1 := by
    intro t
    simp only [w, smul_mul', smul_sub, map_mul, map_sub, hc]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm (hz t)))
  let f : R := 1 - ∏ t : T, (1 - w t)
  have hf0 : ev (a • f) = 0 := by
    simp only [f, smul_sub, smul_one, smul_prod_univ, map_sub, map_one, map_prod, hw0,
      sub_zero, Finset.prod_const_one, sub_self]
  have hf1 : ∀ s : T, ev ((b * s) • f) = 1 := by
    intro s
    simp only [f, smul_sub, smul_one, smul_prod_univ, map_sub, map_one, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hw1, sub_self]), sub_zero]
  refine ⟨∏ s : T, (s : G) • f, fun t ht => ?_, ?_, ?_⟩
  · rw [smul_prod_univ]
    simp_rw [smul_smul]
    exact Fintype.prod_equiv (Equiv.mulLeft ⟨t, ht⟩) _ _ (fun s => rfl)
  · rw [smul_prod_univ, map_prod]
    simp_rw [smul_smul]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa using hf0)
  · rw [smul_prod_univ, map_prod]
    simp_rw [smul_smul]
    exact Finset.prod_eq_one fun s _ => hf1 s

end OrbitSeparating

section DeckPoints
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

/-- The Closure-point `k · 0` of the level-`N` chart. -/
def deckPoint (N : ℕ) (k : deckGroup A d.basis (HG) N) :
    ClosedBase ⟶ rationalSpace A (originBox A) (p ^ N) :=
  nilChart A (p := p) N ≫ chartDeck A d L N (originBox A) k.toAdd

theorem evalZero_smul (N : ℕ) (k : deckGroup A d.basis (HG) N)
    (x : levelRing A (originBox A) (p := p) N) :
    evalZero A (p := p) N (k • x) =
      ((deckPoint A d L N k).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom).hom x := by
  unfold evalZero deckPoint
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem deckPoint_enter (N : ℕ) (k : deckGroup A d.basis (HG) N) :
    deckPoint A d L N k ≫ rationalEnter A (originBox A) (p ^ N) =
      (nilFour A (𝟙_ ClosedVariety)).left ≫ totalMove A d.basis (HG) N k.toAdd := by
  rw [deckPoint, Category.assoc, translate_enter, ← Category.assoc, nilChart_enter]

/-- **Distinct deck elements give distinct points `k · 0`.** -/
theorem deckPoint_injective (N : ℕ) : Function.Injective (deckPoint A d L N) := by
  intro a b h
  have e := congrArg (· ≫ rationalEnter A (originBox A) (p ^ N)) h
  simp only [deckPoint_enter] at e
  have e' : nilFour A (𝟙_ ClosedVariety) ≫ shiftOver A d (HG) N a.toAdd =
      nilFour A (𝟙_ ClosedVariety) ≫ shiftOver A d (HG) N b.toAdd := Over.OverMorphism.ext e
  have r := congrArg (sourceCoords A (𝟙_ ClosedVariety)) e'
  rw [read_shift, read_shift, add_right_inj] at r
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext i
  have ri := congrArg (fun z => (Additive.toMul z).left) (congrFun r i)
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact ri

theorem evalZero_deck_sep (N : ℕ) {a b : deckGroup A d.basis (HG) N} (h : a ≠ b) :
    ∃ x : levelRing A (originBox A) (p := p) N,
      evalZero A (p := p) N (a • x) ≠ evalZero A (p := p) N (b • x) := by
  by_contra hc
  push Not at hc
  apply h
  apply deckPoint_injective A d L N
  have : IsAffine (rationalSpace A (originBox A) (p ^ N)) :=
    upstairs_affine (p := p) A d N (extendBox A (originBox A))
  apply ext_of_isAffine
  have e : (deckPoint A d L N a).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom =
      (deckPoint A d L N b).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom := by
    ext x
    rw [← evalZero_smul, ← evalZero_smul]
    exact hc x
  exact (cancel_mono _).mp e

omit [Fact p.Prime] in
theorem evalZero_coeffMap (N : ℕ) (c : Closure) :
    evalZero A (p := p) N (coeffMap A (originBox A) (p ^ N) c) = c := by
  have hw : nilChart A (p := p) N ≫ rationalBase A (originBox A) (p ^ N) = 𝟙 _ := by
    rw [rationalBase, ← Category.assoc, nilChart_enter]
    exact (nilFour A (𝟙_ ClosedVariety)).w
  unfold evalZero coeffMap
  change (((Scheme.ΓSpecIso (CommRingCat.of Closure)).inv ≫
      (nilChart A (p := p) N ≫ rationalBase A (originBox A) (p ^ N)).appTop) ≫
      (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom).hom c = c
  rw [hw, Scheme.Hom.id_appTop, Category.comp_id, Iso.inv_hom_id]
  rfl

theorem smul_coeffMap (N : ℕ) (k : deckGroup A d.basis (HG) N) (c : Closure) :
    k • coeffMap A (originBox A) (p ^ N) c = coeffMap A (originBox A) (p ^ N) c :=
  deck_coeff A d L N (originBox A) k c

theorem evalZero_smul_coeffMap (N : ℕ) (k : deckGroup A d.basis (HG) N) (c : Closure) :
    evalZero A (p := p) N (k • coeffMap A (originBox A) (p ^ N) c) = c := by
  rw [smul_coeffMap, evalZero_coeffMap]

/-- **Galois descent of point separation.** If all `HG`-invariant `K_m`-fixed chart functions
agree at `a · 0` and `b · 0`, then so do all `K_m`-fixed chart functions. -/
theorem invariant_sep (N m : ℕ) (a b : deckGroup A d.basis (HG) N)
    (h : ∀ r : levelRing A (originBox A) (p := p) N,
      (∀ t ∈ levelSubgroup A d.basis (HG) N m, t • r = r) →
      (∀ g : HG, (fieldChart A (originBox A) (p ^ N) g.val).appTop.hom r = r) →
        evalZero A (p := p) N (a • r) = evalZero A (p := p) N (b • r))
    (y : levelRing A (originBox A) (p := p) N)
    (hy : ∀ t ∈ levelSubgroup A d.basis (HG) N m, t • y = y) :
    evalZero A (p := p) N (a • y) = evalZero A (p := p) N (b • y) := by
  let B := levelRing A (originBox A) (p := p) N
  let T := levelSubgroup A d.basis (HG) N m
  let := (coeffMap A (originBox A) (p ^ N)).toAlgebra
  let := fieldOnRing A L (originBox A) (p ^ N)
  have : Finite T := inferInstance
  have conj : ∀ g : HG, ∃ e : T ≃ T, ∀ k : T, ∀ x : B, g • k • x = e k • g • x := by
    intro g
    refine ⟨⟨fun k => ⟨deckConj A d L N g k.1, deckConj_mem_levelSubgroup A d L N m g k.2⟩,
      fun k => ⟨deckConj A d L N g⁻¹ k.1, deckConj_mem_levelSubgroup A d L N m g⁻¹ k.2⟩,
      fun k => Subtype.ext (by simpa using deckConj_inv_cancel A d L N g⁻¹ k.1),
      fun k => Subtype.ext (deckConj_inv_cancel A d L N g k.1)⟩, fun k x => ?_⟩
    have hc := congrArg (fun u => u.appTop.hom x)
      (chart_conjugacy A d L N (originBox A) g k.1.toAdd)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hc
    exact hc
  have sc : ∀ k : T, ∀ c : Closure, k • algebraMap Closure B c = algebraMap Closure B c :=
    fun k c => deck_coeff A d L N (originBox A) k.1 c
  have sp := trace_span L B T conj sc (source_fixed_span A d L N (originBox A))
  let := (deckCoeff B T sc).toAlgebra
  let := onInvariants L B T conj
  have key : ∀ z : FixedPoints.subring B T,
      evalZero A (p := p) N (a • z.1) = evalZero A (p := p) N (b • z.1) := by
    intro z
    have hz : z ∈ Submodule.span Closure (invRing L (FixedPoints.subring B T) :
        Set (FixedPoints.subring B T)) := by rw [sp]; trivial
    induction hz using Submodule.span_induction with
    | mem x hx =>
      exact h x.1 (fun t ht => x.2 ⟨t, ht⟩) (fun g => congrArg Subtype.val (hx g))
    | zero =>
      change evalZero A (p := p) N (a • (0 : B)) = evalZero A (p := p) N (b • (0 : B))
      rw [smul_zero, smul_zero]
    | add x y _ _ hx hy =>
      change evalZero A (p := p) N (a • (x.1 + y.1)) = evalZero A (p := p) N (b • (x.1 + y.1))
      rw [smul_add, smul_add, map_add, map_add, hx, hy]
    | smul c x _ hx =>
      change evalZero A (p := p) N (a • (coeffMap A (originBox A) (p ^ N) c * x.1)) =
        evalZero A (p := p) N (b • (coeffMap A (originBox A) (p ^ N) c * x.1))
      rw [smul_mul', smul_mul', map_mul, map_mul, evalZero_smul_coeffMap,
        evalZero_smul_coeffMap, hx]
  exact key ⟨y, fun t => hy t.1 t.2⟩

/-- **`HG`-invariant `K_m`-fixed functions separate `K_m`-cosets.** -/
theorem invariant_separating (N m : ℕ) {a b : deckGroup A d.basis (HG) N}
    (hab : a⁻¹ * b ∉ levelSubgroup A d.basis (HG) N m) :
    ∃ r : levelRing A (originBox A) (p := p) N,
      (∀ t ∈ levelSubgroup A d.basis (HG) N m, t • r = r) ∧
      (∀ g : HG, (fieldChart A (originBox A) (p ^ N) g.val).appTop.hom r = r) ∧
      evalZero A (p := p) N (a • r) ≠ evalZero A (p := p) N (b • r) := by
  by_contra hc
  push Not at hc
  obtain ⟨y, hy, h0, h1⟩ := orbit_separating (levelSubgroup A d.basis (HG) N m)
    (evalZero A (p := p) N) (coeffMap A (originBox A) (p ^ N))
    (evalZero_smul_coeffMap A d L N) (fun _ _ h => evalZero_deck_sep A d L N h) hab
  have e := invariant_sep A d L N m a b (fun r h₁ h₂ => hc r h₁ h₂) y hy
  rw [h0, h1] at e
  exact zero_ne_one e

/-- **Vanishing at `0`, nonvanishing at `b · 0`.** For `b ∉ K_m` some `HG`-invariant
`K_m`-fixed function vanishes at `0` but not at `b · 0`. -/
theorem invariant_separating_one (N m : ℕ) {b : deckGroup A d.basis (HG) N}
    (hb : b ∉ levelSubgroup A d.basis (HG) N m) :
    ∃ r : levelRing A (originBox A) (p := p) N,
      (∀ t ∈ levelSubgroup A d.basis (HG) N m, t • r = r) ∧
      (∀ g : HG, (fieldChart A (originBox A) (p ^ N) g.val).appTop.hom r = r) ∧
      evalZero A (p := p) N r = 0 ∧ evalZero A (p := p) N (b • r) ≠ 0 := by
  obtain ⟨r, hT, hH, hne⟩ := invariant_separating A d L N m (a := 1) (b := b) (by simpa using hb)
  let c := evalZero A (p := p) N r
  refine ⟨r - coeffMap A (originBox A) (p ^ N) c, fun t ht => ?_, fun g => ?_, ?_, ?_⟩
  · rw [smul_sub, hT t ht, smul_coeffMap]
  · have hc : g.val c = c := by
      change g.val (evalZero A (p := p) N r) = evalZero A (p := p) N r
      rw [← evalZero_fieldChart, hH g]
    rw [map_sub, hH g, field_scalar, hc]
  · rw [map_sub, evalZero_coeffMap, sub_self]
  · rw [smul_sub, map_sub, evalZero_smul_coeffMap, one_smul] at *
    exact sub_ne_zero.mpr (Ne.symm hne)

end DeckPoints

section KernelSeparation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "HG" => L.fixingSubgroup
attribute [local instance] levelAction

theorem kerEvalFun_intCast_mul (n : ℕ) (m : ℤ) (x : levelRing A (originBox A) (p := p) (n + 2))
    (hx : ∀ t ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1), t • x = x)
    (hmx : ∀ t ∈ levelSubgroup A d.basis (HG) (n + 2) (n + 1),
      t • ((m : levelRing A (originBox A) (p := p) (n + 2)) * x) =
        (m : levelRing A (originBox A) (p := p) (n + 2)) * x)
    (q : stepDeckGroup A d L n) :
    kerEvalFun A d L n ((m : levelRing A (originBox A) (p := p) (n + 2)) * x) hmx q =
      (m : Closure) * kerEvalFun A d L n x hx q := by
  refine Quotient.inductionOn' q fun k => ?_
  rw [kerEvalFun_mk, kerEvalFun_mk, smul_mul', map_mul]
  congr 1
  rw [show k.1 • (m : levelRing A (originBox A) (p := p) (n + 2)) = m from
    map_intCast (MulSemiringAction.toRingHom _ _ k.1) m, map_intCast]

/-- **`intCanFixed (n+2) (n+1)` separates the points of `G_n`** by `HG`-invariant elements. -/
theorem intCanFixed_separates (n : ℕ) {q₁ q₂ : stepDeckGroup A d L n} (h : q₁ ≠ q₂) :
    ∃ (x : levelRing A (originBox A) (p := p) (n + 2))
      (hx : x ∈ intCanFixed A d L (n + 2) (n + 1)),
      (∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x) ∧
      kerEvalFun A d L n x (fun t ht => hx.2 t ht) q₁ ≠
        kerEvalFun A d L n x (fun t ht => hx.2 t ht) q₂ := by
  obtain ⟨k₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨k₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  have hab : k₁.1⁻¹ * k₂.1 ∉ levelSubgroup A d.basis (HG) (n + 2) (n + 1) := fun hm =>
    h (QuotientGroup.eq.mpr hm)
  obtain ⟨r, hrT, hrH, hne⟩ := invariant_separating A d L (n + 2) (n + 1) hab
  obtain ⟨m, hm, hx, hH, hev⟩ := kerEvalFun_intCan_multiple A d L n r hrT
  refine ⟨_, hx, hH hrH, ?_⟩
  rw [hev, hev, kerEvalFun_mk, kerEvalFun_mk]
  intro he
  exact hne (mul_left_cancel₀ (Int.cast_ne_zero.mpr hm) he)

/-- **Vanishing at `1`, nonvanishing at `q ≠ 1`** for an `HG`-invariant element of
`intCanFixed (n+2) (n+1)`. -/
theorem intCanFixed_aug_separates (n : ℕ) {q : stepDeckGroup A d L n} (h : q ≠ 1) :
    ∃ (x : levelRing A (originBox A) (p := p) (n + 2))
      (hx : x ∈ intCanFixed A d L (n + 2) (n + 1)),
      (∀ g : HG, (fieldChart A (originBox A) (p ^ (n + 2)) g.val).appTop.hom x = x) ∧
      kerEvalFun A d L n x (fun t ht => hx.2 t ht) 1 = 0 ∧
      kerEvalFun A d L n x (fun t ht => hx.2 t ht) q ≠ 0 := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  have hb : k.1 ∉ levelSubgroup A d.basis (HG) (n + 2) (n + 1) := fun hm =>
    h ((QuotientGroup.eq_one_iff k).mpr hm)
  obtain ⟨r, hrT, hrH, h0, hne⟩ := invariant_separating_one A d L (n + 2) (n + 1) hb
  obtain ⟨m, hm, hx, hH, hev⟩ := kerEvalFun_intCan_multiple A d L n r hrT
  refine ⟨_, hx, hH hrH, ?_, ?_⟩
  · rw [hev]
    change (m : Closure) * evalZero A (p := p) (n + 2)
      ((1 : levelSubgroup A d.basis (HG) (n + 2) (n + 2)).1 • r) = 0
    rw [OneMemClass.coe_one, one_smul, h0, mul_zero]
  · rw [hev, kerEvalFun_mk]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hm) hne

/-- An integer multiple of the kernel evaluation of an `HG`-invariant element of
`intCanFixed (M+2) (M+1)` lies in `intCanKernelSubring M 0` (values in `𝒪_{F_M}`). -/
theorem exists_intCanKernel_of (M : ℕ) (x : levelRing A (originBox A) (p := p) (M + 2))
    (hx : x ∈ intCanFixed A d L (M + 2) (M + 1))
    (hH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (M + 2)) g.val).appTop.hom x = x) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ φ ∈ intCanKernelSubring A d L M 0, ∀ q,
      ((φ q).1 : Closure) = (m : Closure) * kerEvalFun A d L M x (fun t ht => hx.2 t ht) q := by
  classical
  let := Fintype.ofFinite (stepDeckGroup A d L M)
  choose mq hmq hint using fun q =>
    closure_int_mul_integral (kerEvalFun A d L M x (fun t ht => hx.2 t ht) q)
  let m : ℤ := ∏ q, mq q
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => hmq q
  have hmx : (m : levelRing A (originBox A) (p := p) (M + 2)) * x ∈
      intCanFixed A d L (M + 2) (M + 1) := Subring.mul_mem _ (intCast_mem _ m) hx
  have hmH : ∀ g : HG, (fieldChart A (originBox A) (p ^ (M + 2)) g.val).appTop.hom
      ((m : levelRing A (originBox A) (p := p) (M + 2)) * x) =
        (m : levelRing A (originBox A) (p := p) (M + 2)) * x :=
    fun g => by rw [map_mul, map_intCast, hH g]
  let v := kerEvalFun A d L M ((m : levelRing A (originBox A) (p := p) (M + 2)) * x)
    (fun t ht => hmx.2 t ht)
  have hv : ∀ q, v q = (m : Closure) * kerEvalFun A d L M x (fun t ht => hx.2 t ht) q :=
    fun q => kerEvalFun_intCast_mul A d L M m x _ _ q
  have hvF : ∀ q, v q ∈ stepField A d L M :=
    equivariant_mem_stepField A d L M v (fun g q => kerEval_galois A d L M _ _ hmH g q)
  have hvI : ∀ q, IsIntegral ℤ (v q) := by
    intro q
    rw [hv, show (m : Closure) = ((∏ q' ∈ Finset.univ.erase q, mq q' : ℤ) : Closure) *
      (mq q : Closure) by rw [← Int.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ q)],
      mul_assoc]
    have hk : IsIntegral ℤ (algebraMap ℤ Closure (∏ q' ∈ Finset.univ.erase q, mq q')) :=
      isIntegral_algebraMap
    rw [algebraMap_int_eq, eq_intCast] at hk
    exact hk.mul (hint q)
  have hvO : ∀ q, IsIntegral ℤ (⟨v q, hvF q⟩ : stepField A d L M) := fun q =>
    (isIntegral_algHom_iff (stepField A d L M).val.toRingHom.toIntAlgHom
      (stepField A d L M).val.toRingHom.injective).mp (hvI q)
  exact ⟨m, hm, fun q => ⟨⟨v q, hvF q⟩, hvO q⟩, ⟨_, hmx, hmH, fun q => rfl⟩, fun q => hv q⟩

theorem intCanKernelSubring_zero_le (M k : ℕ) :
    intCanKernelSubring A d L M 0 ≤ intCanKernelSubring A d L M k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (intCanKernelSubring_mono A d L M k)

/-- **`intCanKernelSubring M k` separates the points of `G_M`.** -/
theorem intCanKernelSubring_separates (M k : ℕ) {q₁ q₂ : stepDeckGroup A d L M}
    (h : q₁ ≠ q₂) : ∃ φ ∈ intCanKernelSubring A d L M k, φ q₁ ≠ φ q₂ := by
  obtain ⟨x, hx, hH, hne⟩ := intCanFixed_separates A d L M h
  obtain ⟨m, hm, φ, hφ, hv⟩ := exists_intCanKernel_of A d L M x hx hH
  refine ⟨φ, intCanKernelSubring_zero_le A d L M k hφ, fun he => hne ?_⟩
  have e := congrArg (intEmbed A d L M) he
  change ((φ q₁).1 : Closure) = ((φ q₂).1 : Closure) at e
  rw [hv, hv] at e
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hm) e

/-- **The augmentation ideal sees every `q ≠ 1`**: some `φ ∈ intCanKernelSubring M k` has
`φ 1 = 0` and `φ q ≠ 0`. -/
theorem intCanKernelSubring_aug_ne (M k : ℕ) {q : stepDeckGroup A d L M} (h : q ≠ 1) :
    ∃ φ ∈ intCanKernelSubring A d L M k, φ 1 = 0 ∧ φ q ≠ 0 := by
  obtain ⟨x, hx, hH, h0, hne⟩ := intCanFixed_aug_separates A d L M h
  obtain ⟨m, hm, φ, hφ, hv⟩ := exists_intCanKernel_of A d L M x hx hH
  refine ⟨φ, intCanKernelSubring_zero_le A d L M k hφ, ?_, fun he => hne ?_⟩
  · apply intEmbed_injective A d L M
    rw [map_zero]
    change ((φ 1).1 : Closure) = 0
    rw [hv, h0, mul_zero]
  · have e := congrArg (intEmbed A d L M) he
    rw [map_zero] at e
    change ((φ q).1 : Closure) = 0 at e
    rw [hv] at e
    exact (mul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr hm)

/-- **Nontriviality**: for nontrivial `G_M` the augmentation ideal of `intCanKernelSubring M k`
is nonzero. -/
theorem intCanKernel_augIdeal_ne_bot (M k : ℕ) [Nontrivial (stepDeckGroup A d L M)] :
    subringAugIdeal (evalOneRingHom A d L M) (intCanKernelSubring A d L M k) ≠ ⊥ := by
  obtain ⟨q, hq⟩ := exists_ne (1 : stepDeckGroup A d L M)
  obtain ⟨φ, hφ, h1, hq'⟩ := intCanKernelSubring_aug_ne A d L M k hq
  intro hbot
  have hmem : (⟨φ, hφ⟩ : intCanKernelSubring A d L M k) ∈
      subringAugIdeal (evalOneRingHom A d L M) (intCanKernelSubring A d L M k) := h1
  rw [hbot, Ideal.mem_bot] at hmem
  exact hq' (congrFun (congrArg Subtype.val hmem) q)

end KernelSeparation

section CotangentTorsion
variable {G O : Type*} [Finite G] [CommRing O] [IsDomain O] [Algebra.IsIntegral ℤ O]

theorem exists_int_poly_root {v : O} (hv : v ≠ 0) :
    ∃ P : Polynomial ℤ, Polynomial.aeval v P = 0 ∧ P.coeff 0 ≠ 0 := by
  obtain ⟨P, hmon, hP⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) v
  obtain ⟨Q, hPQ, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hmon.ne_zero 0
  refine ⟨Q, ?_, fun h0 => hQ (by rw [map_zero, sub_zero]; exact Polynomial.X_dvd_iff.mpr h0)⟩
  rw [← Polynomial.aeval_def, hPQ, map_mul, map_pow, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, map_zero, sub_zero] at hP
  exact (mul_eq_zero.mp hP).resolve_left (pow_ne_zero _ hv)

/-- **The augmentation cotangent of a ring of integral-valued functions on a finite set is
torsion**: `φ · g(φ) = 0` for the squarefree-at-`0` polynomial `g`, so `g(0) φ ∈ I²`. -/
theorem subringCotangent_torsion (q₀ : G) (S : Subring (G → O))
    (z : subringCotangent (Pi.evalRingHom (fun _ => O) q₀) S) :
    ∃ c : ℤ, c ≠ 0 ∧ c • z = 0 := by
  classical
  let := Fintype.ofFinite G
  induction z using Submodule.Quotient.induction_on with | H φ => ?_
  let s : S := φ.1
  choose P hP hP0 using fun q : {q : G // s.1 q ≠ 0} => exists_int_poly_root q.2
  let g : Polynomial ℤ := ∏ q, P q
  have hc : g.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun q _ => by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hP0 q
  refine ⟨g.coeff 0, hc, ?_⟩
  have hgs : s * Polynomial.aeval s g = 0 := by
    apply Subtype.ext
    funext q
    let f : S →ₐ[ℤ] O := ((Pi.evalRingHom (fun _ => O) q).comp S.subtype).toIntAlgHom
    change f (s * Polynomial.aeval s g) = f 0
    rw [map_mul, map_zero, ← Polynomial.aeval_algHom_apply]
    by_cases hq : f s = 0
    · rw [hq, zero_mul]
    · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨q, hq⟩) (hP ⟨q, hq⟩), mul_zero]
  have hs : s ∈ subringAugIdeal (Pi.evalRingHom (fun _ => O) q₀) S := φ.2
  have hdecomp : (g.coeff 0 : S) * s = -(s * (s * Polynomial.aeval s g.divX)) := by
    rw [← Polynomial.divX_mul_X_add g, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C] at hgs
    simp only [algebraMap_int_eq, eq_intCast] at hgs
    linear_combination hgs
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  change g.coeff 0 • s ∈ subringAugIdeal (Pi.evalRingHom (fun _ => O) q₀) S ^ 2
  rw [zsmul_eq_mul, hdecomp, pow_two]
  exact neg_mem (Ideal.mul_mem_mul hs (Ideal.mul_mem_right _ _ hs))

/-- **Finiteness of the augmentation cotangent** for any subring of `G → O` with `O`
integral over `ℤ` and `G → O` Noetherian over `ℤ`. -/
theorem subringCotangent_finite [IsNoetherian ℤ (G → O)] (q₀ : G) (S : Subring (G → O)) :
    Finite (subringCotangent (Pi.evalRingHom (fun _ => O) q₀) S) := by
  let I : Ideal S := subringAugIdeal (Pi.evalRingHom (fun _ => O) q₀) S
  let P : Submodule S I := Submodule.comap (Submodule.subtype I) (I ^ 2)
  let inc : I →+ (G → O) := S.subtype.toAddMonoidHom.comp (Submodule.subtype I).toAddMonoidHom
  have : Module.Finite ℤ I :=
    Module.Finite.of_injective inc.toIntLinearMap (Subtype.val_injective.comp Subtype.val_injective)
  let π : I →+ (I ⧸ P) := (Submodule.mkQ P).toAddMonoidHom
  have hfin : @Module.Finite ℤ (I ⧸ P) _ _ (AddCommGroup.toIntModule _) :=
    Module.Finite.of_surjective π.toIntLinearMap (Submodule.mkQ_surjective P)
  refine @Module.finite_of_fg_torsion (I ⧸ P) _ (AddCommGroup.toIntModule _) hfin fun z => ?_
  obtain ⟨c, hc, hz⟩ := subringCotangent_torsion q₀ S z
  exact ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, hz⟩

end CotangentTorsion

section IntCanCotangentFinite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **`intCanKernelCot M k` is finite.** -/
theorem intCanKernelCot_finite (eq : L.fixingSubgroup = principalFrame A d.basis) (M k : ℕ) :
    Finite (intCanKernelCot A d L M k) := by
  have : NumberField (stepField A d L M) := stepField_number A d L eq M
  have : IsNoetherian ℤ (NumberField.RingOfIntegers (stepField A d L M)) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have : IsNoetherian ℤ
      (stepDeckGroup A d L M → NumberField.RingOfIntegers (stepField A d L M)) := isNoetherian_pi
  exact subringCotangent_finite 1 (intCanKernelSubring A d L M k)

end IntCanCotangentFinite

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
