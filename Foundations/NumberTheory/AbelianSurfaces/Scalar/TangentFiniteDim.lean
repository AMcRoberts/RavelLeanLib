/- Ravel Project, various models
Finite-dimensionality of tangent spaces, unconditional finiteness of `p`-bounded
chart lattice quotients, and Northcott finiteness over `NumberField L`.

For any commutative group object `G : FieldVariety L` with `[LocallyOfFiniteType G.hom]`
and any affine open `U` containing the identity point:
1. The structure map `L →+* Γ(G, U)` is killed by every tangent derivation
   `tangentDerivFun L hU he t` (`tangentDerivFun_baseScalar`).
2. Because `Γ(G, U)` is a finitely generated `L`-algebra, evaluating `tangentDeriv` on a
   finite generating set `S : Finset Γ(G, U)` gives an injective `L`-linear map
   `tangentEval : T_0(G) →ₗ[L] (S → L)` (`tangentEval_injective`).
3. Consequently `T_0(G)` is finite-dimensional over `L` (`tangent_finite_of_locallyOfFiniteType`).
4. When `NumberField L`, any chart lattice `chartLattice L hU he S₀` with `S ⊆ S₀` embeds
   into `S → 𝒪_L`, so it is a finitely generated `𝒪_L`-module (`chartLattice_fg`), and every
   `p^k`-bounded enlargement `M` over it has unconditionally finite quotient `M ⧸ chartLattice`
   of cardinality a power of `p` (`chartLattice_quotient_finite`).
5. Over `NumberField L`, algebraic integers and finite tuples of algebraic integers with
   uniformly bounded archimedean embeddings form finite sets (`northcott_ringOfIntegers`,
   `northcott_tuple`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateModuleSplitting
import Mathlib.RingTheory.Noetherian.Basic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

section TangentFiniteDim
attribute [local instance] tangentModule
variable (L : IntermediateField ℚ Closure)

/-- The canonical structure ring homomorphism `L →+* Γ(G, U)` on an open `U` of `G : FieldVariety L`. -/
def chartBaseMap {G : FieldVariety L} (U : G.left.Opens) : L →+* Γ(G.left, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ G.hom.appLE ⊤ U le_top).hom

/-- Every tangent ring hom `Γ(G, U) →+* DualNumber L` sends `L`-scalars to `TrivSqZeroExt.inl`. -/
theorem tangentRingHom_chartBaseMap {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (t : tangent (closedPoint L) G) (a : L) :
    tangentRingHom L hU he t (chartBaseMap L U a) = TrivSqZeroExt.inl a := by
  have hcomp :
      Spec.map (CommRingCat.ofHom (tangentRingHom L hU he t)) ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ G.hom.appLE ⊤ U le_top) =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom L L)) := by
    rw [spec_map_tangentRingHom]
    have hfac : Spec.map ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ G.hom.appLE ⊤ U le_top) =
        hU.fromSpec ≫ G.hom := by
      rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
      exact IsAffineOpen.SpecMap_appLE_fromSpec G.hom (isAffineOpen_top (numberBase L)) hU le_top
    rw [hfac]
    change liftToAffine L hU t.1 (tangent_mem_open L he t) ≫ hU.fromSpec ≫ G.hom = (dualTest L).hom
    rw [← Category.assoc, liftToAffine_fac]
    exact t.1.w
  have hring :
      ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ G.hom.appLE ⊤ U le_top) ≫
        CommRingCat.ofHom (tangentRingHom L hU he t) =
      CommRingCat.ofHom (TrivSqZeroExt.inlHom L L) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    exact hcomp
  exact congrArg (fun f => f.hom a) hring

/-- Every tangent derivation vanishes on `L`-scalars (`chartBaseMap L U a`). -/
theorem tangentDerivFun_baseScalar {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (t : tangent (closedPoint L) G) (a : L) :
    tangentDerivFun L hU he t (chartBaseMap L U a) = 0 := by
  unfold tangentDerivFun
  rw [tangentRingHom_chartBaseMap]
  rfl

/-- Evaluating `tangentDeriv` on a finite set `S : Finset Γ(G, U)`. -/
def tangentEval {G : FieldVariety L} [GrpObj G] [IsCommMonObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) (S : Finset Γ(G.left, U)) :
    Additive (tangent (closedPoint L) G) →ₗ[L] (S → L) where
  toFun v s := tangentDeriv L hU he v s.1
  map_add' v w := funext fun s => by
    change tangentDeriv L hU he (v + w) s.1 = _
    rw [map_add]; rfl
  map_smul' c v := funext fun s => by
    change tangentDeriv L hU he (c • v) s.1 = c * tangentDeriv L hU he v s.1
    rw [map_smul]; rfl

/-- If `S : Finset Γ(G, U)` generates `Γ(G, U)` as an `L`-algebra (via `chartBaseMap L U`),
then `tangentEval` is injective. -/
theorem tangentEval_injective {G : FieldVariety L} [GrpObj G] [IsCommMonObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) (S : Finset Γ(G.left, U))
    (hgen : @Algebra.adjoin L Γ(G.left, U) _ _ (chartBaseMap L U).toAlgebra (S : Set Γ(G.left, U)) = ⊤) :
    Function.Injective (tangentEval L hU he S) := by
  let : Algebra L Γ(G.left, U) := (chartBaseMap L U).toAlgebra
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hvan : ∀ r : Γ(G.left, U), tangentDerivFun L hU he v.toMul r = 0 := by
    let R : Subalgebra L Γ(G.left, U) :=
      { carrier := { r | tangentDerivFun L hU he v.toMul r = 0 }
        mul_mem' := fun {x y} hx hy => by
          change (tangentRingHom L hU he v.toMul (x * y)).snd = 0
          rw [RingHom.map_mul, TrivSqZeroExt.snd_mul]
          change (tangentRingHom L hU he v.toMul x).fst • tangentDerivFun L hU he v.toMul y +
            MulOpposite.op (tangentRingHom L hU he v.toMul y).fst • tangentDerivFun L hU he v.toMul x = 0
          rw [hx, hy, smul_zero, smul_zero, add_zero]
        add_mem' := fun {x y} hx hy => by
          change (tangentRingHom L hU he v.toMul (x + y)).snd = 0
          rw [RingHom.map_add, TrivSqZeroExt.snd_add]
          change tangentDerivFun L hU he v.toMul x + tangentDerivFun L hU he v.toMul y = 0
          rw [hx, hy, add_zero]
        algebraMap_mem' := fun a => tangentDerivFun_baseScalar L hU he v.toMul a }
    have hsub : (S : Set Γ(G.left, U)) ⊆ (R : Set Γ(G.left, U)) := by
      intro s hs
      exact congrFun hv ⟨s, hs⟩
    have htop : R = ⊤ := eq_top_iff.mpr (hgen ▸ Algebra.adjoin_le hsub)
    intro r
    have hr : r ∈ R := htop.symm ▸ Algebra.mem_top
    exact hr
  have h1 : v.toMul = (1 : tangent (closedPoint L) G) := by
    apply tangentDerivFun_injective L hU he
    intro r
    rw [hvan r]
    change (0 : L) = tangentDeriv L hU he 0 r
    rw [map_zero]; rfl
  exact Additive.toMul.injective h1

/-- **Finite-dimensionality of tangent spaces.** Any commutative group object `G : FieldVariety L`
that is locally of finite type over `Spec L` has a finite-dimensional tangent space over `L`. -/
theorem tangent_finite_of_locallyOfFiniteType {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    [LocallyOfFiniteType G.hom] :
    Module.Finite L (Additive (tangent (closedPoint L) G)) := by
  obtain ⟨U, hU, he, -⟩ := exists_identity_affine L (G := G) (W := ⊤) trivial
  have hft1 : (G.hom.appLE ⊤ U le_top).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE G.hom (isAffineOpen_top (numberBase L)) hU le_top
  have hft2 : ((Scheme.ΓSpecIso (CommRingCat.of L)).inv).hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.symm.surjective
  have hft : (chartBaseMap L U).FiniteType := hft1.comp hft2
  let : Algebra L Γ(G.left, U) := (chartBaseMap L U).toAlgebra
  have hftAlg : Algebra.FiniteType L Γ(G.left, U) := hft
  obtain ⟨S, hgen⟩ := hftAlg.out
  exact Module.Finite.of_injective (tangentEval L hU he S)
    (tangentEval_injective L hU he S hgen)

/-- **Finiteness of `chartLattice` as a `ℤ`-module.** When `NumberField L` and `S ⊆ S₀`
where `S` generates `Γ(G, U)` as an `L`-algebra, `chartLattice L hU he S₀` is a finitely
generated `ℤ`-module. -/
theorem chartLattice_fg [NumberField L] {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    {U : G.left.Opens} (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (S : Finset Γ(G.left, U))
    (hgen : @Algebra.adjoin L Γ(G.left, U) _ _ (chartBaseMap L U).toAlgebra (S : Set Γ(G.left, U)) = ⊤)
    (S₀ : Set Γ(G.left, U)) (hsub : (S : Set Γ(G.left, U)) ⊆ S₀) :
    Module.Finite ℤ (chartLattice L hU he S₀) := by
  let O := NumberField.RingOfIntegers L
  let φ : chartLattice L hU he S₀ →ₗ[ℤ] (S → O) :=
    { toFun := fun v s => ⟨tangentDeriv L hU he v.1 s.1, v.2 s.1 (hsub s.2)⟩
      map_add' := fun v w => funext fun s => Subtype.ext (by
        change tangentDeriv L hU he (v.1 + w.1) s.1 = _
        rw [map_add]; rfl)
      map_smul' := fun c v => funext fun s => Subtype.ext (by
        change tangentDeriv L hU he (c • v.1) s.1 = c • tangentDeriv L hU he v.1 s.1
        rw [map_zsmul]; rfl) }
  have hinj : Function.Injective φ := by
    intro v w hvw
    apply Subtype.ext
    apply tangentEval_injective L hU he S hgen
    funext s
    exact congrArg Subtype.val (congrFun hvw s)
  have : Module.Finite ℤ O := inferInstance
  have : Module.Finite ℤ (S → O) := inferInstance
  exact Module.Finite.of_injective φ hinj

/-- **Unconditional finiteness of `p^k`-bounded quotients over a finitely generated chart lattice.** -/
theorem chartLattice_quotient_finite [NumberField L] {p : ℕ} [Fact p.Prime]
    {G : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    {U : G.left.Opens} (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (S : Finset Γ(G.left, U))
    (hgen : @Algebra.adjoin L Γ(G.left, U) _ _ (chartBaseMap L U).toAlgebra (S : Set Γ(G.left, U)) = ⊤)
    (S₀ : Set Γ(G.left, U)) (hsub : (S : Set Γ(G.left, U)) ⊆ S₀)
    (M : AddSubgroup (Additive (tangent (closedPoint L) G)))
    (hle : chartLattice L hU he S₀ ≤ M) (k : ℕ)
    (hpk : ∀ x ∈ M, (p ^ k) • x ∈ chartLattice L hU he S₀) :
    Finite (M ⧸ (chartLattice L hU he S₀).addSubgroupOf M) ∧
      ∃ e : ℕ, Nat.card (M ⧸ (chartLattice L hU he S₀).addSubgroupOf M) = p ^ e := by
  let Λ := chartLattice L hU he S₀
  have : Module.Finite ℤ Λ := chartLattice_fg L hU he S hgen S₀ hsub
  let mulPk : M →ₗ[ℤ] Λ :=
    { toFun := fun x => ⟨(p ^ k) • x.1, hpk x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change (p ^ k) • (c • x.1) = c • ((p ^ k) • x.1)
        exact smul_comm _ _ _) }
  have hmul_inj : Function.Injective mulPk := by
    intro x y hxy
    apply Subtype.ext
    have h1 : (p ^ k) • x.1 = (p ^ k) • y.1 := congrArg Subtype.val hxy
    have h0 : ((p ^ k : ℕ) : L) • (x.1 - y.1) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, smul_sub, h1, sub_self]
    have hne : ((p ^ k : ℕ) : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hne)
  have : Module.Finite ℤ M := Module.Finite.of_injective mulPk hmul_inj
  let Q := M ⧸ Λ.addSubgroupOf M
  have : Module.Finite ℤ Q :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (Λ.addSubgroupOf M)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  have hkill : ∀ q : Q, (p ^ k) • q = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (Λ.addSubgroupOf M) q
    change QuotientAddGroup.mk' (Λ.addSubgroupOf M) ((p ^ k) • x) = 0
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    exact hpk x.1 x.2
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let : Module (ZMod (p ^ k)) Q := AddCommGroup.zmodModule hkill
  have : Finite Q := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := ℤ) (M := Q)
    have hfin : Module.Finite (ZMod (p ^ k)) Q := by
      refine Module.finite_def.mpr ⟨T, ?_⟩
      rw [Submodule.eq_top_iff']
      intro q
      have hq : q ∈ Submodule.span ℤ (T : Set Q) := hT.symm ▸ Submodule.mem_top
      induction hq using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        have hc : c • x = (c : ZMod (p ^ k)) • x := by
          rw [Int.cast_smul_eq_zsmul]
        rw [hc]
        exact Submodule.smul_mem _ _ hx
    exact @Module.finite_of_finite (ZMod (p ^ k)) Q _ _ _ _ hfin
  exact ⟨inferInstance, quotient_card_pow_p (p := p) Λ M hle k hpk inferInstance⟩

end TangentFiniteDim

section Northcott
variable (L : IntermediateField ℚ Closure) [NumberField L]

/-- **Northcott finiteness for algebraic integers in `L`.**
For any archimedean bound `B : ℝ`, there are only finitely many algebraic integers
`x ∈ integralClosure ℤ L` with `‖φ x‖ ≤ B` for all embeddings `φ : L →+* ℂ`. -/
theorem northcott_ringOfIntegers (B : ℝ) :
    Finite { x : integralClosure ℤ L // ∀ φ : L →+* ℂ, ‖φ (x : L)‖ ≤ B } := by
  have hfin : { x : L | IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ B }.Finite :=
    NumberField.Embeddings.finite_of_norm_le L ℂ B
  have : Finite { x : L // IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ B } := hfin.to_subtype
  refine Finite.of_injective
    (fun x : { x : integralClosure ℤ L // ∀ φ : L →+* ℂ, ‖φ (x : L)‖ ≤ B } =>
      (⟨(x.1 : L), x.1.2, x.2⟩ : { x : L // IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ B })) ?_
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : { x : L // IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ B } => z.1) hxy

/-- **Northcott finiteness for finite tuples of algebraic integers in `L`.** -/
theorem northcott_tuple {J : Type*} [Finite J] (B : ℝ) :
    Finite { f : J → integralClosure ℤ L // ∀ i (φ : L →+* ℂ), ‖φ ((f i : integralClosure ℤ L) : L)‖ ≤ B } := by
  have : Finite { x : integralClosure ℤ L // ∀ φ : L →+* ℂ, ‖φ (x : L)‖ ≤ B } :=
    northcott_ringOfIntegers L B
  refine Finite.of_injective
    (fun f => fun i => (⟨f.1 i, f.2 i⟩ :
      { x : integralClosure ℤ L // ∀ φ : L →+* ℂ, ‖φ (x : L)‖ ≤ B })) ?_
  intro f g hfg
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun hfg i)

end Northcott

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
