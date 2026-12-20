/- Ravel Project, various models
Canonical `𝒪_L`-lattices inside the tangent spaces `T_0(D_n)` of the `L`-rational
isogeny tower, extracted directly from affine charts around the identity.

For any commutative group object `G` over `Spec L` and any affine open chart `U`
containing the identity point, every tangent vector `t : Spec L[ε] ⟶ G` factors
uniquely through `Spec Γ(G, U)` and defines a canonical `L`-linear derivation map
`tangentDeriv : T_0(G) →ₗ[L] (Γ(G, U) → L)` which is injective (`tangentDeriv_injective`)
and natural with respect to group morphisms (`tangentDeriv_map`).

Given any set of integral coordinate functions `S ⊆ Γ(G, U)`, the vectors on which
`tangentDeriv` takes values in `𝒪_L` form an `𝒪_L`-submodule `chartLattice S ⊂ T_0(G)`.
Pulling back along `arithIsogeny : D 0 ⟶ D n` yields the exact `p^n`-sandwich
`chartLattice S_0 ≤ pulledLattice (chartLattice S_n) ≤ p⁻ⁿ · chartLattice S_0`
(`chartLattice_tower_sandwich`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerHeight
import Mathlib.NumberTheory.NumberField.Basic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

section ChartDerivations
variable (L : IntermediateField ℚ Closure)

/-- The canonical closed point of `Spec L`. -/
def pointBase : (pointTest L).left :=
  ⟨RingHom.ker (RingHom.id L), RingHom.ker_isPrime _⟩

/-- The canonical closed point of `Spec L[ε]`. -/
def dualBase : (dualTest L).left :=
  ⟨RingHom.ker (TrivSqZeroExt.fstHom L L L).toRingHom, RingHom.ker_isPrime _⟩

theorem dualTest_subsingleton : Subsingleton (dualTest L).left :=
  primeSpectrum_trivSqZeroExt_subsingleton L L

/-- Any morphism `Spec L[ε] ⟶ G` whose closed point lands in an affine open `U`
factors uniquely through `hU.fromSpec : Spec Γ(G, U) ⟶ G`. -/
def liftToAffine {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    (f : dualTest L ⟶ G) (hf : f.left.base (dualBase L) ∈ U) :
    (dualTest L).left ⟶ Spec Γ(G.left, U) :=
  IsOpenImmersion.lift hU.fromSpec f.left (by
    have := dualTest_subsingleton L
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (dualBase L), hU.range_fromSpec]
    exact hf)

theorem liftToAffine_fac {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    (f : dualTest L ⟶ G) (hf : f.left.base (dualBase L) ∈ U) :
    liftToAffine L hU f hf ≫ hU.fromSpec = f.left :=
  IsOpenImmersion.lift_fac _ _ _

/-- The ring homomorphism `Γ(G, U) →+* DualNumber L` corresponding to `f : Spec L[ε] ⟶ G`. -/
def chartRingHom {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    (f : dualTest L ⟶ G) (hf : f.left.base (dualBase L) ∈ U) :
    Γ(G.left, U) →+* DualNumber L :=
  (Scheme.Spec.map_surjective (liftToAffine L hU f hf)).choose.unop.hom

theorem spec_map_chartRingHom {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    (f : dualTest L ⟶ G) (hf : f.left.base (dualBase L) ∈ U) :
    Spec.map (CommRingCat.ofHom (chartRingHom L hU f hf)) = liftToAffine L hU f hf :=
  (Scheme.Spec.map_surjective (liftToAffine L hU f hf)).choose_spec

/-- The identity point of a group object `G` over `Spec L`. -/
def identityPoint (G : FieldVariety L) [GrpObj G] : G.left :=
  (1 : pointTest L ⟶ G).left.base (pointBase L)

theorem tangent_mem_open {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (he : identityPoint L G ∈ U) (t : tangent (closedPoint L) G) :
    t.1.left.base (dualBase L) ∈ U := by
  have := dualTest_subsingleton L
  have hcl : (closedPoint L).left.base (pointBase L) = dualBase L :=
    Subsingleton.elim _ _
  have ht : (closedPoint L ≫ t.1).left.base (pointBase L) = identityPoint L G :=
    congrArg (fun m => m.left.base (pointBase L)) ((mem_tangent _ _).mp t.2)
  change t.1.left.base ((closedPoint L).left.base (pointBase L)) = identityPoint L G at ht
  rw [hcl] at ht
  rw [ht]
  exact he

/-- The `DualNumber L`-valued ring hom on `Γ(G, U)` induced by a tangent vector `t`. -/
def tangentRingHom {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) (t : tangent (closedPoint L) G) :
    Γ(G.left, U) →+* DualNumber L :=
  chartRingHom L hU t.1 (tangent_mem_open L he t)

theorem spec_map_tangentRingHom {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) (t : tangent (closedPoint L) G) :
    Spec.map (CommRingCat.ofHom (tangentRingHom L hU he t)) =
      liftToAffine L hU t.1 (tangent_mem_open L he t) :=
  spec_map_chartRingHom L hU t.1 (tangent_mem_open L he t)

/-- The `ε`-coefficient derivation `Γ(G, U) → L` of a tangent vector `t`. -/
def tangentDerivFun {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (t : tangent (closedPoint L) G) (r : Γ(G.left, U)) : L :=
  (tangentRingHom L hU he t r).snd

/-- The constant-term evaluation `Γ(G, U) → L` at the identity point is independent of `t`. -/
theorem tangentRingHom_fst {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (t s : tangent (closedPoint L) G) (r : Γ(G.left, U)) :
    (tangentRingHom L hU he t r).fst = (tangentRingHom L hU he s r).fst := by
  have hcl : closedPoint L ≫ t.1 = closedPoint L ≫ s.1 := by
    rw [(mem_tangent _ _).mp t.2, (mem_tangent _ _).mp s.2]
  have hlift : (closedPoint L).left ≫ liftToAffine L hU t.1 (tangent_mem_open L he t) =
      (closedPoint L).left ≫ liftToAffine L hU s.1 (tangent_mem_open L he s) := by
    apply (cancel_mono hU.fromSpec).mp
    rw [Category.assoc, Category.assoc, liftToAffine_fac, liftToAffine_fac]
    exact congrArg (fun m => m.left) hcl
  have hring :
      CommRingCat.ofHom (tangentRingHom L hU he t) ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom =
      CommRingCat.ofHom (tangentRingHom L hU he s) ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, spec_map_tangentRingHom, spec_map_tangentRingHom]
    exact hlift
  exact congrArg (fun k => k.hom r) hring

/-- **Injectivity of the chart derivation.** Two tangent vectors with the same
derivation on `Γ(G, U)` are equal. -/
theorem tangentDerivFun_injective {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    {t s : tangent (closedPoint L) G}
    (h : ∀ r, tangentDerivFun L hU he t r = tangentDerivFun L hU he s r) : t = s := by
  have hring : tangentRingHom L hU he t = tangentRingHom L hU he s := by
    apply RingHom.ext; intro r
    apply TrivSqZeroExt.ext
    · exact tangentRingHom_fst L hU he t s r
    · exact h r
  apply Subtype.ext
  apply Over.OverMorphism.ext
  rw [← liftToAffine_fac L hU t.1 (tangent_mem_open L he t),
    ← liftToAffine_fac L hU s.1 (tangent_mem_open L he s),
    ← spec_map_tangentRingHom L hU he t, ← spec_map_tangentRingHom L hU he s, hring]

/-- **Scaling of the chart derivation.** Rescaling `t` by `c : L` multiplies
`tangentDerivFun` by `c`. -/
theorem tangentDerivFun_scale {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (c : L) (t : tangent (closedPoint L) G) (r : Γ(G.left, U)) :
    tangentDerivFun L hU he (scaleBy (closedPoint L) (point_scale L c) G t) r =
      c * tangentDerivFun L hU he t r := by
  let st := scaleBy (closedPoint L) (point_scale L c) G t
  have hlift : liftToAffine L hU st.1 (tangent_mem_open L he st) =
      (scaleTest L c).left ≫ liftToAffine L hU t.1 (tangent_mem_open L he t) := by
    apply (cancel_mono hU.fromSpec).mp
    rw [liftToAffine_fac, Category.assoc, liftToAffine_fac]
    rfl
  have hring : CommRingCat.ofHom (tangentRingHom L hU he st) =
      CommRingCat.ofHom (tangentRingHom L hU he t) ≫
        CommRingCat.ofHom (TrivSqZeroExt.map (c • LinearMap.id : L →ₗ[L] L)).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, spec_map_tangentRingHom, spec_map_tangentRingHom]
    exact hlift
  have hr := congrArg (fun k => (k.hom r).snd) hring
  simpa [tangentDerivFun, st] using hr

private theorem biDual_axis_ring {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    {F : biDualTest L ⟶ G} {F' : (biDualTest L).left ⟶ Spec Γ(G.left, U)}
    (hF' : F' ≫ hU.fromSpec = F.left)
    {φ : Opposite.op (CommRingCat.of (TrivSqZeroExt L (L × L))) ⟶ Opposite.op Γ(G.left, U)}
    (hφ : Spec.map φ.unop = F')
    (f : (L × L) →ₗ[L] L) (ax : dualTest L ⟶ biDualTest L)
    (hax : ax.left = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom))
    (u : tangent (closedPoint L) G) (hu : ax ≫ F = u.1) (r : Γ(G.left, U)) :
    f (φ.unop.hom r).snd = tangentDerivFun L hU he u r := by
  have e : φ.unop ≫ CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom =
      CommRingCat.ofHom (tangentRingHom L hU he u) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, spec_map_tangentRingHom, ← hax]
    change ax.left ≫ F' = _
    apply (cancel_mono hU.fromSpec).mp
    rw [Category.assoc, hF', liftToAffine_fac]
    exact congrArg (fun m => m.left) hu
  have h := congrArg (fun k => (k.hom r).snd) e
  have hsnd : ((TrivSqZeroExt.map f).toRingHom (φ.unop.hom r)).snd = f (φ.unop.hom r).snd :=
    TrivSqZeroExt.snd_map f (φ.unop.hom r)
  rw [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
    CommRingCat.hom_ofHom, hsnd] at h
  exact h

/-- **Additivity of the chart derivation.** The group law on tangent vectors adds
their derivations on `Γ(G, U)`. -/
theorem tangentDerivFun_mul {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (t s : tangent (closedPoint L) G) (r : Γ(G.left, U)) :
    tangentDerivFun L hU he (t * s) r =
      tangentDerivFun L hU he t r + tangentDerivFun L hU he s r := by
  let F : biDualTest L ⟶ G := (proj1 L ≫ t.1) * (proj2 L ≫ s.1)
  have h1 : axis1 L ≫ F = t.1 := by
    change axis1 L ≫ ((proj1 L ≫ t.1) * (proj2 L ≫ s.1)) = t.1
    rw [MonObj.comp_mul, ← Category.assoc, axis1_proj1, Category.id_comp,
      ← Category.assoc, axis1_proj2]
    have h0 : scaleTest L 0 ≫ s.1 = 1 := congrArg Subtype.val (scaleBy_zero L G s)
    rw [h0, mul_one]
  have h2 : axis2 L ≫ F = s.1 := by
    change axis2 L ≫ ((proj1 L ≫ t.1) * (proj2 L ≫ s.1)) = s.1
    rw [MonObj.comp_mul, ← Category.assoc, axis2_proj1, ← Category.assoc, axis2_proj2,
      Category.id_comp]
    have h0 : scaleTest L 0 ≫ t.1 = 1 := congrArg Subtype.val (scaleBy_zero L G t)
    rw [h0, one_mul]
  have hd : diagAxis L ≫ F = (t * s).1 := by
    change diagAxis L ≫ ((proj1 L ≫ t.1) * (proj2 L ≫ s.1)) = t.1 * s.1
    rw [MonObj.comp_mul, ← Category.assoc, diagAxis_proj1, Category.id_comp,
      ← Category.assoc, diagAxis_proj2, Category.id_comp]
  have : Subsingleton (biDualTest L).left := primeSpectrum_trivSqZeroExt_subsingleton L (L × L)
  let x0 : (biDualTest L).left := (axis1 L).left.base (dualBase L)
  have hFmem : F.left.base x0 ∈ U := by
    have := congrArg (fun m => m.left.base (dualBase L)) h1
    change F.left.base x0 = t.1.left.base (dualBase L) at this
    rw [this]
    exact tangent_mem_open L he t
  have hrange : Set.range F.left.base ⊆ Set.range hU.fromSpec.base := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x x0, hU.range_fromSpec]
    exact hFmem
  let F' := IsOpenImmersion.lift hU.fromSpec F.left hrange
  have hF' : F' ≫ hU.fromSpec = F.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Scheme.Spec.map_surjective F'
  have c1 := biDual_axis_ring L hU he hF' hφ (LinearMap.fst L L L) (axis1 L) rfl t h1 r
  have c2 := biDual_axis_ring L hU he hF' hφ (LinearMap.snd L L L) (axis2 L) rfl s h2 r
  have cd := biDual_axis_ring L hU he hF' hφ (LinearMap.fst L L L + LinearMap.snd L L L)
    (diagAxis L) rfl (t * s) hd r
  change (φ.unop.hom r).snd.1 = _ at c1
  change (φ.unop.hom r).snd.2 = _ at c2
  change (φ.unop.hom r).snd.1 + (φ.unop.hom r).snd.2 = _ at cd
  rw [← cd, c1, c2]

/-- **The canonical `L`-linear chart derivation** `T_0(G) →ₗ[L] (Γ(G, U) → L)`. -/
def tangentDeriv {G : FieldVariety L} [GrpObj G] [IsCommMonObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) :
    letI := tangentModule L G
    Additive (tangent (closedPoint L) G) →ₗ[L] (Γ(G.left, U) → L) := by
  letI := tangentModule L G
  exact
    { toFun := fun x r => tangentDerivFun L hU he x.toMul r
      map_add' := fun x y => funext fun r => tangentDerivFun_mul L hU he x.toMul y.toMul r
      map_smul' := fun c x => funext fun r => tangentDerivFun_scale L hU he c x.toMul r }

/-- **Functoriality of the chart derivation.** If `f : G ⟶ H` maps `U` into `V`,
then `tangentDeriv (df t) r = tangentDeriv t (f^♯ r)`. -/
theorem tangentDeriv_map {G H : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    [GrpObj H] [IsCommMonObj H] (f : G ⟶ H) [IsMonHom f]
    {U : G.left.Opens} {V : H.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (heG : identityPoint L G ∈ U) (heH : identityPoint L H ∈ V)
    (hUV : U ≤ f.left ⁻¹ᵁ V) (t : tangent (closedPoint L) G) (r : Γ(H.left, V)) :
    tangentDerivFun L hV heH (tangentMap (closedPoint L) f t) r =
      tangentDerivFun L hU heG t ((f.left.appLE V U hUV).hom r) := by
  let ft := tangentMap (closedPoint L) f t
  have hcomm : liftToAffine L hU t.1 (tangent_mem_open L heG t) ≫
      Spec.map (f.left.appLE V U hUV) =
      liftToAffine L hV ft.1 (tangent_mem_open L heH ft) := by
    apply (cancel_mono hV.fromSpec).mp
    rw [Category.assoc, liftToAffine_fac]
    have hsq : Spec.map (f.left.appLE V U hUV) ≫ hV.fromSpec = hU.fromSpec ≫ f.left :=
      IsAffineOpen.SpecMap_appLE_fromSpec f.left hV hU hUV
    rw [hsq, ← Category.assoc, liftToAffine_fac]
    rfl
  have hring : f.left.appLE V U hUV ≫ CommRingCat.ofHom (tangentRingHom L hU heG t) =
      CommRingCat.ofHom (tangentRingHom L hV heH ft) := by
    apply Spec.map_injective
    rw [Spec.map_comp, spec_map_tangentRingHom, spec_map_tangentRingHom]
    exact hcomm
  have hr := congrArg (fun k => (k.hom r).snd) hring
  exact hr.symm

end ChartDerivations

section CanonicalLattice
variable (L : IntermediateField ℚ Closure)

/-- **Canonical `𝒪_L`-lattice on `T_0(G)`** cut out by a set of coordinate functions
`S ⊆ Γ(G, U)`: all tangent vectors whose chart derivation takes values in `𝒪_L` on `S`. -/
def chartLattice {G : FieldVariety L} [GrpObj G] [IsCommMonObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) (S : Set Γ(G.left, U)) :
    AddSubgroup (Additive (tangent (closedPoint L) G)) where
  carrier := {x | ∀ r ∈ S, tangentDerivFun L hU he x.toMul r ∈ integralClosure ℤ L}
  zero_mem' r _ := by
    have h0 := tangentDerivFun_scale L hU he 0 1 r
    rw [scaleBy_zero, zero_mul] at h0
    change tangentDerivFun L hU he 1 r ∈ integralClosure ℤ L
    rw [h0]
    exact (integralClosure ℤ L).zero_mem
  add_mem' {x y} hx hy r hr := by
    change tangentDerivFun L hU he (x.toMul * y.toMul) r ∈ integralClosure ℤ L
    rw [tangentDerivFun_mul]
    exact (integralClosure ℤ L).add_mem (hx r hr) (hy r hr)
  neg_mem' {x} hx r hr := by
    have hinv : tangentDerivFun L hU he x.toMul⁻¹ r = -tangentDerivFun L hU he x.toMul r := by
      have h1 := tangentDerivFun_mul L hU he x.toMul x.toMul⁻¹ r
      have h0 : tangentDerivFun L hU he 1 r = 0 := by
        have h := tangentDerivFun_scale L hU he 0 1 r
        rwa [scaleBy_zero, zero_mul] at h
      rw [mul_inv_cancel, h0] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    change tangentDerivFun L hU he x.toMul⁻¹ r ∈ integralClosure ℤ L
    rw [hinv]
    exact (integralClosure ℤ L).neg_mem (hx r hr)

/-- `chartLattice` is closed under scalar multiplication by `𝒪_L`. -/
theorem chartLattice_smul {G : FieldVariety L} [GrpObj G] [IsCommMonObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) (S : Set Γ(G.left, U))
    (c : integralClosure ℤ L) {x : Additive (tangent (closedPoint L) G)}
    (hx : x ∈ chartLattice L hU he S) :
    letI := tangentModule L G
    (c : L) • x ∈ chartLattice L hU he S := by
  intro r hr
  change tangentDerivFun L hU he (scaleBy (closedPoint L) (point_scale L (c : L)) G x.toMul) r ∈
    integralClosure ℤ L
  rw [tangentDerivFun_scale]
  exact (integralClosure ℤ L).mul_mem c.2 (hx r hr)

/-- **Functoriality of canonical chart lattices.** If `f^♯` maps `S_H` into `S_G`,
then `df` maps `chartLattice S_G` into `chartLattice S_H`. -/
theorem chartLattice_map {G H : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    [GrpObj H] [IsCommMonObj H] (f : G ⟶ H) [IsMonHom f]
    {U : G.left.Opens} {V : H.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (heG : identityPoint L G ∈ U) (heH : identityPoint L H ∈ V)
    (hUV : U ≤ f.left ⁻¹ᵁ V) (SG : Set Γ(G.left, U)) (SH : Set Γ(H.left, V))
    (hS : ∀ r ∈ SH, (f.left.appLE V U hUV).hom r ∈ SG)
    {x : Additive (tangent (closedPoint L) G)} (hx : x ∈ chartLattice L hU heG SG) :
    tangentLinearMap L f x ∈ chartLattice L hV heH SH := by
  intro r hr
  rw [show (tangentLinearMap L f x).toMul = tangentMap (closedPoint L) f x.toMul from rfl,
    tangentDeriv_map L f hU hV heG heH hUV x.toMul r]
  exact hx _ (hS r hr)

/-- **Exact `p^n`-sandwich on the canonical chart lattices of the tower `D_0 ⟶ D_n`.** -/
theorem chartLattice_tower_sandwich
    (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (n : ℕ)
    (eq : L.fixingSubgroup = principalFrame A d.basis)
    (v : arithObject A d L n ⟶ arithObject A d L 0) [IsMonHom v]
    (hjv : arithIsogeny A d L n ≫ v = (𝟙 (arithObject A d L 0)) ^ (p ^ n))
    {U0 : (arithObject A d L 0).left.Opens} {Un : (arithObject A d L n).left.Opens}
    (hU0 : IsAffineOpen U0) (hUn : IsAffineOpen Un)
    (he0 : identityPoint L (arithObject A d L 0) ∈ U0)
    (hen : identityPoint L (arithObject A d L n) ∈ Un)
    (h0n : U0 ≤ (arithIsogeny A d L n).left ⁻¹ᵁ Un)
    (hn0 : Un ≤ v.left ⁻¹ᵁ U0)
    (S0 : Set Γ((arithObject A d L 0).left, U0))
    (Sn : Set Γ((arithObject A d L n).left, Un))
    (hfwd : ∀ r ∈ Sn, ((arithIsogeny A d L n).left.appLE Un U0 h0n).hom r ∈ S0)
    (hbwd : ∀ r ∈ S0, (v.left.appLE U0 Un hn0).hom r ∈ Sn) :
    chartLattice L hU0 he0 S0 ≤
        pulledLattice A d L n eq (chartLattice L hUn hen Sn) ∧
      ∀ x ∈ pulledLattice A d L n eq (chartLattice L hUn hen Sn),
        (p ^ n) • x ∈ chartLattice L hU0 he0 S0 :=
  lattice_sandwich A d L n eq
    (chartLattice L hU0 he0 S0) (chartLattice L hUn hen Sn)
    (fun _ hx => chartLattice_map L (arithIsogeny A d L n) hU0 hUn he0 hen h0n S0 Sn hfwd hx)
    v hjv
    (fun _ hy => chartLattice_map L v hUn hU0 hen he0 hn0 Sn S0 hbwd hy)

end CanonicalLattice

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
