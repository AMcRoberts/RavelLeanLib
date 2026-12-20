/- Ravel Project, various models
**Comultiplication Taylor map and the integral formal group law on a commutative group variety.**

* `killCompl_inl_rename_inr`, `killCompl_inr_rename_inl`: killing one block of variables.
* `tensorEval`, `tensorPrime`, `tensorTaylorLoc`: the two-block Taylor map on the local ring
  `(B ⊗_L B)_q` at `q = ker(ev ⊗ ev)`, with geometric denominators.
* `rescale_subst_comm'`: rescaling commutes with substitution across variable sets.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalGroupLaw
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralStalkTaylor
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries

section KillRename
variable {R : Type*} [CommRing R] {σ : Type*}

theorem killCompl_inl_rename_inr (φ : MvPowerSeries σ R) :
    killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ)
      (rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) φ) = C (constantCoeff φ) := by
  classical
  ext x
  rw [coeff_killCompl, coeff_C]
  split_ifs with hx
  · subst hx
    rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hx (Finsupp.ext h)
    have h1 : (Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) x) (Sum.inl i) = x i :=
      Finsupp.embDomain_apply_self _ _ _
    have h2 : (Finsupp.mapDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ) y) (Sum.inl i) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    rw [hy, h1] at h2
    exact hi h2

theorem killCompl_inr_rename_inl (φ : MvPowerSeries σ R) :
    killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ)
      (rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) φ) = C (constantCoeff φ) := by
  classical
  ext x
  rw [coeff_killCompl, coeff_C]
  split_ifs with hx
  · subst hx
    rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hx (Finsupp.ext h)
    have h1 : (Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ) x) (Sum.inr i) = x i :=
      Finsupp.embDomain_apply_self _ _ _
    have h2 : (Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) y) (Sum.inr i) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    rw [hy, h1] at h2
    exact hi h2

theorem constantCoeff_killCompl {τ : Type*} (e : σ ↪ τ) (φ : MvPowerSeries τ R) :
    constantCoeff (killCompl e φ) = constantCoeff φ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

end KillRename

section TensorLoc
variable {K : Type*} [Field K] {B : Type*} [CommRing B] [Algebra K B] {σ : Type*}

/-- Evaluation `ev ⊗ ev : B ⊗_K B → K`. -/
def tensorEval (ev : B →ₐ[K] K) : TensorProduct K B B →ₐ[K] K :=
  Algebra.TensorProduct.lift ev ev fun _ _ => Commute.all _ _

theorem tensorEval_tmul (ev : B →ₐ[K] K) (a b : B) : tensorEval ev (a ⊗ₜ b) = ev a * ev b := by
  simp [tensorEval]

theorem tensorEval_surjective (ev : B →ₐ[K] K) : Function.Surjective (tensorEval ev) :=
  fun c => ⟨algebraMap K _ c, (tensorEval ev).commutes c⟩

/-- The point `q = ker(ev ⊗ ev)` of `Spec (B ⊗_K B)`. -/
def tensorPrime (ev : B →ₐ[K] K) : Ideal (TensorProduct K B B) :=
  RingHom.ker (tensorEval ev).toRingHom

instance tensorPrime_isPrime (ev : B →ₐ[K] K) : (tensorPrime ev).IsPrime :=
  RingHom.ker_isPrime _

theorem constantCoeff_tensorTaylor (ev : B →ₐ[K] K) (τ : B →ₐ[K] MvPowerSeries σ K)
    (hτ : ∀ b, constantCoeff (τ b) = ev b) (t : TensorProduct K B B) :
    constantCoeff (tensorTaylor τ t) = tensorEval ev t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [tensorTaylor_tmul, map_mul, constantCoeff_rename, constantCoeff_rename, hτ, hτ,
      tensorEval_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- **Two-block Taylor map on the local ring** `(B ⊗_K B)_q`. -/
def tensorTaylorLoc (ev : B →ₐ[K] K) (τ : B →ₐ[K] MvPowerSeries σ K)
    (hτ : ∀ b, constantCoeff (τ b) = ev b) :
    Localization.AtPrime (tensorPrime ev) →+* MvPowerSeries (σ ⊕ σ) K :=
  IsLocalization.lift (M := (tensorPrime ev).primeCompl) (g := (tensorTaylor τ).toRingHom) (by
    rintro ⟨t, ht⟩
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (constantCoeff (tensorTaylor τ t))
    rw [constantCoeff_tensorTaylor ev τ hτ]
    exact isUnit_iff_ne_zero.mpr fun h => ht h)

theorem tensorTaylorLoc_algebraMap (ev : B →ₐ[K] K) (τ : B →ₐ[K] MvPowerSeries σ K)
    (hτ : ∀ b, constantCoeff (τ b) = ev b) (t : TensorProduct K B B) :
    tensorTaylorLoc ev τ hτ (algebraMap _ _ t) = tensorTaylor τ t :=
  IsLocalization.lift_eq _ t

theorem tensorTaylorLoc_algebraMap_base (ev : B →ₐ[K] K) (τ : B →ₐ[K] MvPowerSeries σ K)
    (hτ : ∀ b, constantCoeff (τ b) = ev b) (c : K) :
    tensorTaylorLoc ev τ hτ (algebraMap K (Localization.AtPrime (tensorPrime ev)) c) = C c := by
  rw [IsScalarTower.algebraMap_apply K (TensorProduct K B B), tensorTaylorLoc_algebraMap,
    AlgHom.commutes]
  rfl

/-- Evaluation at the closed point of `(B ⊗_K B)_q`. -/
def tensorEvalLoc (ev : B →ₐ[K] K) : Localization.AtPrime (tensorPrime ev) →+* K :=
  IsLocalization.lift (M := (tensorPrime ev).primeCompl) (g := (tensorEval ev).toRingHom) (by
    rintro ⟨t, ht⟩
    exact isUnit_iff_ne_zero.mpr fun h => ht h)

theorem tensorEvalLoc_algebraMap (ev : B →ₐ[K] K) (t : TensorProduct K B B) :
    tensorEvalLoc ev (algebraMap _ _ t) = tensorEval ev t :=
  IsLocalization.lift_eq _ t

theorem constantCoeff_tensorTaylorLoc (ev : B →ₐ[K] K) (τ : B →ₐ[K] MvPowerSeries σ K)
    (hτ : ∀ b, constantCoeff (τ b) = ev b) (a : Localization.AtPrime (tensorPrime ev)) :
    constantCoeff (tensorTaylorLoc ev τ hτ a) = tensorEvalLoc ev a := by
  have h : (constantCoeff (σ := σ ⊕ σ) (R := K)).comp (tensorTaylorLoc ev τ hτ) =
      tensorEvalLoc ev := by
    apply IsLocalization.ringHom_ext (tensorPrime ev).primeCompl
    refine RingHom.ext fun t => ?_
    change constantCoeff (tensorTaylorLoc ev τ hτ (algebraMap _ _ t)) =
      tensorEvalLoc ev (algebraMap _ _ t)
    rw [tensorTaylorLoc_algebraMap, tensorEvalLoc_algebraMap, constantCoeff_tensorTaylor ev τ hτ]
  exact RingHom.congr_fun h a

theorem tensorEvalLoc_surjective (ev : B →ₐ[K] K) : Function.Surjective (tensorEvalLoc ev) :=
  fun c => ⟨algebraMap _ _ (algebraMap K _ c), by
    rw [tensorEvalLoc_algebraMap, AlgHom.commutes]; rfl⟩

theorem ker_tensorEvalLoc (ev : B →ₐ[K] K) :
    RingHom.ker (tensorEvalLoc ev) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (tensorPrime ev)) :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (tensorEvalLoc_surjective ev))

theorem tensorTaylorLoc_mem_geomSeries [CharZero K] (O : Subring K)
    (hden : ∀ x : K, ∃ N : ℕ, N ≠ 0 ∧ (N : K) * x ∈ O)
    (ev : B →ₐ[K] K) (τ : B →ₐ[K] MvPowerSeries σ K)
    (hτ : ∀ b, constantCoeff (τ b) = ev b) (hg : ∀ b, τ b ∈ geomSeries O)
    (a : Localization.AtPrime (tensorPrime ev)) :
    tensorTaylorLoc ev τ hτ a ∈ geomSeries O := by
  obtain ⟨⟨t, s, hs⟩, ha⟩ := IsLocalization.surj (tensorPrime ev).primeCompl a
  have hmul : tensorTaylorLoc ev τ hτ a * tensorTaylor τ s = tensorTaylor τ t := by
    rw [← tensorTaylorLoc_algebraMap ev τ hτ s, ← map_mul, ← tensorTaylorLoc_algebraMap ev τ hτ t]
    exact congrArg _ ha
  have hs0 : constantCoeff (tensorTaylor τ s) ≠ 0 := by
    rw [constantCoeff_tensorTaylor ev τ hτ]; exact fun h => hs h
  have heq : tensorTaylorLoc ev τ hτ a = tensorTaylor τ t * (tensorTaylor τ s)⁻¹ := by
    rw [← hmul, mul_assoc, MvPowerSeries.mul_inv_cancel _ hs0, mul_one]
  rw [heq]
  exact Subring.mul_mem _ (tensorTaylor_mem_geomSeries O τ hg t)
    (inv_mem_geomSeries O hden (tensorTaylor_mem_geomSeries O τ hg s) hs0)

end TensorLoc

section SpecPoints
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
variable (L : IntermediateField ℚ Closure)

/-- `Spec T` as an `L`-variety. -/
abbrev specObj (T : Type) [CommRing T] [Algebra L T] : FieldVariety L :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L T)))

theorem specMap_chartBaseMap {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (chartBaseMap L U)) = hU.fromSpec ≫ G.hom := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ G.hom.appLE ⊤ U le_top) = _
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact IsAffineOpen.SpecMap_appLE_fromSpec G.hom (isAffineOpen_top (numberBase L)) hU le_top

/-- The `T`-point of `G` given by a ring map `Γ(G, U) → T` over `L`. -/
def specPoint {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    {T : Type} [CommRing T] [Algebra L T] (φ : Γ(G.left, U) →+* T)
    (hφ : φ.comp (chartBaseMap L U) = algebraMap L T) : specObj L T ⟶ G :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) (by
    change (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ≫ G.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L T))
    rw [Category.assoc, ← specMap_chartBaseMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ])

theorem specPoint_congr {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    {T : Type} [CommRing T] [Algebra L T] {φ φ' : Γ(G.left, U) →+* T}
    (hφ : φ.comp (chartBaseMap L U) = algebraMap L T)
    (hφ' : φ'.comp (chartBaseMap L U) = algebraMap L T) (h : φ = φ') :
    specPoint L hU φ hφ = specPoint L hU φ' hφ' := by
  subst h; rfl

theorem specPoint_injective {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    {T : Type} [CommRing T] [Algebra L T] {φ φ' : Γ(G.left, U) →+* T}
    (hφ : φ.comp (chartBaseMap L U) = algebraMap L T)
    (hφ' : φ'.comp (chartBaseMap L U) = algebraMap L T)
    (h : specPoint L hU φ hφ = specPoint L hU φ' hφ') : φ = φ' := by
  have h1 := congrArg CommaMorphism.left h
  change Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec =
    Spec.map (CommRingCat.ofHom φ') ≫ hU.fromSpec at h1
  have h2 := Spec.map_injective ((cancel_mono hU.fromSpec).mp h1)
  exact congrArg CommRingCat.Hom.hom h2

/-- The `L`-morphism `Spec T' → Spec T` of an `L`-algebra map `T → T'`. -/
def specMapOver {T T' : Type} [CommRing T] [Algebra L T] [CommRing T'] [Algebra L T']
    (g : T →+* T') (hg : g.comp (algebraMap L T) = algebraMap L T') :
    specObj L T' ⟶ specObj L T :=
  Over.homMk (Spec.map (CommRingCat.ofHom g)) (by
    change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap L T)) =
      Spec.map (CommRingCat.ofHom (algebraMap L T'))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hg])

theorem specMapOver_specPoint {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    {T T' : Type} [CommRing T] [Algebra L T] [CommRing T'] [Algebra L T']
    (g : T →+* T') (hg : g.comp (algebraMap L T) = algebraMap L T')
    (φ : Γ(G.left, U) →+* T) (hφ : φ.comp (chartBaseMap L U) = algebraMap L T) :
    specMapOver L g hg ≫ specPoint L hU φ hφ =
      specPoint L hU (g.comp φ) (by rw [RingHom.comp_assoc, hφ, hg]) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec =
    Spec.map (CommRingCat.ofHom (g.comp φ)) ≫ hU.fromSpec
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The identity section in chart coordinates: `1 = Spec(ev₀) ≫ fromSpec`. -/
theorem one_left_eq_fromSpec {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) :
    (1 : pointTest L ⟶ G).left = Spec.map (CommRingCat.ofHom
      ((stalkEval L G).comp (G.left.presheaf.germ U _ he).hom)) ≫ hU.fromSpec := by
  have h1t : (closedPoint L ≫ (1 : tangent (closedPoint L) G).1).left =
      (1 : pointTest L ⟶ G).left :=
    congrArg CommaMorphism.left ((mem_tangent _ _).mp (1 : tangent (closedPoint L) G).2)
  have hring : (TrivSqZeroExt.fstHom L L L).toRingHom.comp
      (tangentRingHom L hU he (1 : tangent (closedPoint L) G)) =
      (stalkEval L G).comp (G.left.presheaf.germ U _ he).hom := by
    refine RingHom.ext fun r => ?_
    change (tangentRingHom L hU he 1 r).fst = stalkEval L G ((G.left.presheaf.germ U _ he).hom r)
    rw [← stalkRingHom_germ L hU he, stalkRingHom_fst]
  rw [← h1t, ← hring]
  change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom) ≫
    (1 : tangent (closedPoint L) G).1.left = _
  rw [← liftToAffine_fac L hU (1 : tangent (closedPoint L) G).1
      (tangent_mem_open L he (1 : tangent (closedPoint L) G)),
    ← spec_map_tangentRingHom L hU he (1 : tangent (closedPoint L) G),
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- **The unit as a `T`-point**: `1 = specPoint (algebraMap ∘ ev₀)`. -/
theorem one_eq_specPoint {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    {T : Type} [CommRing T] [Algebra L T]
    (h : ((algebraMap L T).comp ((stalkEval L G).comp (G.left.presheaf.germ U _ he).hom)).comp
      (chartBaseMap L U) = algebraMap L T) :
    (1 : specObj L T ⟶ G) = specPoint L hU
      ((algebraMap L T).comp ((stalkEval L G).comp (G.left.presheaf.germ U _ he).hom)) h := by
  let u : specObj L T ⟶ pointTest L := Over.homMk (specObj L T).hom (Category.comp_id _)
  have hu : (1 : specObj L T ⟶ G) = u ≫ (1 : pointTest L ⟶ G) := by
    rw [Hom.one_def, Hom.one_def, ← Category.assoc, toUnit_unique (u ≫ toUnit _) (toUnit _)]
  rw [hu]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap L T)) ≫ (1 : pointTest L ⟶ G).left =
    Spec.map (CommRingCat.ofHom ((algebraMap L T).comp
      ((stalkEval L G).comp (G.left.presheaf.germ U _ he).hom))) ≫ hU.fromSpec
  rw [one_left_eq_fromSpec L hU he, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- **Points landing in an affine chart** are `specPoint`s. -/
theorem exists_specPoint_eq {G : FieldVariety L} {U : G.left.Opens} (hU : IsAffineOpen U)
    {T : Type} [CommRing T] [Algebra L T] (f : specObj L T ⟶ G)
    (hall : ∀ x, f.left.base x ∈ U) :
    ∃ (ψ : Γ(G.left, U) →+* T) (hψ : ψ.comp (chartBaseMap L U) = algebraMap L T),
      specPoint L hU ψ hψ = f := by
  have hle : (⊤ : (Spec (CommRingCat.of T)).Opens) ≤ f.left ⁻¹ᵁ U := fun x _ => hall x
  let f' : Spec (CommRingCat.of T) ⟶ G.left := f.left
  let ψc : Γ(G.left, U) ⟶ CommRingCat.of T :=
    f'.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom
  have hspec : Spec.map ψc ≫ hU.fromSpec = f' := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec f' hU
      (isAffineOpen_top (Spec (CommRingCat.of T))) hle
    rw [IsAffineOpen.fromSpec_top (X := Spec (CommRingCat.of T)), Scheme.isoSpec_Spec_inv] at h
    change Spec.map (f'.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom) ≫
      hU.fromSpec = f'
    rw [Spec.map_comp, Category.assoc, h, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.id_comp]
  have hψ : ψc.hom.comp (chartBaseMap L U) = algebraMap L T := by
    have h1 : Spec.map (CommRingCat.ofHom (ψc.hom.comp (chartBaseMap L U))) =
        Spec.map (CommRingCat.ofHom (algebraMap L T)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, specMap_chartBaseMap L hU, CommRingCat.ofHom_hom,
        ← Category.assoc, hspec]
      exact Over.w f
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  refine ⟨ψc.hom, hψ, ?_⟩
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom ψc.hom) ≫ hU.fromSpec = f.left
  rw [CommRingCat.ofHom_hom]
  exact hspec

end SpecPoints

section Comultiplication
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
variable (L : IntermediateField ℚ Closure)

set_option maxHeartbeats 1600000 in
/-- **Comultiplication Taylor map** `Φ = m^*` on the identity stalk: `L`-linear, centred, with
geometric denominators, unit laws `Φ(U, 0) = τ(U)`, `Φ(0, V) = τ(V)`, and `Spec Φ` equal to the
product (under `μ`) of the two block Taylor points. -/
theorem exists_comulTaylor (G : FieldVariety L) [GrpObj G] (U : G.left.Opens)
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) {σ : Type}
    (τ : identityStalk L G →+* MvPowerSeries σ L)
    (hb : ∀ c : L, τ (stalkBaseMap L G c) = C c)
    (hcc : ∀ s, constantCoeff (τ s) = stalkEval L G s)
    (hg : ∀ s, τ s ∈ geomSeries (integralClosure ℤ L).toSubring) :
    ∃ Φ : identityStalk L G →+* MvPowerSeries (σ ⊕ σ) L,
      (∀ c : L, Φ (stalkBaseMap L G c) = C c) ∧
      (∀ s, constantCoeff (Φ s) = stalkEval L G s) ∧
      (∀ s, Φ s ∈ geomSeries (integralClosure ℤ L).toSubring) ∧
      (∀ s, killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) (Φ s) = τ s) ∧
      (∀ s, killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ) (Φ s) = τ s) ∧
      ∃ (h₀ : (Φ.comp (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
          algebraMap L (MvPowerSeries (σ ⊕ σ) L))
        (h₁ : (((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp τ).comp
          (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
          algebraMap L (MvPowerSeries (σ ⊕ σ) L))
        (h₂ : (((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp τ).comp
          (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
          algebraMap L (MvPowerSeries (σ ⊕ σ) L)),
        specPoint L hU (Φ.comp (G.left.presheaf.germ U _ he).hom) h₀ =
          lift (specPoint L hU (((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp
              τ).comp (G.left.presheaf.germ U _ he).hom) h₁)
            (specPoint L hU (((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp
              τ).comp (G.left.presheaf.germ U _ he).hom) h₂) ≫ μ[G] := by
  let germU : Γ(G.left, U) →+* identityStalk L G := (G.left.presheaf.germ U _ he).hom
  let O : Subring L := (integralClosure ℤ L).toSubring
  have hden : ∀ x : L, ∃ N : ℕ, N ≠ 0 ∧ (N : L) * x ∈ O := exists_int_mul_mem_integers L
  have hev : ∀ (T : Type) [CommRing T] [Algebra L T],
      ((algebraMap L T).comp ((stalkEval L G).comp germU)).comp (chartBaseMap L U) =
        algebraMap L T := fun T _ _ => RingHom.ext fun c => by
    change algebraMap L T (stalkEval L G (germU (chartBaseMap L U c))) = algebraMap L T c
    rw [germ_chartBaseMap, stalkEval_baseScalar]
  let _ : Algebra L Γ(G.left, U) := (chartBaseMap L U).toAlgebra
  let evU : Γ(G.left, U) →ₐ[L] L :=
    { toRingHom := (stalkEval L G).comp germU
      commutes' := fun c => by
        change stalkEval L G (germU (chartBaseMap L U c)) = c
        rw [germ_chartBaseMap, stalkEval_baseScalar] }
  let τU : Γ(G.left, U) →ₐ[L] MvPowerSeries σ L :=
    { toRingHom := τ.comp germU
      commutes' := fun c => by
        change τ (germU (chartBaseMap L U c)) = algebraMap L _ c
        rw [germ_chartBaseMap, hb, ← MvPowerSeries.c_eq_algebraMap] }
  have hτU : ∀ b, constantCoeff (τU b) = evU b := fun b => hcc _
  let TT := TensorProduct L Γ(G.left, U) Γ(G.left, U)
  let A := Localization.AtPrime (tensorPrime evU)
  let iL : Γ(G.left, U) →+* A :=
    (algebraMap TT A).comp Algebra.TensorProduct.includeLeftRingHom
  let iR : Γ(G.left, U) →+* A :=
    (algebraMap TT A).comp (Algebra.TensorProduct.includeRight : Γ(G.left, U) →ₐ[L] TT).toRingHom
  have hiL : iL.comp (chartBaseMap L U) = algebraMap L A := RingHom.ext fun c => by
    change algebraMap TT A (algebraMap L Γ(G.left, U) c ⊗ₜ 1) = algebraMap L A c
    rw [IsScalarTower.algebraMap_apply L TT A]; rfl
  have hiR : iR.comp (chartBaseMap L U) = algebraMap L A := RingHom.ext fun c => by
    change algebraMap TT A (1 ⊗ₜ algebraMap L Γ(G.left, U) c) = algebraMap L A c
    rw [IsScalarTower.algebraMap_apply L TT A, Algebra.TensorProduct.algebraMap_apply']
  let a1 := specPoint L hU iL hiL
  let a2 := specPoint L hU iR hiR
  let mA : specObj L A ⟶ G := lift a1 a2 ≫ μ[G]
  -- the closed point of `Spec A` maps to the identity
  let eA : A →+* L := tensorEvalLoc evU
  have heA : eA.comp (algebraMap L A) = algebraMap L L := RingHom.ext fun c => by
    change tensorEvalLoc evU (algebraMap L A c) = c
    rw [IsScalarTower.algebraMap_apply L TT A, tensorEvalLoc_algebraMap, AlgHom.commutes]; rfl
  let z := specMapOver L eA heA
  have hz1 : z ≫ a1 = 1 := by
    rw [specMapOver_specPoint, one_eq_specPoint L hU he (hev L)]
    apply specPoint_congr
    refine RingHom.ext fun b => ?_
    change tensorEvalLoc evU (algebraMap TT A (b ⊗ₜ 1)) = stalkEval L G (germU b)
    rw [tensorEvalLoc_algebraMap, tensorEval_tmul, map_one, mul_one]; rfl
  have hz2 : z ≫ a2 = 1 := by
    rw [specMapOver_specPoint, one_eq_specPoint L hU he (hev L)]
    apply specPoint_congr
    refine RingHom.ext fun b => ?_
    change tensorEvalLoc evU (algebraMap TT A (1 ⊗ₜ b)) = stalkEval L G (germU b)
    rw [tensorEvalLoc_algebraMap, tensorEval_tmul, map_one, one_mul]; rfl
  have hzm : z ≫ mA = 1 := by
    change z ≫ lift a1 a2 ≫ μ[G] = 1
    rw [← Category.assoc, comp_lift, hz1, hz2, Hom.one_def, MonObj.lift_comp_one_right]
  have hu1 : (1 : specObj L L ⟶ G).left = (1 : pointTest L ⟶ G).left := by
    rw [one_eq_specPoint L hU he (hev L), one_left_eq_fromSpec L hU he]
    change Spec.map (CommRingCat.ofHom ((algebraMap L L).comp _)) ≫ _ = _
    rw [Algebra.algebraMap_self, RingHom.id_comp]
  have hpt : (Spec.map (CommRingCat.ofHom eA)).base (pointBase L) = IsLocalRing.closedPoint A := by
    apply PrimeSpectrum.ext
    change Ideal.comap eA (pointBase L).asIdeal = IsLocalRing.maximalIdeal A
    rw [Ideal.eq_bot_of_prime (pointBase L).asIdeal]
    exact ker_tensorEvalLoc evU
  have hclosed : mA.left.base (IsLocalRing.closedPoint A) = identityPoint L G := by
    have h1 := congrArg (fun m => m.left.base (pointBase L)) hzm
    change mA.left.base ((Spec.map (CommRingCat.ofHom eA)).base (pointBase L)) =
      (1 : specObj L L ⟶ G).left.base (pointBase L) at h1
    rw [hpt, hu1] at h1
    exact h1
  have hall : ∀ x, mA.left.base x ∈ U := by
    intro x
    have hsp : x ⤳ IsLocalRing.closedPoint A := IsLocalRing.specializes_closedPoint x
    exact (hsp.map mA.left.continuous).mem_open U.isOpen (hclosed ▸ he)
  obtain ⟨ψ, hψ, hψeq⟩ := exists_specPoint_eq L hU mA hall
  let TL := tensorTaylorLoc evU τU hτU
  have hTL : TL.comp (algebraMap L A) = algebraMap L (MvPowerSeries (σ ⊕ σ) L) :=
    RingHom.ext fun c => by
      change tensorTaylorLoc evU τU hτU (algebraMap L A c) = _
      rw [tensorTaylorLoc_algebraMap_base, ← MvPowerSeries.c_eq_algebraMap]
  let ΦU : Γ(G.left, U) →+* MvPowerSeries (σ ⊕ σ) L := TL.comp ψ
  have hΦU : ΦU.comp (chartBaseMap L U) = algebraMap L (MvPowerSeries (σ ⊕ σ) L) := by
    change TL.comp (ψ.comp (chartBaseMap L U)) = _
    rw [hψ, hTL]
  let θ := specMapOver L TL hTL
  have hθm : θ ≫ mA = specPoint L hU ΦU hΦU := by
    rw [← hψeq, specMapOver_specPoint]
  have h₁ : (((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp τ).comp
      germU).comp (chartBaseMap L U) = algebraMap L (MvPowerSeries (σ ⊕ σ) L) :=
    RingHom.ext fun c => by
      change rename _ (τ (germU (chartBaseMap L U c))) = _
      rw [germ_chartBaseMap, hb, rename_C, ← MvPowerSeries.c_eq_algebraMap]
  have h₂ : (((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp τ).comp
      germU).comp (chartBaseMap L U) = algebraMap L (MvPowerSeries (σ ⊕ σ) L) :=
    RingHom.ext fun c => by
      change rename _ (τ (germU (chartBaseMap L U c))) = _
      rw [germ_chartBaseMap, hb, rename_C, ← MvPowerSeries.c_eq_algebraMap]
  have hθ1 : θ ≫ a1 = specPoint L hU (((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp
      τ).comp germU) h₁ := by
    rw [specMapOver_specPoint]
    apply specPoint_congr
    refine RingHom.ext fun b => ?_
    change tensorTaylorLoc evU τU hτU (algebraMap TT A (b ⊗ₜ 1)) = rename _ (τ (germU b))
    rw [tensorTaylorLoc_algebraMap, tensorTaylor_tmul, map_one, map_one, mul_one]; rfl
  have hθ2 : θ ≫ a2 = specPoint L hU (((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp
      τ).comp germU) h₂ := by
    rw [specMapOver_specPoint]
    apply specPoint_congr
    refine RingHom.ext fun b => ?_
    change tensorTaylorLoc evU τU hτU (algebraMap TT A (1 ⊗ₜ b)) = rename _ (τ (germU b))
    rw [tensorTaylorLoc_algebraMap, tensorTaylor_tmul, map_one, map_one, one_mul]; rfl
  have hθlift : θ ≫ mA = lift (specPoint L hU (((rename (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp
      τ).comp germU) h₁) (specPoint L hU (((rename (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp
      τ).comp germU) h₂) ≫ μ[G] := by
    change θ ≫ lift a1 a2 ≫ μ[G] = _
    rw [← Category.assoc, comp_lift, hθ1, hθ2]
  have hτUb : τU.toRingHom.comp (chartBaseMap L U) = algebraMap L (MvPowerSeries σ L) :=
    τU.comp_algebraMap
  -- unit laws
  have hkill : ∀ (e₁ e₂ : σ ↪ σ ⊕ σ),
      (∀ φ : MvPowerSeries σ L, killCompl e₁ (rename e₁ φ) = φ) →
      (∀ φ : MvPowerSeries σ L, killCompl e₁ (rename e₂ φ) = C (constantCoeff φ)) →
      ∀ (hq₁ : (((rename e₁).toRingHom.comp τ).comp germU).comp (chartBaseMap L U) =
          algebraMap L (MvPowerSeries (σ ⊕ σ) L))
        (hq₂ : (((rename e₂).toRingHom.comp τ).comp germU).comp (chartBaseMap L U) =
          algebraMap L (MvPowerSeries (σ ⊕ σ) L)),
      (specPoint L hU ΦU hΦU = lift (specPoint L hU (((rename e₁).toRingHom.comp τ).comp germU) hq₁)
          (specPoint L hU (((rename e₂).toRingHom.comp τ).comp germU) hq₂) ≫ μ[G] ∨
        specPoint L hU ΦU hΦU = lift (specPoint L hU (((rename e₂).toRingHom.comp τ).comp germU) hq₂)
          (specPoint L hU (((rename e₁).toRingHom.comp τ).comp germU) hq₁) ≫ μ[G]) →
      (killCompl e₁).toRingHom.comp ΦU = τU.toRingHom := by
    intro e₁ e₂ hself hother hq₁ hq₂ hor
    let k := (killCompl (R := L) e₁).toRingHom
    have hk : k.comp (algebraMap L (MvPowerSeries (σ ⊕ σ) L)) = algebraMap L (MvPowerSeries σ L) :=
      (killCompl (R := L) e₁).comp_algebraMap
    have hP1 : specMapOver L k hk ≫ specPoint L hU (((rename e₁).toRingHom.comp τ).comp germU) hq₁ =
        specPoint L hU τU.toRingHom hτUb := by
      rw [specMapOver_specPoint]
      apply specPoint_congr
      refine RingHom.ext fun b => ?_
      exact hself _
    have hP2 : specMapOver L k hk ≫ specPoint L hU (((rename e₂).toRingHom.comp τ).comp germU) hq₂ =
        1 := by
      rw [specMapOver_specPoint, one_eq_specPoint L hU he (hev _)]
      apply specPoint_congr
      refine RingHom.ext fun b => ?_
      change killCompl e₁ (rename e₂ (τ (germU b))) =
        algebraMap L (MvPowerSeries σ L) (stalkEval L G (germU b))
      rw [hother, hcc, ← MvPowerSeries.c_eq_algebraMap]
    have hmain : specMapOver L k hk ≫ specPoint L hU ΦU hΦU = specPoint L hU τU.toRingHom hτUb := by
      rcases hor with h | h
      · rw [h, ← Category.assoc, comp_lift, hP1, hP2, Hom.one_def, MonObj.lift_comp_one_right]
      · rw [h, ← Category.assoc, comp_lift, hP1, hP2, Hom.one_def, MonObj.lift_comp_one_left]
    exact specPoint_injective L hU _ _ ((specMapOver_specPoint L hU k hk ΦU hΦU).symm.trans hmain)
  have hspecΦ : specPoint L hU ΦU hΦU = lift (specPoint L hU (((rename (Function.Embedding.inl :
      σ ↪ σ ⊕ σ)).toRingHom.comp τ).comp germU) h₁) (specPoint L hU (((rename
      (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp τ).comp germU) h₂) ≫ μ[G] := by
    rw [← hθm, hθlift]
  have hkill1 : (killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp ΦU = τU.toRingHom :=
    hkill _ _ (fun φ => killCompl_rename_app φ) killCompl_inl_rename_inr h₁ h₂ (Or.inl hspecΦ)
  have hkill2 : (killCompl (Function.Embedding.inr : σ ↪ σ ⊕ σ)).toRingHom.comp ΦU = τU.toRingHom :=
    hkill _ _ (fun φ => killCompl_rename_app φ) killCompl_inr_rename_inl h₂ h₁ (Or.inr hspecΦ)
  -- extend to the stalk
  let _ : Algebra Γ(G.left, U) (identityStalk L G) := germU.toAlgebra
  have hLoc : IsLocalization.AtPrime (identityStalk L G)
      (hU.primeIdealOf ⟨identityPoint L G, he⟩).asIdeal :=
    hU.isLocalization_stalk ⟨identityPoint L G, he⟩
  set p₀ : Ideal Γ(G.left, U) := (hU.primeIdealOf ⟨identityPoint L G, he⟩).asIdeal
  have hccΦU : ∀ r, constantCoeff (ΦU r) = stalkEval L G (germU r) := fun r => by
    rw [← constantCoeff_killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ)]
    change constantCoeff (((killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ)).toRingHom.comp ΦU) r) = _
    rw [hkill1]
    exact hcc _
  have hunit : ∀ r : p₀.primeCompl, IsUnit (stalkEval L G (germU r)) := fun r =>
    (IsLocalization.map_units (identityStalk L G) r).map (stalkEval L G)
  let Φ : identityStalk L G →+* MvPowerSeries (σ ⊕ σ) L :=
    IsLocalization.lift (M := p₀.primeCompl) (g := ΦU) (fun r => by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hccΦU]
      exact hunit r)
  have hΦ_germ : ∀ r, Φ (germU r) = ΦU r := fun r => IsLocalization.lift_eq _ r
  have hΦkill : ∀ (e : σ ↪ σ ⊕ σ), (killCompl e).toRingHom.comp ΦU = τU.toRingHom →
      ∀ s, killCompl e (Φ s) = τ s := by
    intro e he' s
    have hcomp : (killCompl (R := L) e).toRingHom.comp Φ = τ := by
      apply IsLocalization.ringHom_ext p₀.primeCompl
      refine RingHom.ext fun r => ?_
      change killCompl e (Φ (germU r)) = τ (germU r)
      rw [hΦ_germ]
      exact RingHom.congr_fun he' r
    exact RingHom.congr_fun hcomp s
  have hΦcomp : Φ.comp germU = ΦU := RingHom.ext hΦ_germ
  refine ⟨Φ, fun c => ?_, fun s => ?_, fun s => ?_, hΦkill _ hkill1, hΦkill _ hkill2,
    hΦcomp ▸ hΦU, h₁, h₂, ?_⟩
  · rw [← germ_chartBaseMap L U he c]
    change Φ (germU (chartBaseMap L U c)) = C c
    rw [hΦ_germ, MvPowerSeries.c_eq_algebraMap]
    exact RingHom.congr_fun hΦU c
  · rw [← constantCoeff_killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ), hΦkill _ hkill1, hcc]
  · obtain ⟨⟨a, b, hb'⟩, hs⟩ := IsLocalization.surj p₀.primeCompl s
    have hmul : Φ s * ΦU b = ΦU a := by
      rw [← hΦ_germ, ← hΦ_germ, ← map_mul]; exact congrArg Φ hs
    have hb0 : constantCoeff (ΦU b) ≠ 0 := by
      rw [hccΦU]; exact (hunit ⟨b, hb'⟩).ne_zero
    have heq : Φ s = ΦU a * (ΦU b)⁻¹ := by
      rw [← hmul, mul_assoc, MvPowerSeries.mul_inv_cancel _ hb0, mul_one]
    have hgeom : ∀ r, ΦU r ∈ geomSeries O := fun r =>
      tensorTaylorLoc_mem_geomSeries O hden evU τU hτU (fun b => hg _) (ψ r)
    rw [heq]
    exact Subring.mul_mem _ (hgeom a) (inv_mem_geomSeries O hden (hgeom b) hb0)
  · rw [specPoint_congr L hU _ hΦU hΦcomp]
    exact hspecΦ

end Comultiplication

section RescaleSubst
variable {K : Type*} [Field K] [CharZero K] {σ τ : Type*}

theorem rescale_subst_comm' [Finite σ] {P : σ → MvPowerSeries τ K}
    (hP0 : ∀ i, constantCoeff (P i) = 0) (M : ℕ) (hM : M ≠ 0) (φ : MvPowerSeries σ K) :
    rescale (fun _ => (M : K)) (MvPowerSeries.subst P φ) =
      MvPowerSeries.subst (fun i => C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i))
        (rescale (fun _ => (M : K)) φ) := by
  have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hP'0 : ∀ i, constantCoeff (C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i)) = 0 :=
    fun i => by rw [map_mul, constantCoeff_rescale_const, hP0 i, mul_zero]
  have hsub1 := MvPowerSeries.hasSubst_of_constantCoeff_zero hP0
  have hsub2 := MvPowerSeries.hasSubst_of_constantCoeff_zero hP'0
  ext d
  rw [coeff_rescale_const, MvPowerSeries.coeff_subst hsub1, MvPowerSeries.coeff_subst hsub2]
  have hterm : ∀ e : σ →₀ ℕ,
      (M : K) ^ d.degree * (coeff e φ • coeff d (e.prod fun i k => P i ^ k)) =
        coeff e (rescale (fun _ => (M : K)) φ) •
          coeff d (e.prod fun i k => (C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i)) ^ k) := by
    intro e
    have hprod : (e.prod fun i k => (C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i)) ^ k) =
        C ((M : K)⁻¹ ^ e.degree) * rescale (fun _ => (M : K)) (e.prod fun i k => P i ^ k) := by
      simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      congr 2
      exact Finset.prod_pow_eq_pow_sum e.support (fun x => e x) (M : K)⁻¹
    rw [hprod, coeff_C_mul, coeff_rescale_const, coeff_rescale_const, smul_eq_mul, smul_eq_mul]
    have : (M : K) ^ e.degree * ((M : K)⁻¹ ^ e.degree * ((M : K) ^ d.degree *
        coeff d (e.prod fun i k => P i ^ k))) =
        (M : K) ^ d.degree * coeff d (e.prod fun i k => P i ^ k) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hMK, one_pow, one_mul]
    linear_combination coeff e φ * this.symm
  rw [← smul_eq_mul, smul_finsum' ((M : K) ^ d.degree) (MvPowerSeries.coeff_subst_finite hsub1 φ d)]
  exact finsum_congr fun e => (smul_eq_mul _ _).trans (hterm e)

omit [CharZero K] in
theorem killCompl_rescale (e : σ ↪ τ) (a : K) (φ : MvPowerSeries τ K) :
    killCompl e (rescale (fun _ => a) φ) = rescale (fun _ => a) (killCompl e φ) := by
  ext x
  rw [coeff_killCompl, coeff_rescale_const, coeff_rescale_const, coeff_killCompl,
    Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]

omit [CharZero K] in
theorem rescale_X_const (a : K) (i : σ) :
    rescale (fun _ => a) (X i : MvPowerSeries σ K) = C a * X i := by
  classical
  ext x
  rw [coeff_rescale_const, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · rw [mul_zero, mul_zero]

end RescaleSubst

section FormalGroupLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
variable (L : IntermediateField ℚ Closure)

set_option maxHeartbeats 800000 in
/-- **Integral formal group law** of a group variety `G` in stalk Taylor coordinates `T`:
there are `M ≠ 0` and `F(U, V) ∈ 𝒪_L⟦U, V⟧ⁿ` with `F(0) = 0`, `F(U, 0) = U`, `F(0, V) = V`, such
that the comultiplication `Φ = m^*` satisfies `Φ(s)(M·) = T.τ(s)(M·) ∘ F`. -/
theorem exists_integral_formalGroupLaw (G : FieldVariety L) [GrpObj G] (U : G.left.Opens)
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U) {n : ℕ} (T : StalkTaylor L G n) :
    ∃ (M : ℕ) (F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) L)
      (Φ : identityStalk L G →+* MvPowerSeries (Fin n ⊕ Fin n) L),
      M ≠ 0 ∧
      (∀ i, F i ∈ intSeries (integralClosure ℤ L).toSubring) ∧
      (∀ i, constantCoeff (F i) = 0) ∧
      (∀ i, killCompl (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n) (F i) = X i) ∧
      (∀ i, killCompl (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n) (F i) = X i) ∧
      (∀ s, rescale (fun _ => (M : L)) (Φ s) =
        MvPowerSeries.subst F (rescale (fun _ => (M : L)) (T.τ s))) ∧
      ∃ (h₀ : (Φ.comp (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
          algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L))
        (h₁ : (((rename (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp T.τ).comp
          (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
          algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L))
        (h₂ : (((rename (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp T.τ).comp
          (G.left.presheaf.germ U _ he).hom).comp (chartBaseMap L U) =
          algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L)),
        specPoint L hU (Φ.comp (G.left.presheaf.germ U _ he).hom) h₀ =
          lift (specPoint L hU (((rename (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp
              T.τ).comp (G.left.presheaf.germ U _ he).hom) h₁)
            (specPoint L hU (((rename (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp
              T.τ).comp (G.left.presheaf.germ U _ he).hom) h₂) ≫ μ[G] := by
  let O : Subring L := (integralClosure ℤ L).toSubring
  have hden : ∀ x : L, ∃ N : ℕ, N ≠ 0 ∧ (N : L) * x ∈ O := exists_int_mul_mem_integers L
  obtain ⟨Φ, hΦb, hΦcc, hΦg, hΦl, hΦr, hspec⟩ :=
    exists_comulTaylor L G U hU he T.τ T.base T.cc T.geom
  let F₀ : Fin n → MvPowerSeries (Fin n ⊕ Fin n) L := fun i =>
    Φ (T.x i) - C (stalkEval L G (T.x i))
  have hF₀cc : ∀ i, constantCoeff (F₀ i) = 0 := fun i => by
    simp only [F₀, map_sub, hΦcc, constantCoeff_C, sub_self]
  have hF₀g : ∀ i, F₀ i ∈ geomSeries O := fun i =>
    Subring.sub_mem _ (hΦg _) (C_mem_geomSeries O hden _)
  have hkillF : ∀ (e : Fin n ↪ Fin n ⊕ Fin n), (∀ s, killCompl e (Φ s) = T.τ s) →
      ∀ i, killCompl e (F₀ i) = X i := by
    intro e hk i
    simp only [F₀, map_sub, hk, T.x_eq, killCompl_C]
    ring
  have hlin : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j : Fin n ⊕ Fin n,
      coeff (Finsupp.single j 1) (F₀ i) ∈ O := by
    intro i _ j
    have key : ∀ (e : Fin n ↪ Fin n ⊕ Fin n) (k : Fin n), killCompl e (F₀ i) = X i →
        coeff (Finsupp.single (e k) 1) (F₀ i) ∈ O := by
      intro e k hk
      classical
      rw [← Finsupp.embDomain_single, ← coeff_killCompl, hk, coeff_X]
      split_ifs
      · exact O.one_mem
      · exact O.zero_mem
    rcases j with k | k
    · exact key Function.Embedding.inl k (hkillF _ hΦl i)
    · exact key Function.Embedding.inr k (hkillF _ hΦr i)
  obtain ⟨M, hM, hMF⟩ := exists_rescale_inv_intSeries O Finset.univ
    (fun i _ => hF₀g i) (fun i _ => hF₀cc i) hlin
  have hMK : (M : L) ≠ 0 := Nat.cast_ne_zero.mpr hM
  let F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) L := fun i =>
    C ((M : L)⁻¹) * rescale (fun _ => (M : L)) (F₀ i)
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hF₀cc
  -- Φ = subst F₀ ∘ τ by the extension principle
  have hΦsubst : Φ = (MvPowerSeries.substAlgHom hsub).toRingHom.comp T.τ := by
    have hsubcc : ∀ s, constantCoeff (MvPowerSeries.subst F₀ (T.τ s)) = stalkEval L G s := by
      intro s
      have hdecomp : T.τ s = C (stalkEval L G s) + (T.τ s - C (stalkEval L G s)) := by ring
      rw [hdecomp, ← MvPowerSeries.coe_substAlgHom hsub, map_add, MvPowerSeries.coe_substAlgHom,
        MvPowerSeries.subst_C, map_add, constantCoeff_C,
        MvPowerSeries.constantCoeff_subst_eq_zero hsub hF₀cc
          (by rw [map_sub, T.cc, constantCoeff_C, sub_self]), add_zero]
    refine T.ext Φ _ hΦb (fun c => ?_) hΦcc (fun s => ?_) (fun i => ?_)
    · change MvPowerSeries.substAlgHom hsub (T.τ (stalkBaseMap L G c)) = C c
      rw [T.base, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C]
    · change constantCoeff (MvPowerSeries.substAlgHom hsub (T.τ s)) = _
      rw [MvPowerSeries.coe_substAlgHom]
      exact hsubcc s
    · change Φ (T.x i) = MvPowerSeries.substAlgHom hsub (T.τ (T.x i))
      rw [T.x_eq, map_add, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C,
        MvPowerSeries.subst_X hsub]
      simp only [F₀]
      ring
  refine ⟨M, F, Φ, hM, fun i => hMF i (Finset.mem_univ i), fun i => ?_, fun i => ?_, fun i => ?_,
    fun s => ?_, hspec⟩
  · simp only [F, map_mul, constantCoeff_rescale_const, hF₀cc i, mul_zero]
  · simp only [F, map_mul, killCompl_C, killCompl_rescale, hkillF _ hΦl i, rescale_X_const]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hMK, map_one, one_mul]
  · simp only [F, map_mul, killCompl_C, killCompl_rescale, hkillF _ hΦr i, rescale_X_const]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hMK, map_one, one_mul]
  · rw [hΦsubst]
    change rescale (fun _ => (M : L)) (MvPowerSeries.substAlgHom hsub (T.τ s)) = _
    rw [MvPowerSeries.coe_substAlgHom, rescale_subst_comm' hF₀cc M hM]

end FormalGroupLaw

section FormalGroupLawD0
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

local notation "D0" => arithObject A d L 0

/-- The exported Stage B Taylor coordinates on `D_0`. -/
def arithStalkTaylor : StalkTaylor L D0
    (stalkTaylorDim L D0 (arithmetic_smooth A d L 0) (originOpen A d L 0)
      (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)) :=
  stalkTaylor L D0 (arithmetic_smooth A d L 0) (originOpen A d L 0)
    (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)

/-- **The integral formal group law of `D_0`** in the exported Stage B coordinates `τ`:
`F(U, V) ∈ 𝒪_L⟦U, V⟧ⁿ`, `F(U, 0) = U`, `F(0, V) = V`, `m^* = F ∘ τ` after rescaling by `M`. -/
theorem arith_integral_formalGroupLaw :
    let n := stalkTaylorDim L D0 (arithmetic_smooth A d L 0) (originOpen A d L 0)
      (originOpen_affine A d L 0) (identity_mem_originOpen A d L 0)
    ∃ (M : ℕ) (F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) L)
      (Φ : identityStalk L D0 →+* MvPowerSeries (Fin n ⊕ Fin n) L),
      M ≠ 0 ∧
      (∀ i, F i ∈ intSeries (integralClosure ℤ L).toSubring) ∧
      (∀ i, constantCoeff (F i) = 0) ∧
      (∀ i, killCompl (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n) (F i) = X i) ∧
      (∀ i, killCompl (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n) (F i) = X i) ∧
      (∀ s, rescale (fun _ => (M : L)) (Φ s) =
        MvPowerSeries.subst F (rescale (fun _ => (M : L)) ((arithStalkTaylor A d L).τ s))) ∧
      ∃ (h₀ : (Φ.comp ((D0).left.presheaf.germ (originOpen A d L 0) _
            (identity_mem_originOpen A d L 0)).hom).comp (chartBaseMap L (originOpen A d L 0)) =
          algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L))
        (h₁ : (((rename (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp
            (arithStalkTaylor A d L).τ).comp ((D0).left.presheaf.germ (originOpen A d L 0) _
            (identity_mem_originOpen A d L 0)).hom).comp (chartBaseMap L (originOpen A d L 0)) =
          algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L))
        (h₂ : (((rename (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp
            (arithStalkTaylor A d L).τ).comp ((D0).left.presheaf.germ (originOpen A d L 0) _
            (identity_mem_originOpen A d L 0)).hom).comp (chartBaseMap L (originOpen A d L 0)) =
          algebraMap L (MvPowerSeries (Fin n ⊕ Fin n) L)),
        specPoint L (originOpen_affine A d L 0) (Φ.comp ((D0).left.presheaf.germ
            (originOpen A d L 0) _ (identity_mem_originOpen A d L 0)).hom) h₀ =
          lift (specPoint L (originOpen_affine A d L 0) (((rename (Function.Embedding.inl :
              Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp (arithStalkTaylor A d L).τ).comp
              ((D0).left.presheaf.germ (originOpen A d L 0) _
                (identity_mem_originOpen A d L 0)).hom) h₁)
            (specPoint L (originOpen_affine A d L 0) (((rename (Function.Embedding.inr :
              Fin n ↪ Fin n ⊕ Fin n)).toRingHom.comp (arithStalkTaylor A d L).τ).comp
              ((D0).left.presheaf.germ (originOpen A d L 0) _
                (identity_mem_originOpen A d L 0)).hom) h₂) ≫ μ[D0] :=
  exists_integral_formalGroupLaw L D0 (originOpen A d L 0) (originOpen_affine A d L 0)
    (identity_mem_originOpen A d L 0) (arithStalkTaylor A d L)

end FormalGroupLawD0

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
