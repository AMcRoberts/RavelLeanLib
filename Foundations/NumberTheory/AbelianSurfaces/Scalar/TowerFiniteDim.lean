/- Ravel Project, various models
Unconditional local finiteness of the `L`-rational isogeny tower `D_n = arithObject A d L n`
and unconditional finite-dimensionality of its tangent spaces `T_0(D_n)`.

1. **Field-extension descent of finite type (`finiteType_of_field_pushout`)**:
   If `K →+* F` is a field extension and `IsPushout (K → F) (K → R) (F → S) (R → S)` in
   `CommRingCat` with `(F → S).FiniteType`, then `(K → R).FiniteType`.
2. **Chart-by-chart local finite type (`arithBase_locallyOfFiniteType`)**:
   Each geometric chart `Spec (geoRing A d L n U)` is open in the proper `Closure`-scheme
   `closedOrbit A d H n` (`orbit_proper`), so `geoCoeff` is `RingHom.FiniteType`; by
   `scalar_square` and `finiteType_of_field_pushout`, `arithCoeff` is `RingHom.FiniteType`.
3. **Global local finite type (`arithObject_locallyOfFiniteType`)**:
   The open cover `{fieldIn A d L n U}` of `fieldModel A d L n` transfers `LocallyOfFiniteType`
   to `(arithObject A d L n).hom` for every `n : ℕ`.
4. **Unconditional finite-dimensionality (`isogenyTangent_finite`)**:
   Instantiating `TangentFiniteDim.tangent_finite_of_locallyOfFiniteType` yields
   `Module.Finite L (Additive (isogenyTangent L A d n))` for every `n : ℕ`, with constant
   dimension `finrank_L T_0(D_n) = finrank_L T_0(D_0)` (`isogenyTangent_finrank_eq`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TangentFiniteDim
import Mathlib.RingTheory.TensorProduct.Basic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped TensorProduct CategoryTheory.MonObj
noncomputable section

section FieldDescentFiniteType

/-- Given a field extension `K →+* F` and a pushout square in `CommRingCat`
`K → F`, `K → R`, `F → S`, `R → S`, if `F → S` is of finite type, then `K → R` is of
finite type. -/
theorem finiteType_of_field_pushout {K F R S : Type} [Field K] [Field F] [CommRing R] [CommRing S]
    {i : K →+* F} {a : K →+* R} {b : F →+* S} {j : R →+* S}
    (hp : IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom a)
      (CommRingCat.ofHom b) (CommRingCat.ofHom j))
    (hft : b.FiniteType) : a.FiniteType := by
  classical
  let : Algebra K F := i.toAlgebra
  let : Algebra K R := a.toAlgebra
  let : Algebra F S := b.toAlgebra
  let : Algebra K S := (b.comp i).toAlgebra
  have : IsScalarTower K F S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let inl : CommRingCat.of F ⟶ CommRingCat.of (F ⊗[K] R) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : F →+* F ⊗[K] R)
  let inr : CommRingCat.of R ⟶ CommRingCat.of (F ⊗[K] R) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := F) (B := R)).toRingHom
  have hsq : CommRingCat.ofHom i ≫ inl = CommRingCat.ofHom a ≫ inr := by
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro x
    change (i x) ⊗ₜ[K] (1 : R) = (1 : F) ⊗ₜ[K] (a x)
    have h1 : i x = x • (1 : F) := by change i x = i x * 1; rw [mul_one]
    have h2 : a x = x • (1 : R) := by change a x = a x * 1; rw [mul_one]
    rw [h1, h2, TensorProduct.smul_tmul]
  let invHom : S →+* F ⊗[K] R := (hp.desc inl inr hsq).hom
  have hinv_b (f : F) : invHom (b f) = f ⊗ₜ[K] (1 : R) :=
    congrArg (fun u => u.hom f) (hp.inl_desc inl inr hsq)
  have hinv_j (r : R) : invHom (j r) = (1 : F) ⊗ₜ[K] r :=
    congrArg (fun u => u.hom r) (hp.inr_desc inl inr hsq)
  -- Express a finite generating set `T` of `S` over `F` using finitely many elements of `R`.
  have hftAlg : Algebra.FiniteType F S := hft
  obtain ⟨T, hT⟩ := hftAlg.out
  have tensor_fin (t : F ⊗[K] R) : ∃ U : Finset R,
      t ∈ Submodule.span K { z : F ⊗[K] R | ∃ (f : F) (r : R), r ∈ U ∧ z = f ⊗ₜ[K] r } := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅, Submodule.zero_mem _⟩
    | tmul f r =>
      exact ⟨{r}, Submodule.subset_span ⟨f, r, Finset.mem_singleton_self r, rfl⟩⟩
    | add x y hx hy =>
      obtain ⟨U₁, hU₁⟩ := hx
      obtain ⟨U₂, hU₂⟩ := hy
      refine ⟨U₁ ∪ U₂, Submodule.add_mem _ ?_ ?_⟩
      · exact Submodule.span_mono (by rintro z ⟨f, r, hr, rfl⟩; exact ⟨f, r, Finset.mem_union_left _ hr, rfl⟩) hU₁
      · exact Submodule.span_mono (by rintro z ⟨f, r, hr, rfl⟩; exact ⟨f, r, Finset.mem_union_right _ hr, rfl⟩) hU₂
  choose U hU using fun s : T => tensor_fin (invHom s.1)
  let G : Finset R := Finset.univ.biUnion U
  let R₀ : Subalgebra K R := Algebra.adjoin K (G : Set R)
  -- `M` is the `K`-submodule spanned by `{ f ⊗ r | f : F, r ∈ R₀ }`, which is an `F`-subalgebra.
  let M : Submodule K (F ⊗[K] R) :=
    Submodule.span K { z : F ⊗[K] R | ∃ (f : F) (r : R), r ∈ R₀ ∧ z = f ⊗ₜ[K] r }
  have hM_mul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨f₁, r₁, hr₁, rfl⟩ := hx'
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y' hy' =>
        obtain ⟨f₂, r₂, hr₂, rfl⟩ := hy'
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.subset_span ⟨f₁ * f₂, r₁ * r₂, R₀.mul_mem hr₁ hr₂, rfl⟩
      | zero => rw [mul_zero]; exact M.zero_mem
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact M.add_mem hy₁ hy₂
      | smul c y₁ _ hy₁ => rw [mul_smul_comm]; exact M.smul_mem c hy₁
    | zero => intro y _; rw [zero_mul]; exact M.zero_mem
    | add x₁ x₂ _ _ hx₁ hx₂ => intro y hy; rw [add_mul]; exact M.add_mem (hx₁ y hy) (hx₂ y hy)
    | smul c x₁ _ hx₁ => intro y hy; rw [smul_mul_assoc]; exact M.smul_mem c (hx₁ y hy)
  let S₀ : Subalgebra F S :=
    { carrier := { s | invHom s ∈ M }
      mul_mem' := fun {x y} hx hy => by
        change invHom (x * y) ∈ M
        rw [map_mul]
        exact hM_mul _ hx _ hy
      add_mem' := fun {x y} hx hy => by
        change invHom (x + y) ∈ M
        rw [map_add]
        exact M.add_mem hx hy
      algebraMap_mem' := fun f => by
        change invHom (b f) ∈ M
        rw [hinv_b]
        exact Submodule.subset_span ⟨f, 1, R₀.one_mem, rfl⟩ }
  have hT_sub : (T : Set S) ⊆ (S₀ : Set S) := by
    intro s hs
    change invHom s ∈ M
    refine Submodule.span_mono ?_ (hU ⟨s, hs⟩)
    rintro z ⟨f, r, hr, rfl⟩
    exact ⟨f, r, Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, hr⟩), rfl⟩
  have hS₀_top : S₀ = ⊤ := eq_top_iff.mpr (hT ▸ Algebra.adjoin_le hT_sub)
  -- Pick a `K`-linear retraction `lam : F →ₗ[K] K` with `lam 1 = 1`.
  obtain ⟨lam, hlam⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap K F) (LinearMap.ker_eq_bot.mpr (RingHom.injective i))
  have hlam1 : lam 1 = 1 := by
    have h := LinearMap.congr_fun hlam (1 : K)
    change lam (i 1) = 1 at h
    rwa [map_one] at h
  -- Project `F ⊗[K] R →ₗ[K] R` by `f ⊗ r ↦ lam f • r`.
  let proj : F ⊗[K] R →ₗ[K] R :=
    TensorProduct.lift
      { toFun := fun f => (lam f) • LinearMap.id
        map_add' := fun f₁ f₂ => by ext r; simp [map_add, add_smul]
        map_smul' := fun c f => by ext r; simp [map_smul, mul_smul] }
  have hproj_tmul (f : F) (r : R) : proj (f ⊗ₜ[K] r) = lam f • r := rfl
  have hproj_M : ∀ t ∈ M, proj t ∈ R₀ := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, r, hr, rfl⟩ := hx
      rw [hproj_tmul]
      exact R₀.smul_mem hr (lam f)
    | zero => rw [map_zero]; exact R₀.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact R₀.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact R₀.smul_mem hx c
  have hR₀_top : R₀ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have hmem : invHom (j r) ∈ M := by
      have : j r ∈ S₀ := hS₀_top.symm ▸ Algebra.mem_top
      exact this
    rw [hinv_j] at hmem
    have hpr := hproj_M _ hmem
    rwa [hproj_tmul, hlam1, one_smul] at hpr
  exact ⟨G, hR₀_top⟩

end FieldDescentFiniteType

section ArithLocallyFiniteType
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- Each affine chart `arithChart A d L n U` is locally of finite type over `Spec L`. -/
theorem arithBase_locallyOfFiniteType (n : ℕ) (U : QBox A) :
    LocallyOfFiniteType (arithBase A d L n U) := by
  have : IsProper (orbitBase A d L.fixingSubgroup n) :=
    orbit_proper A d L.fixingSubgroup n
  have : LocallyOfFiniteType (boxMap A d L.fixingSubgroup n (extendBox A U) ≫
      orbitBase A d L.fixingSubgroup n) := inferInstance
  have hgeo_lft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (geoCoeff A d L n U))) := by
    rw [geo_base]
    infer_instance
  have hgeo_ft : (geoCoeff A d L n U).FiniteType := by
    have h1 := LocallyOfFiniteType.finiteType_appLE
      (Spec.map (CommRingCat.ofHom (geoCoeff A d L n U)))
      (isAffineOpen_top (Spec (CommRingCat.of Closure)))
      (isAffineOpen_top (Spec (CommRingCat.of (geoRing A d L n U)))) le_top
    have hnat : (Scheme.ΓSpecIso (CommRingCat.of Closure)).inv ≫
        (Spec.map (CommRingCat.ofHom (geoCoeff A d L n U))).appLE ⊤ ⊤ le_top ≫
        (Scheme.ΓSpecIso (CommRingCat.of (geoRing A d L n U))).hom =
        CommRingCat.ofHom (geoCoeff A d L n U) := by
      change (Scheme.ΓSpecIso _).inv ≫ (Spec.map _).appTop ≫ (Scheme.ΓSpecIso _).hom = _
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h2 : ((Scheme.ΓSpecIso (CommRingCat.of Closure)).inv).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of Closure)).commRingCatIsoToRingEquiv.symm.surjective
    have h3 : ((Scheme.ΓSpecIso (CommRingCat.of (geoRing A d L n U))).hom).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of (geoRing A d L n U))).commRingCatIsoToRingEquiv.surjective
    have hcomp := h3.comp (h1.comp h2)
    have heq : ((Scheme.ΓSpecIso (CommRingCat.of (geoRing A d L n U))).hom).hom.comp
        (((Spec.map (CommRingCat.ofHom (geoCoeff A d L n U))).appLE ⊤ ⊤ le_top).hom.comp
          ((Scheme.ΓSpecIso (CommRingCat.of Closure)).inv).hom) = geoCoeff A d L n U :=
      congrArg CommRingCat.Hom.hom hnat
    rwa [heq] at hcomp
  have harith_ft : (arithCoeff A d L n U).FiniteType :=
    finiteType_of_field_pushout (scalar_square A d L n U) hgeo_ft
  exact HasRingHomProperty.Spec_iff.mpr harith_ft

/-- **Unconditional local finite type of `D_n = arithObject A d L n` over `Spec L`.** -/
instance arithObject_locallyOfFiniteType (n : ℕ) :
    LocallyOfFiniteType (arithObject A d L n).hom := by
  let 𝒰 : (arithObject A d L n).left.OpenCover :=
    Scheme.Cover.mkOfCovers (QBox A) (fun U => arithChart A d L n U)
      (fun U => fieldIn A d L n U)
      (fun x => by
        obtain ⟨U, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (fieldDiagram A d L n) x
        exact ⟨U, y, hy⟩)
      (fun U => inferInstance)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) 𝒰).mpr
  intro U
  have hcomp : 𝒰.f U ≫ (arithObject A d L n).hom = arithBase A d L n U :=
    colimit.ι_desc (fieldCocone A d L n) U
  rw [hcomp]
  exact arithBase_locallyOfFiniteType A d L n U

end ArithLocallyFiniteType

section TowerTangentFinite
attribute [local instance] tangentModule
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **Unconditional finite-dimensionality of `T_0(D_n)` over `L`.** -/
theorem isogenyTangent_finite (n : ℕ) :
    Module.Finite L (Additive (isogenyTangent L A d n)) :=
  tangent_finite_of_locallyOfFiniteType L (G := arithObject A d L n)

/-- **Constant tangent dimension along the `L`-rational isogeny tower.** -/
theorem isogenyTangent_finrank_eq (eq : L.fixingSubgroup = principalFrame A d.basis) (n : ℕ) :
    Module.finrank L (Additive (isogenyTangent L A d n)) =
      Module.finrank L (Additive (isogenyTangent L A d 0)) :=
  (isogenyDifferentialEquiv A d L n eq).symm.finrank_eq

end TowerTangentFinite

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
