/- Ravel Project, various models
The differential of `arithIsogeny : D 0 ⟶ D n` is an `L`-linear isomorphism
`T_0(D_0) ≃ₗ[L] T_0(D_n)`, inverted up to `p^n` by the descended back map.

Two ingredients:
1. Descending the `p^n` composite identities `arithIsogeny ≫ v = [p^n]` and
   `v ≫ arithIsogeny = [p^n]` from `closedOrbit` down to `D` via `compareMap`.
2. Giving `Additive (tangent (closedPoint L) G)` its `L`-vector-space structure
   for any `GrpObj G` over `Spec L`, using `TrivSqZeroExt L (L × L)` and
   factoring through a single affine open around the identity. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IsogenyDifferential
import Mathlib.AlgebraicGeometry.AffineScheme
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section TowerComposite
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
local notation "H" => L.fixingSubgroup
local notation "Y" => closedOrbit A d (H)
local notation "D" => arithObject A d L
local notation "q" => forwardOver A d (H)

theorem compareMap_id (r : ℕ) :
    compareMap A d L (𝟙 ((D) r)) = 𝟙 ((Y) r) := by
  unfold compareMap
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

theorem compareMap_comp {r m k : ℕ} (f : (D) r ⟶ (D) m) (g : (D) m ⟶ (D) k) :
    compareMap A d L (f ≫ g) = compareMap A d L f ≫ compareMap A d L g := by
  unfold compareMap
  simp [Category.assoc]

theorem compareMap_mul {r m : ℕ} (f g : (D) r ⟶ (D) m) :
    compareMap A d L (f * g) = compareMap A d L f * compareMap A d L g := by
  unfold compareMap
  rw [Functor.map_mul, comparison_mul, MonObj.comp_mul]

theorem compareMap_one {r m : ℕ} :
    compareMap A d L (1 : (D) r ⟶ (D) m) = (1 : (Y) r ⟶ (Y) m) := by
  have h := compareMap_mul A d L (1 : (D) r ⟶ (D) m) 1
  rw [one_mul] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

def compareMapMonHom (r m : ℕ) : ((D) r ⟶ (D) m) →* ((Y) r ⟶ (Y) m) where
  toFun := compareMap A d L
  map_one' := compareMap_one A d L
  map_mul' := compareMap_mul A d L

theorem compareMap_pow (r k : ℕ) :
    compareMap A d L ((𝟙 ((D) r)) ^ k) = (𝟙 ((Y) r)) ^ k := by
  change compareMapMonHom A d L r r ((𝟙 ((D) r)) ^ k) = _
  rw [map_pow]
  exact congrArg (· ^ k) (compareMap_id A d L r)

theorem compareMap_injective {r m : ℕ} {f g : (D) r ⟶ (D) m}
    (h : compareMap A d L f = compareMap A d L g) : f = g := by
  unfold compareMap at h
  have h1 : (Over.pullback (fieldExtension L)).map f ≫ (geometricComparison A d L m).hom =
      (Over.pullback (fieldExtension L)).map g ≫ (geometricComparison A d L m).hom := by
    have := congrArg ((geometricComparison A d L r).hom ≫ ·) h
    simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using this
  rw [comparison_natural, comparison_natural] at h1
  exact (testEquiv A d L m ((D) r)).injective (Subtype.ext h1)

theorem compareMap_arithIsogeny (n : ℕ) :
    compareMap A d L (arithIsogeny A d L n) = geoIsogeny A d (H) n := by
  unfold compareMap
  rw [comparison_natural]
  have h := lift_isogeny A d L n (𝟙 ((D) 0))
  rw [Category.id_comp] at h
  have ec : baseLift A d L 0 ((D) 0) (𝟙 _) = (geometricComparison A d L 0).hom :=
    (groupBaseIso_eval A d L 0).symm
  rw [h, ec, Iso.inv_hom_id_assoc]

/-- The descended back map `D n ⟶ D 0` inverts `arithIsogeny A d L n` up to `p^n`
on both sides. -/
theorem arithIsogeny_back_pair (n : ℕ) (eq : H = principalFrame A d.basis) :
    ∃ (v : (D) n ⟶ (D) 0), IsMonHom v ∧
      arithIsogeny A d L n ≫ v = (𝟙 ((D) 0)) ^ (p ^ n) ∧
      v ≫ arithIsogeny A d L n = (𝟙 ((D) n)) ^ (p ^ n) := by
  have ⟨v, hv, hqv⟩ : ∃ (v : (D) n ⟶ (D) 0), IsMonHom v ∧
      (q) n ≫ compareMap A d L v = ((q) 0) ^ (p ^ n) := by
    have h := arithmetic_back A d L 0 n eq
    have h0 : 0 + n = n := Nat.zero_add n
    rwa [h0] at h
  have := hv
  have : EffectiveEpi (q 0).left := quotient_effective A d (H) 0
  have : EffectiveEpi (q n).left := quotient_effective A d (H) n
  have : Epi (q 0) := Over.epi_of_epi_left _
  have : Epi (q n) := Over.epi_of_epi_left _
  have hqg : (q 0) ≫ geoIsogeny A d (H) n = q n :=
    Over.OverMorphism.ext (geo_factor A d (H) n)
  refine ⟨v, hv, ?_, ?_⟩
  · apply compareMap_injective A d L
    rw [compareMap_comp, compareMap_arithIsogeny, compareMap_pow]
    apply (cancel_epi (q 0)).mp
    rw [← Category.assoc, hqg, hqv, MonObj.comp_pow, Category.comp_id]
  · apply compareMap_injective A d L
    rw [compareMap_comp, compareMap_arithIsogeny, compareMap_pow]
    apply (cancel_epi (q n)).mp
    rw [← Category.assoc, hqv, MonObj.pow_comp, hqg, MonObj.comp_pow, Category.comp_id]

end TowerComposite

section TangentVectorSpace
set_option backward.isDefEq.respectTransparency true
variable (L : IntermediateField ℚ Closure)

/-- Every prime ideal of `TrivSqZeroExt L M` over a field `L` is the kernel of `fst`. -/
theorem primeSpectrum_trivSqZeroExt_subsingleton (M : Type*) [AddCommGroup M] [Module L M]
    [Module Lᵐᵒᵖ M] [IsCentralScalar L M] :
    Subsingleton (PrimeSpectrum (TrivSqZeroExt L M)) := by
  refine ⟨fun P Q => ?_⟩
  ext x
  have hker (R : PrimeSpectrum (TrivSqZeroExt L M)) (y : TrivSqZeroExt L M) :
      y ∈ R.asIdeal ↔ y.fst = 0 := by
    constructor
    · intro hy
      by_contra h0
      have hsq : TrivSqZeroExt.inr y.snd ∈ R.asIdeal :=
        R.isPrime.mem_of_pow_mem 2 (by rw [sq, TrivSqZeroExt.inr_mul_inr]; exact R.asIdeal.zero_mem)
      have hfst : TrivSqZeroExt.inl y.fst ∈ R.asIdeal := by
        have e : TrivSqZeroExt.inl y.fst = y - TrivSqZeroExt.inr y.snd := by
          apply TrivSqZeroExt.ext <;> simp
        rw [e]
        exact R.asIdeal.sub_mem hy hsq
      have h1 : (1 : TrivSqZeroExt L M) ∈ R.asIdeal := by
        have e : (1 : TrivSqZeroExt L M) =
            TrivSqZeroExt.inl y.fst⁻¹ * TrivSqZeroExt.inl y.fst := by
          rw [TrivSqZeroExt.inl_mul_inl, inv_mul_cancel₀ h0, TrivSqZeroExt.inl_one]
        rw [e]
        exact R.asIdeal.mul_mem_left _ hfst
      exact R.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · intro h0
      have e : y = TrivSqZeroExt.inr y.snd := by
        apply TrivSqZeroExt.ext <;> simp [h0]
      rw [e]
      exact R.isPrime.mem_of_pow_mem 2
        (by rw [sq, TrivSqZeroExt.inr_mul_inr]; exact R.asIdeal.zero_mem)
  rw [hker P x, hker Q x]

/-- The bi-dual numbers `L[ε₁, ε₂]/(ε₁, ε₂)² = TrivSqZeroExt L (L × L)` over `L`. -/
def biDualTest : FieldVariety L :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L (TrivSqZeroExt L (L × L)))))

/-- First axis `Spec L[ε] ⟶ Spec L[ε₁, ε₂]/(ε₁, ε₂)²`, dual to `(a, (x, y)) ↦ (a, x)`. -/
def axis1 : dualTest L ⟶ biDualTest L :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (LinearMap.fst L L L)).toRingHom)) (by
      change _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (TrivSqZeroExt.map (LinearMap.fst L L L)).commutes a)

/-- Second axis `Spec L[ε] ⟶ Spec L[ε₁, ε₂]/(ε₁, ε₂)²`, dual to `(a, (x, y)) ↦ (a, y)`. -/
def axis2 : dualTest L ⟶ biDualTest L :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (LinearMap.snd L L L)).toRingHom)) (by
      change _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (TrivSqZeroExt.map (LinearMap.snd L L L)).commutes a)

/-- Diagonal `Spec L[ε] ⟶ Spec L[ε₁, ε₂]/(ε₁, ε₂)²`, dual to `(a, (x, y)) ↦ (a, x + y)`. -/
def diagAxis : dualTest L ⟶ biDualTest L :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (LinearMap.fst L L L + LinearMap.snd L L L)).toRingHom)) (by
      change _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (TrivSqZeroExt.map (LinearMap.fst L L L + LinearMap.snd L L L)).commutes a)

/-- First projection `Spec L[ε₁, ε₂]/(ε₁, ε₂)² ⟶ Spec L[ε]`, dual to `(a, x) ↦ (a, (x, 0))`. -/
def proj1 : biDualTest L ⟶ dualTest L :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (LinearMap.inl L L L)).toRingHom)) (by
      change _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (TrivSqZeroExt.map (LinearMap.inl L L L)).commutes a)

/-- Second projection `Spec L[ε₁, ε₂]/(ε₁, ε₂)² ⟶ Spec L[ε]`, dual to `(a, y) ↦ (a, (0, y))`. -/
def proj2 : biDualTest L ⟶ dualTest L :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (LinearMap.inr L L L)).toRingHom)) (by
      change _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (TrivSqZeroExt.map (LinearMap.inr L L L)).commutes a)

/-- Combined scaling `Spec L[ε₁, ε₂]/(ε₁, ε₂)² ⟶ Spec L[ε]`, dual to `(a, x) ↦ (a, (cx, ex))`. -/
def scalePair (c e : L) : biDualTest L ⟶ dualTest L :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map ((c • LinearMap.id).prod (e • LinearMap.id))).toRingHom)) (by
      change _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (TrivSqZeroExt.map ((c • LinearMap.id).prod (e • LinearMap.id))).commutes a)

private theorem triv_map_eq {M₁ M₂ : Type} [AddCommGroup M₁] [Module L M₁]
    [Module Lᵐᵒᵖ M₁] [IsCentralScalar L M₁] [AddCommGroup M₂] [Module L M₂]
    [Module Lᵐᵒᵖ M₂] [IsCentralScalar L M₂]
    (f g : M₁ →ₗ[L] M₂) (h : f = g) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom) =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map g).toRingHom) := by
  rw [h]

private theorem triv_map_comp {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module L M₁]
    [Module Lᵐᵒᵖ M₁] [IsCentralScalar L M₁] [AddCommGroup M₂] [Module L M₂]
    [Module Lᵐᵒᵖ M₂] [IsCentralScalar L M₂] [AddCommGroup M₃] [Module L M₃]
    [Module Lᵐᵒᵖ M₃] [IsCentralScalar L M₃]
    (f : M₁ →ₗ[L] M₂) (g : M₂ →ₗ[L] M₃) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map g).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom) =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (g.comp f)).toRingHom) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  apply TrivSqZeroExt.ext <;> simp

theorem axis1_proj1 : axis1 L ≫ proj1 L = 𝟙 (dualTest L) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [triv_map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  apply TrivSqZeroExt.ext <;> simp

theorem axis1_proj2 : axis1 L ≫ proj2 L = scaleTest L 0 := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [triv_map_comp]
  exact triv_map_eq L _ _ (by ext; simp)

theorem axis2_proj1 : axis2 L ≫ proj1 L = scaleTest L 0 := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [triv_map_comp]
  exact triv_map_eq L _ _ (by ext; simp)

theorem axis2_proj2 : axis2 L ≫ proj2 L = 𝟙 (dualTest L) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [triv_map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  apply TrivSqZeroExt.ext <;> simp

theorem axis1_scalePair (c e : L) : axis1 L ≫ scalePair L c e = scaleTest L c := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [triv_map_comp]
  exact triv_map_eq L _ _ (by ext; simp)

theorem axis2_scalePair (c e : L) : axis2 L ≫ scalePair L c e = scaleTest L e := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [triv_map_comp]
  exact triv_map_eq L _ _ (by ext; simp)

theorem diagAxis_proj1 : diagAxis L ≫ proj1 L = 𝟙 (dualTest L) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [triv_map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  apply TrivSqZeroExt.ext <;> simp

theorem diagAxis_proj2 : diagAxis L ≫ proj2 L = 𝟙 (dualTest L) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [triv_map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  apply TrivSqZeroExt.ext <;> simp

theorem diagAxis_scalePair (c e : L) : diagAxis L ≫ scalePair L c e = scaleTest L (c + e) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [triv_map_comp]
  exact triv_map_eq L _ _ (by ext; simp)

/-- A morphism from `Spec L[ε₁, ε₂]/(ε₁, ε₂)²` into any scheme over `L` is uniquely
determined by its restrictions along the two axes. -/
theorem biDual_ext {G : FieldVariety L} (f g : biDualTest L ⟶ G)
    (h1 : axis1 L ≫ f = axis1 L ≫ g) (h2 : axis2 L ≫ f = axis2 L ≫ g) : f = g := by
  have : Subsingleton (biDualTest L).left := primeSpectrum_trivSqZeroExt_subsingleton L (L × L)
  have : Nonempty (dualTest L).left :=
    ⟨⟨RingHom.ker (TrivSqZeroExt.fstHom L L L).toRingHom, RingHom.ker_isPrime _⟩⟩
  obtain ⟨z⟩ := ‹Nonempty (dualTest L).left›
  let x0 : (biDualTest L).left := (axis1 L).left.base z
  have hbase : f.left.base x0 = g.left.base x0 := by
    have := congrArg (fun m => m.left.base z) h1
    exact this
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := f.left.base x0) (U := ⊤) trivial
  have hrange_f : Set.range f.left.base ⊆ Set.range hU.fromSpec.base := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x x0, hU.range_fromSpec]
    exact hyU
  have hrange_g : Set.range g.left.base ⊆ Set.range hU.fromSpec.base := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x x0, ← hbase, hU.range_fromSpec]
    exact hyU
  let f' := IsOpenImmersion.lift hU.fromSpec f.left hrange_f
  let g' := IsOpenImmersion.lift hU.fromSpec g.left hrange_g
  have hf' : f' ≫ hU.fromSpec = f.left := IsOpenImmersion.lift_fac _ _ _
  have hg' : g' ≫ hU.fromSpec = g.left := IsOpenImmersion.lift_fac _ _ _
  have h1' : (axis1 L).left ≫ f' = (axis1 L).left ≫ g' := by
    apply (cancel_mono hU.fromSpec).mp
    rw [Category.assoc, Category.assoc, hf', hg']
    exact congrArg (fun m => m.left) h1
  have h2' : (axis2 L).left ≫ f' = (axis2 L).left ≫ g' := by
    apply (cancel_mono hU.fromSpec).mp
    rw [Category.assoc, Category.assoc, hf', hg']
    exact congrArg (fun m => m.left) h2
  obtain ⟨φ, hφ⟩ := Scheme.Spec.map_surjective f'
  obtain ⟨ψ, hψ⟩ := Scheme.Spec.map_surjective g'
  have hφ' : Spec.map φ.unop = f' := hφ
  have hψ' : Spec.map ψ.unop = g' := hψ
  have hφψ : φ = ψ := by
    have e1 : φ.unop ≫ CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.fst L L L)).toRingHom =
        ψ.unop ≫ CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.fst L L L)).toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hφ', hψ']
      exact h1'
    have e2 : φ.unop ≫ CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.snd L L L)).toRingHom =
        ψ.unop ≫ CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.snd L L L)).toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hφ', hψ']
      exact h2'
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    have c1 := congrArg (fun k => k.hom r) e1
    have c2 := congrArg (fun k => k.hom r) e2
    apply TrivSqZeroExt.ext
    · simpa using congrArg TrivSqZeroExt.fst c1
    · apply Prod.ext
      · simpa using congrArg TrivSqZeroExt.snd c1
      · simpa using congrArg TrivSqZeroExt.snd c2
  apply Over.OverMorphism.ext
  rw [← hf', ← hg', ← hφ, ← hψ, hφψ]

theorem scaleTest_zero : scaleTest L 0 =
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap L (DualNumber L))))
      (Category.comp_id _) ≫ closedPoint L := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem scaleTest_one : scaleTest L 1 = 𝟙 (dualTest L) := by
  apply Over.OverMorphism.ext
  change Spec.map _ = 𝟙 _
  rw [← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  apply TrivSqZeroExt.ext <;> simp

theorem scaleTest_mul (c e : L) : scaleTest L (c * e) = scaleTest L e ≫ scaleTest L c := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [triv_map_comp]
  exact triv_map_eq L _ _ (by ext; simp [mul_comm])

theorem scaleBy_zero (G : FieldVariety L) [GrpObj G] (t : tangent (closedPoint L) G) :
    scaleBy (closedPoint L) (point_scale L 0) G t = 1 := by
  apply Subtype.ext
  change scaleTest L 0 ≫ t.1 = 1
  rw [scaleTest_zero, Category.assoc, (mem_tangent _ _).mp t.2, MonObj.comp_one]

theorem scaleBy_one (G : FieldVariety L) [GrpObj G] (t : tangent (closedPoint L) G) :
    scaleBy (closedPoint L) (point_scale L 1) G t = t := by
  apply Subtype.ext
  change scaleTest L 1 ≫ t.1 = t.1
  rw [scaleTest_one, Category.id_comp]

theorem scaleBy_mul (G : FieldVariety L) [GrpObj G] (c e : L) (t : tangent (closedPoint L) G) :
    scaleBy (closedPoint L) (point_scale L (c * e)) G t =
      scaleBy (closedPoint L) (point_scale L e) G
        (scaleBy (closedPoint L) (point_scale L c) G t) := by
  apply Subtype.ext
  change scaleTest L (c * e) ≫ t.1 = scaleTest L e ≫ scaleTest L c ≫ t.1
  rw [scaleTest_mul, Category.assoc]

/-- **Additivity of scalar action on tangent vectors.** -/
theorem scaleBy_add (G : FieldVariety L) [GrpObj G] (c e : L) (t : tangent (closedPoint L) G) :
    scaleBy (closedPoint L) (point_scale L (c + e)) G t =
      scaleBy (closedPoint L) (point_scale L c) G t *
        scaleBy (closedPoint L) (point_scale L e) G t := by
  let tc : dualTest L ⟶ G := (scaleBy (closedPoint L) (point_scale L c) G t).1
  let te : dualTest L ⟶ G := (scaleBy (closedPoint L) (point_scale L e) G t).1
  let F1 : biDualTest L ⟶ G := (proj1 L ≫ tc) * (proj2 L ≫ te)
  let F2 : biDualTest L ⟶ G := scalePair L c e ≫ t.1
  have hF : F1 = F2 := by
    apply biDual_ext L
    · change axis1 L ≫ ((proj1 L ≫ tc) * (proj2 L ≫ te)) = axis1 L ≫ scalePair L c e ≫ t.1
      rw [MonObj.comp_mul, ← Category.assoc, axis1_proj1, Category.id_comp,
        ← Category.assoc, axis1_proj2, ← Category.assoc, axis1_scalePair]
      have h0 : scaleTest L 0 ≫ te = 1 :=
        congrArg Subtype.val (scaleBy_zero L G (scaleBy (closedPoint L) (point_scale L e) G t))
      rw [h0, mul_one]; rfl
    · change axis2 L ≫ ((proj1 L ≫ tc) * (proj2 L ≫ te)) = axis2 L ≫ scalePair L c e ≫ t.1
      rw [MonObj.comp_mul, ← Category.assoc, axis2_proj1, ← Category.assoc, axis2_proj2,
        Category.id_comp, ← Category.assoc, axis2_scalePair]
      have h0 : scaleTest L 0 ≫ tc = 1 :=
        congrArg Subtype.val (scaleBy_zero L G (scaleBy (closedPoint L) (point_scale L c) G t))
      rw [h0, one_mul]; rfl
  apply Subtype.ext
  change scaleTest L (c + e) ≫ t.1 = tc * te
  have hd := congrArg (diagAxis L ≫ ·) hF
  dsimp only [F1, F2] at hd
  rw [MonObj.comp_mul, ← Category.assoc, diagAxis_proj1, Category.id_comp,
    ← Category.assoc, diagAxis_proj2, Category.id_comp,
    ← Category.assoc, diagAxis_scalePair] at hd
  exact hd.symm

/-- Tangent vectors of a commutative group object over `L` form an `L`-vector space. -/
@[instance_reducible]
def tangentModule (G : FieldVariety L) [GrpObj G] [IsCommMonObj G] :
    Module L (Additive (tangent (closedPoint L) G)) where
  smul c x := Additive.ofMul (scaleBy (closedPoint L) (point_scale L c) G x.toMul)
  one_smul x := congrArg Additive.ofMul (scaleBy_one L G x.toMul)
  mul_smul c e x := by
    change Additive.ofMul (scaleBy (closedPoint L) (point_scale L (c * e)) G x.toMul) =
      Additive.ofMul (scaleBy (closedPoint L) (point_scale L c) G
        (scaleBy (closedPoint L) (point_scale L e) G x.toMul))
    rw [mul_comm c e]
    exact congrArg Additive.ofMul (scaleBy_mul L G e c x.toMul)
  smul_zero c := congrArg Additive.ofMul (map_one (scaleBy (closedPoint L) (point_scale L c) G))
  smul_add c x y := congrArg Additive.ofMul
    (map_mul (scaleBy (closedPoint L) (point_scale L c) G) x.toMul y.toMul)
  add_smul c e x := congrArg Additive.ofMul (scaleBy_add L G c e x.toMul)
  zero_smul x := congrArg Additive.ofMul (scaleBy_zero L G x.toMul)

theorem tangent_nat_pow (G : FieldVariety L) [GrpObj G] [IsCommMonObj G]
    (m : ℕ) (t : tangent (closedPoint L) G) :
    t ^ m = scaleBy (closedPoint L) (point_scale L (m : L)) G t := by
  induction m with
  | zero =>
    have h0 : ((0 : ℕ) : L) = 0 := Nat.cast_zero
    rw [pow_zero, h0, scaleBy_zero]
  | succ m ih =>
    have hs : ((m + 1 : ℕ) : L) = (m : L) + 1 := Nat.cast_succ m
    rw [pow_succ, ih, hs, scaleBy_add, scaleBy_one]

/-- In characteristic 0, the tangent group of any commutative group object over `L`
is uniquely `m`-divisible for every `m ≠ 0`. -/
theorem tangent_torsion_free (G : FieldVariety L) [GrpObj G] [IsCommMonObj G]
    {m : ℕ} (hm : m ≠ 0) (t : tangent (closedPoint L) G) (ht : t ^ m = 1) : t = 1 := by
  rw [tangent_nat_pow] at ht
  have h0 : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h1 := congrArg (scaleBy (closedPoint L) (point_scale L (m : L)⁻¹) G) ht
  rw [← scaleBy_mul, mul_inv_cancel₀ h0, scaleBy_one, map_one] at h1
  exact h1

theorem tangent_divisible (G : FieldVariety L) [GrpObj G] [IsCommMonObj G]
    {m : ℕ} (hm : m ≠ 0) (s : tangent (closedPoint L) G) :
    ∃ u : tangent (closedPoint L) G, u ^ m = s := by
  refine ⟨scaleBy (closedPoint L) (point_scale L (m : L)⁻¹) G s, ?_⟩
  rw [tangent_nat_pow, ← scaleBy_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), scaleBy_one]

/-- Any group morphism over `L` induces an `L`-linear map on tangent spaces. -/
def tangentLinearMap {G H : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    [GrpObj H] [IsCommMonObj H] (f : G ⟶ H) [IsMonHom f] :
    letI := tangentModule L G
    letI := tangentModule L H
    Additive (tangent (closedPoint L) G) →ₗ[L] Additive (tangent (closedPoint L) H) := by
  letI := tangentModule L G
  letI := tangentModule L H
  exact
    { toFun := fun x => Additive.ofMul (tangentMap (closedPoint L) f x.toMul)
      map_add' := fun x y => congrArg Additive.ofMul (map_mul (tangentMap (closedPoint L) f) _ _)
      map_smul' := fun c x => congrArg Additive.ofMul
        (tangent_scale (closedPoint L) f (point_scale L c) x.toMul) }

/-- Any group morphism over `L` whose differential is bijective induces an `L`-linear
equivalence on tangent spaces. -/
def tangentEquiv {G H : FieldVariety L} [GrpObj G] [IsCommMonObj G]
    [GrpObj H] [IsCommMonObj H] (f : G ⟶ H) [IsMonHom f]
    (hf : Function.Bijective (tangentMap (closedPoint L) f)) :
    letI := tangentModule L G
    letI := tangentModule L H
    Additive (tangent (closedPoint L) G) ≃ₗ[L] Additive (tangent (closedPoint L) H) := by
  letI := tangentModule L G
  letI := tangentModule L H
  exact LinearEquiv.ofBijective (tangentLinearMap L f) hf

end TangentVectorSpace

section IsogenyIso
set_option backward.isDefEq.respectTransparency true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)

/-- **The differential of `arithIsogeny : D 0 ⟶ D n` is bijective.** -/
theorem isogenyDifferential_bijective (n : ℕ)
    (eq : L.fixingSubgroup = principalFrame A d.basis) :
    Function.Bijective (isogenyDifferential L A d n) := by
  obtain ⟨v, hv, h1, h2⟩ := arithIsogeny_back_pair A d L n eq
  have := hv
  have hpn : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  exact tangent_bijective (closedPoint L) (arithIsogeny A d L n) v (p ^ n) h1 h2
    (tangent_torsion_free L _ hpn) (tangent_divisible L _ hpn)

/-- **The differential of `arithIsogeny : D 0 ⟶ D n` as an `L`-linear equivalence
`T_0(D_0) ≃ₗ[L] T_0(D_n)`.** -/
def isogenyDifferentialEquiv (n : ℕ)
    (eq : L.fixingSubgroup = principalFrame A d.basis) :
    letI := tangentModule L (arithObject A d L 0)
    letI := tangentModule L (arithObject A d L n)
    Additive (isogenyTangent L A d 0) ≃ₗ[L] Additive (isogenyTangent L A d n) :=
  tangentEquiv L (arithIsogeny A d L n) (isogenyDifferential_bijective A d L n eq)

end IsogenyIso

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
