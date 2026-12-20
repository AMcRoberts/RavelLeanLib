/- Ravel Project, various models
Tangent spaces at the identity of the `L`-rational isogeny tower, and the differential
of `arithIsogeny`.

A tangent vector of a group object `G` over `L` is a point over the dual numbers
`L[ε]` that restricts to the identity on the closed point. These vectors form a subgroup
of the commutative group of `L[ε]`-points. A group morphism acts on them by composition.
That action is functorial (`tangent_id`, `tangent_comp`) and commutes with the
rescalings `ε ↦ cε` of the dual numbers (`tangent_scale`). Multiplication by `m`
acts on tangent vectors as the `m`-th power (`tangent_power`). So a pair of group maps
whose composites are multiplication by `m` has a differential with `m`-torsion kernel
and with `m`-th powers in its image (`kernel_torsion`, `power_range`). The differential
is bijective once the tangent groups are uniquely `m`-divisible (`tangent_bijective`).
The cotangent space `ω(D_n)` is the `L`-dual of this tangent space, and the pullback
on `ω` is the transpose of the differential here. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticIsogeny
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticBack
import Mathlib.Algebra.DualNumber
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

section Generic
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {B E : C} (r : B ⟶ E)

/-- Restriction of a thickened point to the closed point, as a group map. -/
def restrictHom (G : C) [GrpObj G] : (E ⟶ G) →* (B ⟶ G) where
  toFun t := r ≫ t
  map_one' := MonObj.comp_one r
  map_mul' x y := MonObj.comp_mul r x y

/-- Tangent vectors at the identity: thickened points restricting to the identity. -/
def tangent (G : C) [GrpObj G] : Subgroup (E ⟶ G) := (restrictHom r G).ker

theorem mem_tangent {G : C} [GrpObj G] (t : E ⟶ G) : t ∈ tangent r G ↔ r ≫ t = 1 :=
  MonoidHom.mem_ker

/-- The differential of a group morphism. -/
def tangentMap {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    tangent r G →* tangent r H where
  toFun t := ⟨t.1 ≫ f, by
    rw [mem_tangent, ← Category.assoc, (mem_tangent r _).mp t.2, MonObj.one_comp]⟩
  map_one' := Subtype.ext (MonObj.one_comp f)
  map_mul' x y := Subtype.ext (MonObj.mul_comp x.1 y.1 f)

theorem tangent_apply {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f]
    (t : tangent r G) : (tangentMap r f t).1 = t.1 ≫ f := rfl

theorem tangent_id (G : C) [GrpObj G] : tangentMap r (𝟙 G) = MonoidHom.id _ :=
  MonoidHom.ext fun _ => Subtype.ext (Category.comp_id _)

theorem tangent_comp {G H K : C} [GrpObj G] [GrpObj H] [GrpObj K] (f : G ⟶ H) (g : H ⟶ K)
    [IsMonHom f] [IsMonHom g] :
    tangentMap r (f ≫ g) = (tangentMap r g).comp (tangentMap r f) :=
  MonoidHom.ext fun _ => Subtype.ext (Category.assoc _ _ _).symm

/-- Multiplication by `m` acts on tangent vectors as the `m`-th power. -/
theorem tangent_power {G : C} [GrpObj G] (t : E ⟶ G) (m : ℕ) : t ≫ (𝟙 G) ^ m = t ^ m := by
  rw [MonObj.comp_pow, Category.comp_id]

variable {G H : C} [GrpObj G] [GrpObj H] (j : G ⟶ H) (v : H ⟶ G) [IsMonHom j] [IsMonHom v]
  (m : ℕ)

/-- The kernel of the differential of an isogeny is `m`-torsion. -/
theorem kernel_torsion (jv : j ≫ v = (𝟙 G) ^ m) (t : tangent r G)
    (ht : tangentMap r j t = 1) : t ^ m = 1 := by
  have h1 : t.1 ≫ j = 1 := congrArg Subtype.val ht
  apply Subtype.ext
  change t.1 ^ m = 1
  rw [← tangent_power, ← jv, ← Category.assoc, h1, MonObj.one_comp]

/-- Every `m`-th power of a tangent vector is in the image of the differential. -/
theorem power_range (vj : v ≫ j = (𝟙 H) ^ m) (s : tangent r H) :
    s ^ m = tangentMap r j (tangentMap r v s) := by
  apply Subtype.ext
  change s.1 ^ m = (s.1 ≫ v) ≫ j
  rw [← tangent_power, ← vj, Category.assoc]

/-- The differential of an isogeny is bijective on uniquely `m`-divisible tangent groups. -/
theorem tangent_bijective (jv : j ≫ v = (𝟙 G) ^ m) (vj : v ≫ j = (𝟙 H) ^ m)
    (tors : ∀ t : tangent r G, t ^ m = 1 → t = 1)
    (div : ∀ s : tangent r H, ∃ u : tangent r H, u ^ m = s) :
    Function.Bijective (tangentMap r j) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun t ht => tors t (kernel_torsion r j v m jv t ht),
    fun s => ?_⟩
  obtain ⟨u, rfl⟩ := div s
  exact ⟨tangentMap r v u, (power_range r j v m vj u).symm⟩

/-- A reparametrization of the thickening fixing the closed point acts on tangent vectors. -/
def scaleBy {σ : E ⟶ E} (fix : r ≫ σ = r) (G : C) [GrpObj G] : tangent r G →* tangent r G where
  toFun t := ⟨σ ≫ t.1, by rw [mem_tangent, ← Category.assoc, fix]; exact (mem_tangent r _).mp t.2⟩
  map_one' := Subtype.ext (MonObj.comp_one σ)
  map_mul' x y := Subtype.ext (MonObj.comp_mul σ x.1 y.1)

/-- Differentials commute with reparametrizations of the thickening. -/
theorem tangent_scale {σ : E ⟶ E} (fix : r ≫ σ = r) (t : tangent r G) :
    tangentMap r j (scaleBy r fix G t) = scaleBy r fix H (tangentMap r j t) :=
  Subtype.ext (Category.assoc _ _ _)

end Generic

section Field
variable (L : IntermediateField ℚ Closure)

/-- The dual numbers `L[ε]` as a test object over `L`. -/
def dualTest : FieldVariety L :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L (DualNumber L))))

/-- The closed point `Spec L` as a test object over `L`. -/
def pointTest : FieldVariety L := Over.mk (𝟙 (numberBase L))

/-- The closed point of `Spec L[ε]`. -/
def closedPoint : pointTest L ⟶ dualTest L :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.fstHom L L L : DualNumber L →ₐ[L] L).toRingHom)) (by
      change _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1)

/-- The rescaling `ε ↦ cε` of the dual numbers. -/
def scaleTest (c : L) : dualTest L ⟶ dualTest L :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (c • LinearMap.id : L →ₗ[L] L)).toRingHom)) (by
      change _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (TrivSqZeroExt.map (c • LinearMap.id : L →ₗ[L] L)).commutes a)

theorem point_scale (c : L) : closedPoint L ≫ scaleTest L c = closedPoint L := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.fst_map _ x

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)
local notation "D" => arithObject A d L
local notation "T" => tangent (closedPoint L)

/-- The tangent space at the identity of `D_n = A⁴/K_n` over `L`. -/
abbrev isogenyTangent (n : ℕ) := T (D n)

/-- The differential of the `L`-rational isogeny `D_0 ⟶ D_n`. -/
def isogenyDifferential (n : ℕ) : isogenyTangent L A d 0 →* isogenyTangent L A d n :=
  tangentMap (closedPoint L) (arithIsogeny A d L n)

/-- The differential of the arithmetic isogeny is `L`-homogeneous. -/
theorem differential_scale (n : ℕ) (c : L) (t : isogenyTangent L A d 0) :
    isogenyDifferential L A d n (scaleBy (closedPoint L) (point_scale L c) (D 0) t) =
      scaleBy (closedPoint L) (point_scale L c) (D n) (isogenyDifferential L A d n t) :=
  tangent_scale (closedPoint L) (arithIsogeny A d L n) (point_scale L c) t

/-- **Back maps in the tower act on tangent spaces.** Every `L`-rational back map from
`arithmetic_back` has a differential between consecutive tangent spaces of the tower. -/
theorem back_differential (m k : ℕ) (eq : L.fixingSubgroup = principalFrame A d.basis) :
    ∃ (f : D (m+k) ⟶ D m) (_ : IsMonHom f),
      ∃ df : isogenyTangent L A d (m+k) →* isogenyTangent L A d m,
        ∀ t, (df t).1 = t.1 ≫ f := by
  obtain ⟨f, hf, -⟩ := arithmetic_back A d L m k eq
  exact ⟨f, hf, tangentMap (closedPoint L) f, fun t => rfl⟩

end Field
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
