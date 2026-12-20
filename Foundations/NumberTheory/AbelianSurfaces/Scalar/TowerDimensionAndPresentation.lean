/- Ravel Project, various models
Geometric tangent dimension of the quotient tower `closedOrbit A d H n ≅ A⁴ / K_n`
and bounded-height polynomial-presentation finiteness for `principalModel A d`.

Key results:
1. `closedDualTest`, `closedPointTest`, `closedPointC`: the dual numbers `Closure[ε]`
   and closed point `Spec Closure ⟶ Spec Closure[ε]` in `ClosedVariety`, plus the
   induced morphism `rationalPointC : rationalTest closedPointTest ⟶ rationalTest closedDualTest`
   in `Variety`.
2. `closedDualScale`: the scaling endomorphism `ε ↦ c • ε` on `closedDualTest`,
   fixing `closedPointC` (`closedDualScale_fix`).
3. `totalObjectTangentMulEquiv`: `sourceCoords` induces a group isomorphism
   `T_0(A⁴_Closure) ≃* (Index → T_0(A_Closure))`, equivariant under `closedDualScale`.
4. `closedOrbitZeroTangentQuadEquiv`: via `zeroIso`,
   `T_0(closedOrbit A d H 0) ≃* (Index → T_0(A_Closure))`.
5. `principal_collision_of_bounded_poly_presentation`: if the principal tower
   `principalModel A d n` is separated up to `K`-group-scheme isomorphism by a
   finite family of bounded-degree `MvPolynomial`s over `𝒪_F` (`NumberField F`)
   with uniformly bounded archimedean coefficients `≤ B`, then `uniformFrames A d.basis`
   (`r = 0`) and `allComparisons A d.basis` hold. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalDeterminantHeight
import Mathlib.Algebra.MvPolynomial.Basic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
  Betti IntermediateField
open scoped BigOperators CategoryTheory.MonObj
noncomputable section

section ClosedTangentSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The dual numbers `Closure[ε]` as a test object in `ClosedVariety`. -/
def closedDualTest : ClosedVariety :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Closure (DualNumber Closure))))

/-- The closed point `Spec Closure` as a test object in `ClosedVariety`. -/
def closedPointTest : ClosedVariety := Over.mk (𝟙 ClosedBase)

/-- The closed point `Spec Closure ⟶ Spec Closure[ε]` in `ClosedVariety`. -/
def closedPointC : closedPointTest ⟶ closedDualTest :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.fstHom Closure Closure Closure : DualNumber Closure →ₐ[Closure] Closure).toRingHom)) (by
      change _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1)

/-- The closed point `Spec Closure ⟶ Spec Closure[ε]` viewed in `Variety` over `Spec ℚ`. -/
def rationalPointC : rationalTest closedPointTest ⟶ rationalTest closedDualTest :=
  Over.homMk closedPointC.left (by
    change closedPointC.left ≫ (closedDualTest.hom ≫ geometricPoint.hom) =
      closedPointTest.hom ≫ geometricPoint.hom
    rw [← Category.assoc, closedPointC.w])

/-- Ring endomorphism `a + bε ↦ a + (c * b)ε` of `DualNumber Closure`. -/
def closedDualScaleRing (c : Closure) : DualNumber Closure →+* DualNumber Closure where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (c * x.snd)
  map_one' := by
    ext
    · simp
    · simp
  map_mul' x y := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul]; ring
  map_zero' := by
    ext
    · simp
    · simp
  map_add' x y := by
    ext
    · simp
    · simp [mul_add]

/-- Scaling `ε ↦ c • ε` on `closedDualTest`. -/
def closedDualScale (c : Closure) : closedDualTest ⟶ closedDualTest :=
  Over.homMk (Spec.map (CommRingCat.ofHom (closedDualScaleRing c))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · change TrivSqZeroExt.fst (TrivSqZeroExt.inl a + TrivSqZeroExt.inr (c * 0)) = a
      simp
    · change TrivSqZeroExt.snd (TrivSqZeroExt.inl a + TrivSqZeroExt.inr (c * 0)) = 0
      simp)

theorem closedDualScale_fix (c : Closure) :
    closedPointC ≫ closedDualScale c = closedPointC := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change TrivSqZeroExt.fst (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (c * x.snd)) = x.fst
  simp

theorem closedDualScale_one : closedDualScale 1 = 𝟙 closedDualTest := by
  apply Over.OverMorphism.ext
  change Spec.map _ = 𝟙 _
  rw [← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply TrivSqZeroExt.ext
  · change TrivSqZeroExt.fst (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (1 * x.snd)) = x.fst
    simp
  · change TrivSqZeroExt.snd (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (1 * x.snd)) = x.snd
    simp

theorem closedDualScale_mul (a b : Closure) :
    closedDualScale (a * b) = closedDualScale b ≫ closedDualScale a := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply TrivSqZeroExt.ext
  · change TrivSqZeroExt.fst (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (a * b * x.snd)) =
      TrivSqZeroExt.fst (closedDualScaleRing b (closedDualScaleRing a x))
    simp [closedDualScaleRing]
  · change TrivSqZeroExt.snd (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (a * b * x.snd)) =
      TrivSqZeroExt.snd (closedDualScaleRing b (closedDualScaleRing a x))
    simp [closedDualScaleRing]; ring

/-- Helper: naturality of `sourceCoords` under precomposition `f : S ⟶ T`. -/
theorem sourceCoords_comp (A : Variety) [GrpObj A] {S T : ClosedVariety}
    (f : S ⟶ T) (x : T ⟶ totalObject A) (i : Index) :
    (sourceCoords A S (f ≫ x) i).toMul =
      (Over.homMk f.left (by
        change f.left ≫ (T.hom ≫ geometricPoint.hom) = S.hom ≫ geometricPoint.hom
        rw [← Category.assoc, f.w]) : rationalTest S ⟶ rationalTest T) ≫
      (sourceCoords A T x i).toMul := by
  apply Over.OverMorphism.ext
  change (f.left ≫ x.left) ≫ rationalCoord A i = f.left ≫ (x.left ≫ rationalCoord A i)
  exact Category.assoc _ _ _

/-- `sourceCoords` induces a group isomorphism between `tangent closedPointC (totalObject A)`
and `Index → tangent rationalPointC A`. -/
def totalObjectTangentMulEquiv (A : Variety) [GrpObj A] :
    tangent closedPointC (totalObject A) ≃* (Index → tangent rationalPointC A) where
  toFun v i :=
    ⟨(sourceCoords A closedDualTest v.1 i).toMul, by
      rw [mem_tangent]
      have hnat := sourceCoords_comp A closedPointC v.1 i
      rw [(mem_tangent closedPointC _).mp v.2] at hnat
      have h0 : (sourceCoords A closedPointTest (1 : closedPointTest ⟶ totalObject A) i).toMul = 1 := by
        show (sourceCoords A closedPointTest ((sourceCoords A closedPointTest).symm 0) i).toMul = 1
        rw [Equiv.apply_symm_apply]; rfl
      rw [h0] at hnat
      exact hnat.symm⟩
  invFun w :=
    ⟨(sourceCoords A closedDualTest).symm (fun i => Additive.ofMul (w i).1), by
      rw [mem_tangent]
      apply (sourceCoords A closedPointTest).injective
      funext i
      apply Additive.toMul.injective
      rw [sourceCoords_comp A closedPointC _ i]
      have hev : (sourceCoords A closedDualTest
          ((sourceCoords A closedDualTest).symm (fun j => Additive.ofMul (w j).1)) i).toMul = (w i).1 := by
        rw [Equiv.apply_symm_apply]; rfl
      rw [hev]
      change rationalPointC ≫ (w i).1 = _
      rw [(mem_tangent rationalPointC _).mp (w i).2]
      show (1 : rationalTest closedPointTest ⟶ A) =
        (sourceCoords A closedPointTest ((sourceCoords A closedPointTest).symm 0) i).toMul
      rw [Equiv.apply_symm_apply]; rfl⟩
  left_inv v := by
    apply Subtype.ext
    exact Equiv.symm_apply_apply (sourceCoords A closedDualTest) v.1
  right_inv w := by
    funext i
    apply Subtype.ext
    change (sourceCoords A closedDualTest
      ((sourceCoords A closedDualTest).symm (fun j => Additive.ofMul (w j).1)) i).toMul = (w i).1
    rw [Equiv.apply_symm_apply]; rfl
  map_mul' x y := by
    funext i
    apply Subtype.ext
    change (sourceCoords A closedDualTest (x.1 * y.1) i).toMul =
      (sourceCoords A closedDualTest x.1 i).toMul * (sourceCoords A closedDualTest y.1 i).toMul
    rw [tuple_mul, plusFour, Equiv.apply_symm_apply]
    rfl

/-- `zeroIso` induces a group isomorphism on geometric tangent spaces
`T_0(totalObject A) ≃* T_0(closedOrbit A d H 0)`. -/
def closedOrbitZeroTangentEquiv {p : ℕ} [Fact p.Prime]
    (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (d : FirstLevel A p) (H : Subgroup Galois) :
    tangent closedPointC (totalObject A) ≃* tangent closedPointC (closedOrbit A d H 0) where
  toFun := tangentMap closedPointC (zeroIso A d H).hom
  invFun := tangentMap closedPointC (zeroIso A d H).inv
  left_inv v := by
    apply Subtype.ext
    change (v.1 ≫ (zeroIso A d H).hom) ≫ (zeroIso A d H).inv = v.1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv v := by
    apply Subtype.ext
    change (v.1 ≫ (zeroIso A d H).inv) ≫ (zeroIso A d H).hom = v.1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  map_mul' := map_mul (tangentMap closedPointC (zeroIso A d H).hom)

/-- The geometric tangent space of `closedOrbit A d H 0` is isomorphic as a group
to 4 copies of `T_0(A_Closure)`. -/
def closedOrbitZeroTangentQuadEquiv {p : ℕ} [Fact p.Prime]
    (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (d : FirstLevel A p) (H : Subgroup Galois) :
    tangent closedPointC (closedOrbit A d H 0) ≃* (Index → tangent rationalPointC A) :=
  (closedOrbitZeroTangentEquiv A d H).symm.trans (totalObjectTangentMulEquiv A)

end ClosedTangentSpace

section BoundedPolynomialPresentation
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

/-- The finite index set of monomials in `k` variables of total degree `≤ D`. -/
abbrev BoundedMonomial (k D : ℕ) :=
  { e : Fin k →₀ ℕ // e.sum (fun _ n => n) ≤ D }

instance boundedMonomial_finite (k D : ℕ) : Finite (BoundedMonomial k D) := by
  let f : BoundedMonomial k D → (Fin k → Fin (D + 1)) := fun e i =>
    ⟨e.1 i, Nat.lt_succ_of_le (by
      by_cases hi : i ∈ e.1.support
      · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi) e.2
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le D)⟩
  refine Finite.of_injective f fun a b hab => ?_
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun hab i)

/-- **Bounded-Height Polynomial Presentation Finiteness → `r = 0`.**
If each `principalModel A d n` is determined up to `K`-group-scheme isomorphism by a
finite family `m` of polynomials in `k` variables of total degree `≤ D` over `𝒪_F`
(`NumberField F`) whose coefficients all have archimedean norm `≤ B`, then
`uniformFrames A d.basis` and `allComparisons A d.basis` hold. -/
theorem principal_collision_of_bounded_poly_presentation (sc : scalarEndomorphisms A)
    (F : IntermediateField ℚ Closure) [NumberField F] (m k D : ℕ) (B : ℝ)
    (polys : ℕ → Fin m → MvPolynomial (Fin k) (integralClosure ℤ F))
    (hdeg : ∀ n j, (polys n j).totalDegree ≤ D)
    (hbdd : ∀ n j (e : Fin k →₀ ℕ) (φ : F →+* ℂ),
      ‖φ (((polys n j).coeff e : integralClosure ℤ F) : F)‖ ≤ B)
    (hsep : ∀ a b : ℕ, polys a = polys b →
      ∃ e : principalModel A d b ≅ principalModel A d a, IsMonHom e.hom) :
    uniformFrames A d.basis ∧ allComparisons A d.basis := by
  let inv : ℕ → (Fin m × BoundedMonomial k D) → integralClosure ℤ F :=
    fun n ⟨j, e⟩ => (polys n j).coeff e.1
  refine principal_collision_of_bounded_integral_invariant A d sc F B inv
    (fun n ⟨j, e⟩ φ => hbdd n j e.1 φ) (fun a b hab => hsep a b ?_)
  funext j
  refine MvPolynomial.ext _ _ fun e => ?_
  by_cases he : e.sum (fun _ r => r) ≤ D
  · exact congrFun hab (j, ⟨e, he⟩)
  · have ha : (polys a j).coeff e = 0 := by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      exact he (le_trans hle (hdeg a j))
    have hb : (polys b j).coeff e = 0 := by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      exact he (le_trans hle (hdeg b j))
    rw [ha, hb]

end BoundedPolynomialPresentation

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
