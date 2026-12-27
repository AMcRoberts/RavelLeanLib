/- Ravel Project, various models
Clearing the kernel of a finite geometric group projection by effective descent. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedForwardCover

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {B C : ClosedVariety} [GrpObj B] [GrpObj C] [IsCommMonObj B]

/-- Point-level homomorphism of the actual geometric groups. -/
private def clearingPoints (f : B ⟶ C) [IsMonHom f] : closedPointsOf B →+ closedPointsOf C where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

omit [IsCommMonObj B] in
private theorem clearingPoints_kernel_finite (f : B ⟶ C) [IsMonHom f] [IsFinite f.left]
    [LocallyOfFiniteType B.hom] :
    Finite (clearingPoints f).ker := by
  let q := IsLocalRing.closedPoint Closure
  let b := (1 : closedOrigin ⟶ C).left q
  let S := {x : B.left // f.left x = b}
  have : Finite S := Set.finite_coe_iff.mpr (f.left.finite_preimage_singleton b)
  let g (x : (clearingPoints f).ker) : S :=
    ⟨x.val.toMul.left q, by
      have e := congrArg Additive.toMul (AddMonoidHom.mem_ker.mp x.property)
      change x.val.toMul ≫ f = (1 : closedOrigin ⟶ C) at e
      have t := congrArg (fun z : closedOrigin ⟶ C => z.left q) e
      exact t⟩
  refine Finite.of_injective g ?_
  intro x y eq
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply ext_of_apply_closedPoint_eq B.hom
  · exact x.val.toMul.w
  · exact y.val.toMul.w
  · exact congrArg Subtype.val eq

private theorem clearingPoints_equal_power (f : B ⟶ C) [IsMonHom f] [IsFinite f.left]
    {x y : closedOrigin ⟶ B} (e : x ≫ f = y ≫ f) :
    x ^ Nat.card (clearingPoints f).ker = y ^ Nat.card (clearingPoints f).ker := by
  let u : closedPointsOf B := Additive.ofMul x
  let v : closedPointsOf B := Additive.ofMul y
  let K := (clearingPoints f).ker
  have same : clearingPoints f u = clearingPoints f v := congrArg Additive.ofMul e
  let t : K := ⟨u-v, AddMonoidHom.mem_ker.mpr (by rw [map_sub,same,sub_self])⟩
  have kill : Nat.card K • t = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard t)
  have sub : Nat.card K • (u-v) = 0 := congrArg Subtype.val kill
  rw [nsmul_sub] at sub
  exact congrArg Additive.toMul (sub_eq_zero.mp sub)

set_option maxHeartbeats 500000 in
/-- The inverse of a finite effective-epimorphism group projection up to
multiplication, obtained by killing the actual finite point kernel. The
reduced kernel pair lets closed-point equality imply effective descent. -/
theorem geometric_clear_finite_kernel (f : B ⟶ C) [IsMonHom f] [IsFinite f.left]
    [EffectiveEpi f.left] [IsReduced (pullback f.left f.left)]
    [IsSeparated B.hom] [LocallyOfFiniteType B.hom] :
    ∃ N : ℕ, 0 < N ∧ ∃ g : C ⟶ B, f ≫ g = (𝟙 B)^N ∧ g ≫ f = (𝟙 C)^N := by
  let N := Nat.card (clearingPoints f).ker
  have : Finite (clearingPoints f).ker := clearingPoints_kernel_finite f
  let u : B ⟶ B := (𝟙 B)^N
  let P := pullback f.left f.left
  let a : P ⟶ B.left := pullback.fst _ _
  let b : P ⟶ B.left := pullback.snd _ _
  have base : a ≫ B.hom = b ≫ B.hom := by
    rw [← f.w, ← Category.assoc, ← Category.assoc, pullback.condition]
  let S : ClosedVariety := Over.mk (a ≫ B.hom)
  let a' : S ⟶ B := Over.homMk a rfl
  let b' : S ⟶ B := Over.homMk b base.symm
  have : IsReduced S.left := inferInstanceAs (IsReduced P)
  have : LocallyOfFiniteType S.hom := by
    change LocallyOfFiniteType (a ≫ B.hom)
    have : IsFinite a := inferInstanceAs (IsFinite (pullback.fst f.left f.left))
    infer_instance
  have agree : a' ≫ u = b' ≫ u := by
    apply Over.OverMorphism.ext
    have eqBase : (a' ≫ u).left ≫ B.hom = S.hom := (a' ≫ u).w
    have : LocallyOfFiniteType ((a' ≫ u).left ≫ B.hom) := by
      rw [eqBase]
      infer_instance
    apply ext_of_apply_eq B.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
    · intro z _ hz
      let s := pointOfClosedPoint S.hom z hz
      let z' : closedOrigin ⟶ S := Over.homMk s (pointOfClosedPoint_comp _ _ _)
      have h : (z' ≫ a') ≫ f = (z' ≫ b') ≫ f := by
        apply Over.OverMorphism.ext
        change (s ≫ a) ≫ f.left = (s ≫ b) ≫ f.left
        rw [Category.assoc, Category.assoc, pullback.condition]
      have he := clearingPoints_equal_power f h
      have hh : z' ≫ (a' ≫ u) = z' ≫ (b' ≫ u) := by
        rw [← Category.assoc, ← Category.assoc, show u = (𝟙 B)^N from rfl,
          MonObj.comp_pow, MonObj.comp_pow, Category.comp_id, Category.comp_id]
        exact he
      have es : s (IsLocalRing.closedPoint Closure) = z :=
        pointOfClosedPoint_apply S.hom z hz _
      have ez := congrArg (fun g : closedOrigin ⟶ B => g.left (IsLocalRing.closedPoint Closure)) hh
      change (a' ≫ u).left (s (IsLocalRing.closedPoint Closure)) =
        (b' ≫ u).left (s (IsLocalRing.closedPoint Closure)) at ez
      simpa only [es] using ez
    · exact eqBase.trans (b' ≫ u).w.symm
  obtain ⟨g,hg⟩ := descend_over f u (fun {X} x y e => by
    let z : X ⟶ S := Over.homMk
      (pullback.lift x.left y.left (congrArg (fun t => t.left) e))
      (by change _ ≫ a ≫ B.hom = _; rw [pullback.lift_fst_assoc]; exact x.w)
    have h₁ : z ≫ a' = x := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have h₂ : z ≫ b' = y := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, agree])
  refine ⟨N,Nat.card_pos,g,hg,?_⟩
  have : Epi f := Over.epi_of_epi_left _
  apply (cancel_epi f).mp
  rw [← Category.assoc, hg, show u = (𝟙 B)^N from rfl, MonObj.pow_comp, MonObj.comp_pow,
    Category.id_comp, Category.comp_id]

section ScalarProjection

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

include d in
private theorem integer_faithful_on_points (z : ℤ) (h : ∀ x : Points A, z • x = 0) : z = 0 := by
  classical
  let i : Index := .inl 0
  let row (j : Index) : ℤ := if j = i then z else 0
  have atLevel (n : ℕ) : ∑ j, row j • (d.basis j).val n = 0 := by
    calc
      _ = z • (d.basis i).val n := by
        simp only [row, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ = 0 := h _
  have e : (z : ℤ_[p]) = 0 := PadicInt.ext_of_toZModPow.mp (fun n => by
    rw [map_zero]
    simpa only [row,if_pos rfl] using row_zero A d.basis n row (atLevel n) i)
  exact Int.cast_injective (α := ℤ_[p]) (e.trans Int.cast_zero.symm)

include d in
/-- A geometric projection up to an integer, as produced by clearing an
isogeny, is either zero or that integer on a scalar surface. The
integer relation is tested on the actual ordered Tate frames. -/
theorem scalar_quasi_projection (sc : scalarEndomorphisms A) (N : ℤ)
    (f : Points A →+ Points A) (geom : geometricMap A f)
    (project : ∀ x, f (f x) = N • f x) :
    (∀ x, f x = 0) ∨ ∀ x, f x = N • x := by
  obtain ⟨z, hz⟩ := scalar_on_points A sc f geom
  have zero : z * (z - N) = 0 := by
    apply integer_faithful_on_points A d
    intro x
    have e := project x
    rw [hz (f x), hz x, smul_smul, smul_smul] at e
    rw [mul_sub, mul_comm z N, sub_smul, e, sub_self]
  rcases mul_eq_zero.mp zero with a | a
  · left
    intro x
    rw [hz, a, zero_smul]
  · right
    intro x
    rw [hz, sub_eq_zero.mp a]

end ScalarProjection

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
