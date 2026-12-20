/- Ravel Project, various models
Pass scalar descent through the deck invariants. The only division by
a group order here is over the characteristic-zero geometric field. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RationalGenerators
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry IntermediateField
noncomputable section
variable (L : IntermediateField ℚ Closure)
    (B : Type) [CommRing B] [Algebra Closure B] [MulSemiringAction L.fixingSubgroup B]
    (G : Type) [Group G] [MulSemiringAction G B]
    (conj : ∀ g : L.fixingSubgroup, ∃ e : G ≃ G, ∀ k : G, ∀ x : B, g • k • x = e k • g • x)
    (sc : ∀ k : G, ∀ a : Closure, k • algebraMap Closure B a = algebraMap Closure B a)

def deckCoeff (sc : ∀ k : G, ∀ a : Closure, k • algebraMap Closure B a = algebraMap Closure B a) :
    Closure →+* FixedPoints.subring B G :=
  (algebraMap Closure B).codRestrict _ fun a k => sc k a

include conj in
omit [Algebra Closure B] in
theorem stable_fixed (g : L.fixingSubgroup) (x : FixedPoints.subring B G) :
    g • x.val ∈ FixedPoints.subring B G := by
  obtain ⟨e,h⟩ := conj g
  intro k
  obtain ⟨j,rfl⟩ := e.surjective k
  rw [← h,show j • x.val = x.val from x.property j]

@[instance_reducible] def onInvariants
    (conj : ∀ g : L.fixingSubgroup, ∃ e : G ≃ G, ∀ k : G, ∀ x : B, g • k • x = e k • g • x) :
    MulSemiringAction L.fixingSubgroup (FixedPoints.subring B G) where
  smul g x := ⟨_,stable_fixed L B G conj g x⟩
  one_smul x := Subtype.ext (one_smul L.fixingSubgroup x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)

include conj sc in
theorem trace_span [Finite G] (sp : Submodule.span Closure (invRing L B : Set B) = ⊤) :
    letI := (deckCoeff B G sc).toAlgebra
    letI := onInvariants L B G conj
    Submodule.span Closure (invRing L (FixedPoints.subring B G) :
      Set (FixedPoints.subring B G)) = ⊤ := by
  classical
  let := Fintype.ofFinite G
  let := (deckCoeff B G sc).toAlgebra
  let := onInvariants L B G conj
  let V := Submodule.span Closure (invRing L (FixedPoints.subring B G) :
    Set (FixedPoints.subring B G))
  have lin : ∀ b : B, deckTrace (G := G) b ∈ V := by
    intro b
    have hb : b ∈ Submodule.span Closure (invRing L B : Set B) := by rw [sp]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx =>
      apply Submodule.subset_span
      intro g
      obtain ⟨e,he⟩ := conj g
      apply Subtype.ext
      change g • (∑ k : G, k • x) = ∑ k : G, k • x
      rw [Finset.smul_sum]
      simp_rw [he,show g • x = x from hx g]
      exact Equiv.sum_comp e (fun k : G => k • x)
    | zero =>
      have e : deckTrace (G := G) (0 : B) = 0 := Subtype.ext (by simp [deckTrace])
      rw [e]; exact V.zero_mem
    | add x y _ _ a b =>
      have e : deckTrace (G := G) (x+y) = deckTrace x + deckTrace y :=
        Subtype.ext (by simp [deckTrace,smul_add,Finset.sum_add_distrib])
      rw [e]; exact V.add_mem a b
    | smul r x _ a =>
      have e : deckTrace (G := G) (r • x) = r • deckTrace x := by
        apply Subtype.ext
        change (∑ k : G, k • (r • x)) = algebraMap Closure B r * ∑ k : G, k • x
        rw [Finset.mul_sum,Algebra.smul_def]
        exact Finset.sum_congr rfl (fun k _ => by rw [smul_mul',sc])
      rw [e]; exact V.smul_mem _ a
  apply top_unique
  intro x _
  have e : deckTrace (G := G) x.val = (Fintype.card G : Closure) • x := by
    rw [Nat.cast_smul_eq_nsmul]
    apply Subtype.ext
    change (∑ k : G, k • x.val) = (FixedPoints.subring B G).subtype (Fintype.card G • x)
    rw [map_nsmul]
    simp only [show ∀ k : G, k • x.val = x.val from x.property,Finset.sum_const,Finset.card_univ]; rfl
  have nz : (Fintype.card G : Closure) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have a := V.smul_mem ((Fintype.card G : Closure)⁻¹) (lin x.val)
  rwa [e,inv_smul_smul₀ nz] at a

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
