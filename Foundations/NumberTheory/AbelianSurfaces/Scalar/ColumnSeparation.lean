/- Ravel Project, various models
A proper algebra of four by four matrices leaves at least three
independent directions separated. The reading itself can be nonlinear. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimeGrowth
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison Module
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "V" => Index → F

def oneColumn (j : Index) (x : V) : Four F :=
  Matrix.of fun a b => if j = b then x a else 0

def admitted (S : Subring (Four F)) (j : Index) : Submodule F (V) where
  carrier := {x | oneColumn j x ∈ S}
  zero_mem' := by
    change oneColumn j (0 : V) ∈ S
    rw [show oneColumn j (0 : V) = 0 by ext; simp [oneColumn]]
    exact S.zero_mem
  add_mem' := by
    intro x y hx hy
    change oneColumn j (x+y) ∈ S
    rw [show oneColumn j (x+y) = oneColumn j x + oneColumn j y by
      ext; simp [oneColumn]; split <;> simp]
    exact S.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change oneColumn j (a • x) ∈ S
    rw [show oneColumn j (a • x) = a.val • oneColumn j x by
      ext; simp [oneColumn,nsmul_eq_mul]]
    exact S.toAddSubgroup.nsmul_mem (show oneColumn j x ∈ S from hx) _

theorem column_action (S : Subring (Four F)) (j : Index) (X : Four F) (hx : X ∈ S)
    (x : V) (h : x ∈ admitted S j) : X.mulVec x ∈ admitted S j := by
  change oneColumn j (X.mulVec x) ∈ S
  rw [show oneColumn j (X.mulVec x) = X * oneColumn j x by
    ext a b
    by_cases e : j = b
    · simp [oneColumn,Matrix.mul_apply,e,Matrix.mulVec,dotProduct]
    · simp [oneColumn,Matrix.mul_apply,e]]
  exact S.mul_mem hx h

theorem missing_column (S : Subring (Four F)) (h : S ≠ ⊤) :
    ∃ j, admitted S j ≠ ⊤ := by
  by_contra! all
  apply h
  apply top_unique
  intro X _
  have t : X = ∑ j, oneColumn j (fun i => X i j) := by
    ext a b
    simp [Matrix.sum_apply,oneColumn]
  rw [t]
  exact S.sum_mem fun j _ => (show (fun i => X i j) ∈ admitted S j by rw [all]; trivial)

def crossBlock (C : Submodule F (V)) (X : Four F) : C →ₗ[F] ((V) ⧸ C) :=
  C.mkQ.comp ((Matrix.toLin' X).comp C.subtype)

theorem cross_onto (C : Submodule F (V)) : Function.Surjective (crossBlock C) := by
  intro f
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective C.mkQ
    (LinearMap.range_eq_top.mpr C.mkQ_surjective)
  obtain ⟨g,hg⟩ := LinearMap.exists_extend (s.comp f)
  refine ⟨Matrix.toLin'.symm g,?_⟩
  rw [crossBlock,LinearEquiv.apply_symm_apply,hg,← LinearMap.comp_assoc,hs,LinearMap.id_comp]

theorem separated_size {B D W : Type} [Finite W] [AddCommGroup D] [Module F D]
    [Finite D] (f : B → W) (g : B → D) (onto : Function.Surjective g)
    (same : ∀ x y, f x = f y → g x = g y) (dim : 3 ≤ finrank F D) :
    p^3 ≤ Nat.card W := by
  classical
  obtain ⟨s,hs⟩ := onto.hasRightInverse
  have inj : Function.Injective (f ∘ s) := fun x y e =>
    (hs x).symm.trans ((same _ _ e).trans (hs y))
  apply le_trans _ (Nat.card_le_card_of_injective _ inj)
  let := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := F),ZMod.card]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos dim

theorem column_separation {W : Type} [Finite W] (S : Subring (Four F)) (h : S ≠ ⊤)
    (f : Four F → W) (same : ∀ X Y, f X = f Y → X-Y ∈ S) : p^3 ≤ Nat.card W := by
  obtain ⟨j,hj⟩ := missing_column S h
  let C := admitted S j
  have dim := C.finrank_quotient_add_finrank
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hj)
  have four : finrank F (V) = 4 := by simp [Index]
  rw [four] at dim
  rw [finrank_top,four] at lt
  change finrank F C < 4 at lt
  by_cases small : finrank F C ≤ 1
  · apply separated_size (f ∘ oneColumn j) C.mkQ C.mkQ_surjective _ (by omega)
    intro x y e
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
    change oneColumn j (x-y) ∈ S
    rw [show oneColumn j (x-y) = oneColumn j x - oneColumn j y by
      ext; simp [oneColumn]; split <;> simp]
    exact same _ _ e
  · have : Finite (C →ₗ[F] ((V) ⧸ C)) := Finite.of_surjective _ (cross_onto C)
    apply separated_size f (crossBlock C) (cross_onto C)
    · intro X Y e
      ext x
      change C.mkQ (X.mulVec x.val) = C.mkQ (Y.mulVec x.val)
      rw [← sub_eq_zero,← map_sub,← Matrix.sub_mulVec,← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact column_action S j _ (same X Y e) _ x.property
    · rw [Module.finrank_linearMap]
      interval_cases t : finrank F C <;> simp_all
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
