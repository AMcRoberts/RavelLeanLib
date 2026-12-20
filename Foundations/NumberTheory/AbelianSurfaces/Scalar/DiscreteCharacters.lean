/- Ravel Project, various models
A separating complex character of a discrete abelian quotient. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
noncomputable section

def realCircle : AddCircle (1:ℚ) →+ AddCircle (1:ℝ) :=
  QuotientAddGroup.map _ _ (algebraMap ℚ ℝ).toAddMonoidHom (by
    intro x hx
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n,by simp⟩)

theorem realCircle_faithful (x : AddCircle (1:ℚ)) (h : realCircle x = 0) : x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ r =>
    change ((↑(algebraMap ℚ ℝ r)) : AddCircle (1:ℝ)) = 0 at h
    obtain ⟨n,e⟩ := (AddCircle.coe_eq_zero_iff _).mp h
    apply (AddCircle.coe_eq_zero_iff _).mpr
    refine ⟨n,?_⟩
    apply (algebraMap ℚ ℝ).injective
    simpa using e

variable {G : Type} [CommGroup G]
def complexCharacter (c : Additive G →+ AddCircle (1:ℚ)) : G →* ℂ where
  toFun x := (realCircle (c (Additive.ofMul x))).toCircle.val
  map_one' := by simp
  map_mul' x y := by
    rw [show Additive.ofMul (x*y) = Additive.ofMul x + Additive.ofMul y from rfl,map_add,map_add,AddCircle.toCircle_add]
    rfl

theorem separates_quotient (K : Subgroup G) (x : G) (h : x ∉ K) :
    ∃ χ : G →* ℂ, (∀ k ∈ K, χ k = 1) ∧ χ x ≠ 1 ∧ ∀ g, ‖χ g‖ = 1 := by
  have ne : Additive.ofMul (QuotientGroup.mk x : G ⧸ K) ≠ 0 := by
    intro e
    exact h ((QuotientGroup.eq_one_iff x).mp e)
  obtain ⟨c,hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ne
  refine ⟨(complexCharacter c).comp (QuotientGroup.mk' K),?_,?_,?_⟩
  · intro k hk
    change complexCharacter c (QuotientGroup.mk k) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hk,map_one]
  · intro he
    apply hc
    apply realCircle_faithful
    apply AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)
    rw [AddCircle.toCircle_zero]
    exact Subtype.ext he
  · intro g
    exact Circle.norm_coe _
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
