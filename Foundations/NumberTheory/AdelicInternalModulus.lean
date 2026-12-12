import Foundations.NumberTheory.AdelicGarsia

/-!
# The place-product balance behind adelic volume

This is the exact number-field arithmetic identity. Identifying it with the
Haar modulus of a particular completed carrier is a separate geometric bridge;
this file does not assume that bridge or a partition of Rauzy pieces.
-/
namespace Foundations

variable {K : Type*} [Field K] [NumberField K]

/-- All normalized places except the distinguished Archimedean place.
Complex places retain their multiplicity two; finite places are included. -/
noncomputable def adelicInternalModulus (x : K) (w₀ : NumberField.InfinitePlace K) : ℝ := by
  classical
  exact (∏ w ∈ Finset.univ.erase w₀, w x ^ w.mult) *
    ∏ᶠ (w : NumberField.FinitePlace K), w x

theorem adelic_distinguished_mul_internal {x : K} (hx : x ≠ 0)
    (w₀ : NumberField.InfinitePlace K) :
    (w₀ x ^ w₀.mult) * adelicInternalModulus x w₀ = 1 := by
  classical
  unfold adelicInternalModulus
  rw [← mul_assoc, ← infinitePlace_product_eq_distinguished_mul_erase]
  exact adelic_product_formula hx

theorem adelic_internal_eq_inverse {x : K} (hx : x ≠ 0)
    (w₀ : NumberField.InfinitePlace K) :
    adelicInternalModulus x w₀ = (w₀ x ^ w₀.mult)⁻¹ := by
  have h := adelic_distinguished_mul_internal hx w₀
  have hn : w₀ x ^ w₀.mult ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn]
  exact h

end Foundations
