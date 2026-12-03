import Mathlib

/-!
# Transporting a supersolution along an intertwiner

If `A R = R B` with `R ≥ 0` and every row of `R` nonzero, then a positive supersolution `u` of `B`
(`B u ≤ s u`) gives the positive supersolution `R u` of `A` with the same `s`.  With `A` the
neighbor graph and `B` the transpose of the face graph, the face bound transports to the neighbor
graph without any geometry, once the intertwining identity `A R = R B` has been checked on the
finite objects.
-/

namespace Foundations.Substitutions

variable {V W : Type*} [Fintype V] [Fintype W]

theorem transport_supersolution (A : Matrix V V ℚ) (B : Matrix W W ℚ) (R : Matrix V W ℚ)
    (hAR : A * R = R * B) (hR : ∀ v w, 0 ≤ R v w) (hrow : ∀ v, ∃ w, 0 < R v w)
    (u : W → ℚ) (hu : ∀ w, 0 < u w) (s : ℚ) (hs : ∀ w, (B.mulVec u) w ≤ s * u w) :
    (∀ v, 0 < (R.mulVec u) v) ∧ ∀ v, (A.mulVec (R.mulVec u)) v ≤ s * (R.mulVec u) v := by
  constructor
  · intro v
    obtain ⟨w0, hw0⟩ := hrow v
    simp only [Matrix.mulVec, dotProduct]
    calc (0 : ℚ) < R v w0 * u w0 := mul_pos hw0 (hu w0)
      _ ≤ ∑ w, R v w * u w :=
          Finset.single_le_sum (f := fun w => R v w * u w)
            (fun w _ => mul_nonneg (hR v w) (hu w).le) (Finset.mem_univ w0)
  · intro v
    have h1 : A.mulVec (R.mulVec u) = R.mulVec (B.mulVec u) := by
      rw [Matrix.mulVec_mulVec, hAR, ← Matrix.mulVec_mulVec]
    rw [h1]
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ w, R v w * (∑ w', B w w' * u w')
        ≤ ∑ w, R v w * (s * u w) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hs w) (hR v w)
      _ = s * ∑ w, R v w * u w := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring

end Foundations.Substitutions

#print axioms Foundations.Substitutions.transport_supersolution
