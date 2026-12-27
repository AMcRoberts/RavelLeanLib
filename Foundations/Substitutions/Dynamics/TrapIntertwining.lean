import Foundations.Substitutions.Dynamics.TrapSubstitution

/-!
# Integer intertwining of a trap with the substitution

Proof obligation (O) (`TrapRelation`): a complete non-coincident obstruction forces an additional
factor of `χ_M`. This file builds the algebraic bridge every case of (O), aligned or moving, goes
through.

If every trap offset lies in the `ℤ`-span of the letter lengths (true for descendants of real
overlaps: offsets are differences of tile positions), each overlap length is an integer combination
of letter lengths: `ovLen o = Σ_a ℓ_a c(o)_a`. For an invertible Pisot substitution the lengths admit
no integer relation, so the overlap-length eigen-identity of the trap transfer `A` lifts to an exact
integer identity

  `Σ_t A t s • c(t) = M c(s)`   (`A C = C Mᵀ` in matrix form),

an integer semiconjugacy from the trap substitution onto `σ`.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- Integer coefficient vector of an overlap length, given an integer coefficient vector `d` of the
offset. -/
noncomputable def ovCoeff (ℓ : Fin n → ℝ) (o : Overlap n) (d : Fin n → ℤ) : Fin n → ℤ :=
  fun a => (if ℓ o.1 ≤ o.2.2 + ℓ o.2.1 then (if a = o.1 then 1 else 0)
      else d a + (if a = o.2.1 then 1 else 0)) - (if 0 ≤ o.2.2 then d a else 0)

theorem ovLen_coeff (o : Overlap n) (d : Fin n → ℤ) (hd : o.2.2 = ∑ a, ℓ a * (d a : ℝ)) :
    ∑ a, ℓ a * (ovCoeff ℓ o d a : ℝ) = ovLen ℓ o := by
  classical
  have ex : ∑ a, ℓ a * ((if a = o.1 then (1 : ℤ) else 0 : ℤ) : ℝ) = ℓ o.1 := by simp
  have ey : ∑ a, ℓ a * ((if a = o.2.1 then (1 : ℤ) else 0 : ℤ) : ℝ) = ℓ o.2.1 := by simp
  unfold ovCoeff ovLen
  by_cases h1 : ℓ o.1 ≤ o.2.2 + ℓ o.2.1 <;> by_cases h2 : 0 ≤ o.2.2
  · rw [min_eq_left h1, max_eq_right h2]
    simp only [if_pos h1, if_pos h2, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, ex, ← hd]
  · rw [min_eq_left h1, max_eq_left (le_of_lt (not_le.mp h2))]
    simp only [if_pos h1, if_neg h2, Int.cast_sub, Int.cast_zero, sub_zero, ex]
  · rw [min_eq_right (le_of_lt (not_le.mp h1)), max_eq_right h2]
    simp only [if_neg h1, if_pos h2, Int.cast_sub, Int.cast_add, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ey, ← hd]
  · rw [min_eq_right (le_of_lt (not_le.mp h1)), max_eq_left (le_of_lt (not_le.mp h2))]
    simp only [if_neg h1, if_neg h2, Int.cast_sub, Int.cast_add, Int.cast_zero, sub_zero, mul_add,
      Finset.sum_add_distrib, ey, ← hd]

section Intertwine

variable (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) (T : Finset (Overlap n))
  (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
  (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)

/-- The overlap-length eigen-identity of the trap transfer, over `ℝ`. -/
theorem trap_len_eigen_real (s : T) :
    ∑ t : T, ovLen ℓ t.1 * ((trapMatZ hℓ hβ T hTo hT t s : ℤ) : ℝ) = β * ovLen ℓ s.1 := by
  have h := congrFun (trap_len_eigen hℓ hβ T hTo hT) s
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, trapWord_mat_eq hℓ hβ T hTo hT,
    Matrix.map_apply, eq_intCast] at h
  have h' : ((∑ t : T, ovLen ℓ t.1 * ((trapMatZ hℓ hβ T hTo hT t s : ℤ) : ℝ) : ℝ) : ℂ) =
      ((β * ovLen ℓ s.1 : ℝ) : ℂ) := by
    push_cast; rw [← h]
  exact_mod_cast h'

/-- **Integer intertwining.** For an invertible Pisot substitution, if every trap offset has an
integer coefficient vector `d`, then the overlap-length coefficient vectors `c(t) = ovCoeff ℓ t (d t)`
satisfy `Σ_t A t s • c(t) = M c(s)` exactly over `ℤ`. -/
theorem trap_intertwine (hσ : σ.InvertiblePisot) (hP : IsPisotPoly σ.mat.charpoly β)
    (d : T → Fin n → ℤ) (hd : ∀ s : T, s.1.2.2 = ∑ a, ℓ a * (d s a : ℝ)) (s : T) :
    (∑ t : T, (trapMatZ hℓ hβ T hTo hT t s) • ovCoeff ℓ t.1 (d t)) =
      σ.mat.mulVec (ovCoeff ℓ s.1 (d s)) := by
  classical
  apply sub_eq_zero.mp
  apply σ.lam_injective_of_invertiblePisot hσ hP hℓ
  -- pair both sides with ℓ
  have hL : ∑ a, ℓ a * (((∑ t : T, (trapMatZ hℓ hβ T hTo hT t s) • ovCoeff ℓ t.1 (d t)) a : ℤ) : ℝ)
      = β * ovLen ℓ s.1 := by
    rw [← trap_len_eigen_real hℓ hβ T hTo hT s]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ovLen_coeff t.1 (d t) (hd t), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hR : ∑ a, ℓ a * ((σ.mat.mulVec (ovCoeff ℓ s.1 (d s)) a : ℤ) : ℝ) = β * ovLen ℓ s.1 := by
    rw [← ovLen_coeff s.1 (d s) (hd s), Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := hℓ.2 b
    calc ∑ a, ℓ a * (((σ.mat a b : ℤ) : ℝ) * ((ovCoeff ℓ s.1 (d s) b : ℤ) : ℝ))
        = (∑ a, ℓ a * ((σ.mat a b : ℤ) : ℝ)) * ((ovCoeff ℓ s.1 (d s) b : ℤ) : ℝ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_; ring
      _ = β * (ℓ b * ((ovCoeff ℓ s.1 (d s) b : ℤ) : ℝ)) := by rw [← hb]; ring
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hL, hR, sub_self]

end Intertwine

end Subst

end PisotSpec
