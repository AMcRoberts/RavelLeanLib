import Mathlib

/-!
# Characteristic polynomial: certified coefficients and eigenvectors

* `charpoly_eq_of_evals`: an integer polynomial of degree `≤ n` that agrees with
  `det (t·1 - M)` (Mathlib's executable `Matrix.det`) at `t = 0, …, n` IS `M.charpoly`.
  The automaton computes the coefficients by interpolation and checks the `n+1` values.
* `eigenvector_of_root`: a complex root of `M.charpoly` has a nonzero eigenvector of `M`.
-/

open Polynomial Matrix

namespace PisotSpec

variable {n : ℕ}

theorem charpoly_eq_of_evals (M : Matrix (Fin n) (Fin n) ℤ) (c : ℤ[X]) (hdeg : c.natDegree ≤ n)
    (hval : ∀ t ∈ Finset.range (n + 1), c.eval (t : ℤ) = (Matrix.scalar (Fin n) (t : ℤ) - M).det) :
    c = M.charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  set s : Finset ℚ := (Finset.range (n + 1)).image (fun t : ℕ => (t : ℚ))
  have hs : s.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s
  · rw [hs]
    calc (c.map (Int.castRingHom ℚ) - M.charpoly.map (Int.castRingHom ℚ)).degree
        ≤ max (c.map (Int.castRingHom ℚ)).degree (M.charpoly.map (Int.castRingHom ℚ)).degree :=
          degree_sub_le _ _
      _ ≤ n := by
          apply max_le
          · exact (degree_map_le).trans (degree_le_of_natDegree_le hdeg)
          · exact (degree_map_le).trans (degree_le_of_natDegree_le (by simp))
      _ < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    have h1 : (c.map (Int.castRingHom ℚ)).eval (t : ℚ) = ((c.eval (t : ℤ) : ℤ) : ℚ) := by
      rw [show (t : ℚ) = ((t : ℤ) : ℚ) by simp, eval_intCast_map]; simp
    have h2 : (M.charpoly.map (Int.castRingHom ℚ)).eval (t : ℚ) = ((M.charpoly.eval (t : ℤ) : ℤ) : ℚ) := by
      rw [show (t : ℚ) = ((t : ℤ) : ℚ) by simp, eval_intCast_map]; simp
    rw [h1, h2, hval t ht, eval_charpoly]

theorem eigenvector_of_root (M : Matrix (Fin n) (Fin n) ℤ) (z : ℂ)
    (hz : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot z) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧ (M.map (Int.castRingHom ℂ)) *ᵥ w = z • w := by
  rw [← charpoly_map, IsRoot.def, eval_charpoly] at hz
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  refine ⟨w, hw0, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hw
  rw [← hw]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end PisotSpec
