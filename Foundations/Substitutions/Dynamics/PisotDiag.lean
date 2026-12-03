import Mathlib

/-!
# Diagonalising symmetric rational matrices

`exists_LDL`: every symmetric `P` over `ℚ` is `Lᵀ diag(D) L` with `det L ≠ 0`
(orthogonal basis for the symmetric bilinear form, Mathlib `exists_orthogonal_basis`).
Used to show Stein certificates exist.
-/

open Matrix

namespace PisotSpec

variable {n : ℕ}

theorem exists_LDL (P : Matrix (Fin n) (Fin n) ℚ) (hP : P.IsSymm) :
    ∃ (L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ), L.det ≠ 0 ∧ P = Lᵀ * diagonal D * L := by
  set B := Matrix.toBilin' P
  have hB : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.2 hP
  have hB2 : LinearMap.IsSymm B :=
    LinearMap.isSymm_def.2 fun x y => by simpa using (LinearMap.BilinForm.isSymm_def.1 hB x y)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB2
  have hdim : Module.finrank ℚ (Fin n → ℚ) = n := Module.finrank_fin_fun ℚ
  set w := v.reindex (finCongr hdim)
  have hw : ∀ i j, i ≠ j → B (w i) (w j) = 0 := by
    intro i j hij
    simp only [w, Module.Basis.reindex_apply]
    exact hv (fun h => hij (by simpa using congrArg (finCongr hdim) h))
  set R : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => w i j
  have hRunit : IsUnit R := by
    apply linearIndependent_rows_iff_isUnit.1
    have : (fun i => R i) = fun i => w i := by ext i j; rfl
    rw [show R.row = (fun i => R i) from rfl, this]
    exact w.linearIndependent
  set D : Fin n → ℚ := fun i => B (w i) (w i)
  have hdiag : R * P * Rᵀ = diagonal D := by
    ext i j
    have hB' : B (w i) (w j) = (R * P * Rᵀ) i j := by
      simp only [B, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, R, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [← hB', diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · exact hw i j h
  have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).1 hRunit)
  have hRinv' : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).1 hRunit)
  refine ⟨(R⁻¹)ᵀ, D, ?_, ?_⟩
  · rw [det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_nonsing_inv_iff.2 hRunit)).ne_zero
  · rw [transpose_transpose, ← hdiag]
    calc P = (R⁻¹ * R) * P * (Rᵀ * (R⁻¹)ᵀ) := by
            rw [hRinv, ← transpose_mul, hRinv, transpose_one, one_mul, mul_one]
      _ = R⁻¹ * (R * P * Rᵀ) * (R⁻¹)ᵀ := by simp only [Matrix.mul_assoc]

end PisotSpec
