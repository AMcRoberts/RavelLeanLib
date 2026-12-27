import Foundations.Substitutions.Dynamics.PisotSteinFull

/-!
# Left `β`-eigenvectors of a Pisot matrix are parallel

`left_eigen_parallel`: any two nonzero real left `β`-eigenvectors are proportional.
`β` is a simple root of the characteristic polynomial, so its eigenspace is a line
(`LinearMap.finrank_eigenspace_le`). Neither irreducibility nor `det M ≠ 0` is used.
-/

open Polynomial Matrix Filter Topology

namespace PisotSpec

variable {n : ℕ}

theorem left_eigen_parallel (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ)
    (hP : IsPisotPoly M.charpoly β) (x y : Fin n → ℝ) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : (M.map (Int.castRingHom ℝ))ᵀ *ᵥ x = β • x) (hy : (M.map (Int.castRingHom ℝ))ᵀ *ᵥ y = β • y) :
    ∃ c : ℝ, c ≠ 0 ∧ x = c • y := by
  set φ : Module.End ℝ (Fin n → ℝ) := (M.map (Int.castRingHom ℝ))ᵀ.mulVecLin with hφ
  have hchar : φ.charpoly = M.charpoly.map (Int.castRingHom ℝ) := by
    rw [hφ, Matrix.charpoly_mulVecLin, Matrix.charpoly_transpose, Matrix.charpoly_map]
  have hmult : φ.charpoly.rootMultiplicity β = 1 := by
    rw [hchar, eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective β, Polynomial.map_map,
      show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    exact hP.2.2.1
  have hle : Module.finrank ℝ (φ.eigenspace β) ≤ 1 := by
    have h := LinearMap.finrank_eigenspace_le φ β
    rwa [hmult] at h
  have hxe : x ∈ φ.eigenspace β := Module.End.mem_eigenspace_iff.2 hx
  have hye : y ∈ φ.eigenspace β := Module.End.mem_eigenspace_iff.2 hy
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hle
  obtain ⟨a, ha⟩ := hv ⟨x, hxe⟩
  obtain ⟨b, hb⟩ := hv ⟨y, hye⟩
  have ha' : a • (v : Fin n → ℝ) = x := congrArg Subtype.val ha
  have hb' : b • (v : Fin n → ℝ) = y := congrArg Subtype.val hb
  have b0 : b ≠ 0 := by rintro rfl; apply hy0; rw [← hb', zero_smul]
  have a0 : a ≠ 0 := by rintro rfl; apply hx0; rw [← ha', zero_smul]
  refine ⟨a / b, div_ne_zero a0 b0, ?_⟩
  rw [← ha', ← hb', smul_smul, div_mul_cancel₀ a b0]

end PisotSpec
