import Foundations.Substitutions.Dynamics.TrapSubstitution

/-!
# Integer inflation factors are reducible-owned

Second sound constructed family for the count identity: sources whose inflation factor `β` is an
integer. For `n ≥ 2` such a source is never invertible Pisot (`X - m` would divide the irreducible
characteristic polynomial of degree `n`). In the exact census this family owns most trapped sources.
-/

open Polynomial

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- **An invertible Pisot substitution on at least two letters has a non-integer inflation factor.** -/
theorem beta_ne_int_of_invertiblePisot (hσ : σ.InvertiblePisot) {β : ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hn : 2 ≤ n) (m : ℤ) : β ≠ (m : ℝ) := by
  intro hβ
  have hc0 : σ.mat.charpoly.coeff 0 ≠ 0 := by
    intro h0; apply hσ.1; rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hirr : Irreducible σ.mat.charpoly := irreducible_of_pisot hP hc0
  have hroot : (σ.mat.charpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) :=
    (rootMultiplicity_pos (hP.1.map _).ne_zero).1 (by rw [hP.2.2.1]; norm_num)
  have hz : σ.mat.charpoly.eval m = 0 := by
    have h1 : (σ.mat.charpoly.map (Int.castRingHom ℂ)).eval ((m : ℤ) : ℂ) = 0 := by
      have h := hroot
      rw [IsRoot, hβ] at h
      simpa using h
    rw [eval_intCast_map] at h1
    simpa using h1
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr hz : (X - C m) ∣ σ.mat.charpoly)
  rcases hirr.isUnit_or_isUnit hq with h | h
  · exact not_isUnit_X_sub_C m h
  · have hdeg : σ.mat.charpoly.natDegree = n := by
      simpa using σ.mat.charpoly_natDegree_eq_dim
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hP.1.ne_zero hq
    rw [hq, natDegree_mul (X_sub_C_ne_zero m) hq0, natDegree_X_sub_C,
      natDegree_eq_zero_of_isUnit h] at hdeg
    omega

end Subst

end PisotSpec
