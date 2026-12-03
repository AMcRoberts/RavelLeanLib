import Foundations.Substitutions.Dynamics.PisotSignVec
import Foundations.Substitutions.Dynamics.PisotIrreducible

/-!
# Powers of the Pisot root are independent

`realVal_eq_zero_iff`: if `p ∈ ℤ[X]` is monic of degree `N`, irreducible over `ℚ`, and
`p(β) = 0`, then `Σ_{i<N} w_i β^i = 0 ⟺ w = 0`. Completeness of the automaton uses this:
an overlap boundary that is exactly zero in `ℝ` is exactly the zero vector in `ℚ(β)`.
-/

open Polynomial

namespace PisotSpec

variable {N : ℕ}

noncomputable def vecPoly (w : Fin N → ℚ) : ℚ[X] := ∑ i, C (w i) * X ^ (i : ℕ)

lemma vecPoly_aeval (w : Fin N → ℚ) (x : ℝ) : aeval x (vecPoly w) = realVal w x := by
  simp [vecPoly, realVal, map_sum]

lemma vecPoly_degree_lt (w : Fin N → ℚ) : (vecPoly w).degree < N := by
  unfold vecPoly
  exact degree_sum_fin_lt w

lemma vecPoly_coeff (w : Fin N → ℚ) (i : Fin N) : (vecPoly w).coeff i = w i := by
  simp only [vecPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [if_neg]; exact fun h => hj (Fin.ext h.symm)
  · simp

theorem realVal_eq_zero_iff (p : ℤ[X]) (hm : p.Monic) (hdeg : p.natDegree = N)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ))) (β : ℝ)
    (hβ : (p.map (Int.castRingHom ℝ)).eval β = 0) (w : Fin N → ℚ) :
    realVal w β = 0 ↔ w = 0 := by
  constructor
  · intro h0
    set q := p.map (Int.castRingHom ℚ)
    have hqm : q.Monic := hm.map _
    have hqβ : aeval β q = 0 := by
      rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]
      simpa [eval_map] using hβ
    have hint : IsIntegral ℚ β := ⟨q, hqm, hqβ⟩
    have hmin : minpoly ℚ β = q := (minpoly.eq_of_irreducible_of_monic hirr hqβ hqm).symm
    have hdvd : minpoly ℚ β ∣ vecPoly w := minpoly.dvd ℚ β (by rw [vecPoly_aeval]; exact h0)
    by_contra hw
    have hne : vecPoly w ≠ 0 := by
      intro hz; apply hw; funext i
      have := vecPoly_coeff w i; rw [hz, coeff_zero] at this; exact this.symm
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [hmin, hm.natDegree_map, hdeg] at h1
    have h2 := vecPoly_degree_lt w
    rw [degree_eq_natDegree hne] at h2
    have : (vecPoly w).natDegree < N := by exact_mod_cast h2
    omega
  · rintro rfl; simp [realVal]

end PisotSpec
