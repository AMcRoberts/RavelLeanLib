import Foundations.Substitutions.Dynamics.PisotExactCounts

/-! # The CA mass gap is the substitution's spectral gap

For an invertible Pisot substitution on any alphabet, let `θ` be the
largest modulus of the contracting eigenvalues, so `θ < 1`. By the exact
spectral counts, the number of each letter in the `K`-th iterate is the
time mode `c β^K` plus exactly the sum of the contracting modes, and that
sum is bounded by `C θ^K`. The decay rate of every CA counting deviation
is the substitution's contraction rate; the mass is `-log θ`.
-/

open Polynomial Matrix

namespace PisotSpec

variable {n : ℕ}

/-- The largest modulus of a contracting eigenvalue. -/
noncomputable def contractionRate (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) : ℝ :=
  (((M.charpoly.map (Int.castRingHom ℂ)).roots.toFinset.erase (β : ℂ)).sup fun μ => ‖μ‖₊ : NNReal)

theorem beta_mem_roots (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) (hP : IsPisotPoly M.charpoly β) :
    (β : ℂ) ∈ (M.charpoly.map (Int.castRingHom ℂ)).roots.toFinset := by
  have hpC0 : M.charpoly.map (Int.castRingHom ℂ) ≠ 0 := (hP.1.map _).ne_zero
  have hβroot : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
    by_contra hnr
    have h := hP.2.2.1
    rw [rootMultiplicity_eq_zero hnr] at h
    exact absurd h zero_ne_one
  exact Multiset.mem_toFinset.2 ((mem_roots hpC0).2 hβroot)

theorem contractionRate_lt_one (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) (hP : IsPisotPoly M.charpoly β) :
    contractionRate M β < 1 := by
  unfold contractionRate
  have h : ((M.charpoly.map (Int.castRingHom ℂ)).roots.toFinset.erase (β : ℂ)).sup
      (fun μ => ‖μ‖₊) < 1 := by
    refine (Finset.sup_lt_iff zero_lt_one).mpr fun μ hμ => ?_
    have small := hP.2.2.2 μ (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase hμ))
      (Finset.ne_of_mem_erase hμ)
    rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact small
  rw [← NNReal.coe_one, NNReal.coe_lt_coe]
  exact h

theorem contractionRate_nonneg (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) : 0 ≤ contractionRate M β :=
  NNReal.coe_nonneg _

theorem le_contractionRate (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) {μ : ℂ}
    (hμ : μ ∈ (M.charpoly.map (Int.castRingHom ℂ)).roots.toFinset) (ne : μ ≠ β) :
    ‖μ‖ ≤ contractionRate M β := by
  unfold contractionRate
  rw [← coe_nnnorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun μ => ‖μ‖₊) (Finset.mem_erase.mpr ⟨ne, hμ⟩)

/-- The CA mass gap: every letter count of every iterate differs from its
time mode by at most `C θ^K`, with `θ` the substitution's contraction rate. -/
theorem exact_gap (σ : Subst n) (β : ℝ) (hP : IsPisotPoly σ.mat.charpoly β)
    (hdet : σ.mat.det ≠ 0) (a b : Fin n) :
    ∃ cβ : ℂ, ∃ C : ℝ, ∀ K : ℕ,
      ‖(((σ.iter K b).count a : ℕ) : ℂ) - cβ * (β : ℂ) ^ K‖ ≤ C * contractionRate σ.mat β ^ K := by
  obtain ⟨c, hc⟩ := exact_counts σ β hP hdet a b
  let βs : (σ.mat.charpoly.map (Int.castRingHom ℂ)).roots.toFinset :=
    ⟨β, beta_mem_roots σ.mat β hP⟩
  refine ⟨c βs, ∑ μ, ‖c μ‖, fun K => ?_⟩
  rw [hc K, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ βs), add_sub_cancel_left,
    Finset.sum_mul]
  have θ0 := contractionRate_nonneg σ.mat β
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ hμ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun μ _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg θ0 K)))
  have ne : (μ : ℂ) ≠ β := fun h => (Finset.ne_of_mem_erase hμ) (Subtype.ext h)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (le_contractionRate σ.mat β μ.2 ne) K) (norm_nonneg _)

end PisotSpec
