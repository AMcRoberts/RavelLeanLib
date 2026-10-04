import Foundations.Substitutions.NeighborArith
import Foundations.Substitutions.GreedyStableEnergy

/-!
# Sup-norm contraction of a power of the companion matrix on the stable hyperplane

For `v ∈ ker ℓβ`, `(C^K v)_i = Σ_j M_ij v_j` with `M_ij = (C^K)_ij − β^{K+j} r_i / P`, because the
row `(β^j)_j` annihilates `v`.  The numerator `P · M_ij` is an exact element of `ℚ[β]`, so the
sup-norm contraction factor of `C^K` on the stable hyperplane is certified by sign tests.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.Spectral.RationalLyapunov Foundations.RootIsolation
open scoped Matrix BigOperators

noncomputable section

variable {rel : List ℤ}

/-- The `K`-th power of the real companion action. -/
def cpow (rel : List ℤ) (K : ℕ) (v : Fin rel.length → ℝ) : Fin rel.length → ℝ :=
  (fun w => (realGreedyCompanion rel).mulVec w)^[K] v

theorem mulβ_iter_eq (K : ℕ) (x : QV rel) :
    (mulβ rel)^[K] x = ((greedyBoundMatrix rel) ^ K).mulVec x := by
  induction K generalizing x with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply, ih, mulβ]
    rw [Matrix.mulVec_mulVec, ← pow_succ]

theorem cpow_eq (K : ℕ) (v : Fin rel.length → ℝ) :
    cpow rel K v = ((realGreedyCompanion rel) ^ K).mulVec v := by
  unfold cpow
  induction K generalizing v with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply, ih, Matrix.mulVec_mulVec, ← pow_succ]

theorem realGreedyCompanion_pow_apply (K : ℕ) (i j : Fin rel.length) :
    ((realGreedyCompanion rel) ^ K) i j = (((greedyBoundMatrix rel) ^ K) i j : ℝ) := by
  have : realGreedyCompanion rel = (greedyBoundMatrix rel).map (Rat.castHom ℝ) := rfl
  rw [this, ← Matrix.map_pow]
  rfl

theorem mulβ_iter_qpow (K : ℕ) (i j : Fin rel.length) :
    ((mulβ rel)^[K] (qpow rel j)) i = ((greedyBoundMatrix rel) ^ K) i j := by
  rw [mulβ_iter_eq]
  unfold qpow
  simp [Matrix.mulVec_single_one]

/-- The exact numerator `P · M_ij`. -/
def pmEntry (rel : List ℤ) (K : ℕ) (i j : Fin rel.length) : QV rel :=
  ((betaPower rel K (qpow rel j)) i) • derivq rel - betaPower rel (K + j.val) (rq rel i)

theorem qeval_pmEntry (D : GreedyMethodDomain rel) (K : ℕ) (i j : Fin rel.length) :
    qeval D.β (pmEntry rel K i j) =
      (((greedyBoundMatrix rel) ^ K) i j : ℝ) * realEvaluation D.β (principalRight D) -
        D.β ^ (K + j.val) * principalRight D i := by
  unfold pmEntry
  simp only [betaPower_eq]
  rw [qeval_sub, qeval_smul, qeval_derivq, qeval_mulβ_iter D.pos D.β D.root, qeval_rq,
    mulβ_iter_qpow]

/-- **Contraction of `C^K` on the stable hyperplane in the sup norm.** -/
theorem cpow_entry_le (D : GreedyMethodDomain rel)
    (hP : 0 < realEvaluation D.β (principalRight D)) (K : ℕ)
    (bnd : Fin rel.length → Fin rel.length → ℚ)
    (hb : ∀ i j, |qeval D.β (pmEntry rel K i j)| ≤
      (bnd i j : ℝ) * realEvaluation D.β (principalRight D))
    (v : Fin rel.length → ℝ) (hv : InStable D.β v) (i : Fin rel.length) :
    |cpow rel K v i| ≤ (∑ j, (bnd i j : ℝ)) * ‖v‖ := by
  set P := realEvaluation D.β (principalRight D) with hPdef
  have hent : ∀ j, ((realGreedyCompanion rel) ^ K) i j =
      qeval D.β (pmEntry rel K i j) / P + D.β ^ (K + j.val) * principalRight D i / P := by
    intro j
    rw [realGreedyCompanion_pow_apply, qeval_pmEntry]
    field_simp
    ring
  have hker : ∑ j, D.β ^ (K + j.val) * principalRight D i / P * v j = 0 := by
    have h0 : realEvaluation D.β v = 0 := hv
    unfold realEvaluation at h0
    have : ∑ j, D.β ^ (K + j.val) * principalRight D i / P * v j =
        (D.β ^ K * principalRight D i / P) * ∑ j, v j * D.β ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    rw [this, h0, mul_zero]
  have hexp : cpow rel K v i = ∑ j, qeval D.β (pmEntry rel K i j) / P * v j := by
    rw [cpow_eq]
    simp only [Matrix.mulVec, dotProduct, hent, add_mul, Finset.sum_add_distrib, hker, add_zero]
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_div, abs_of_pos hP]
  have h1 : |qeval D.β (pmEntry rel K i j)| / P ≤ (bnd i j : ℝ) := by
    rw [div_le_iff₀ hP]; exact hb i j
  have h2 : |v j| ≤ ‖v‖ := by simpa using norm_le_pi_norm v j
  exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (by positivity) h1)

end

end Foundations.Substitutions
