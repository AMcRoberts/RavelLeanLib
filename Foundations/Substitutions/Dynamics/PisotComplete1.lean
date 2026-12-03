import Foundations.Substitutions.Dynamics.PisotParallel
import Foundations.Substitutions.Dynamics.PisotQbeta
import Foundations.Substitutions.Dynamics.PisotTrapSpec

/-!
# Completeness, step C1: exact lengths are a positive multiple of the spec lengths
-/

open Polynomial Matrix

namespace PisotSpec

variable {n : ℕ}

lemma irreducible_rat_of_pisot (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) (hP : IsPisotPoly M.charpoly β)
    (hdet : M.det ≠ 0) : Irreducible ((M.charpoly).map (Int.castRingHom ℚ)) := by
  have hc0 : M.charpoly.coeff 0 ≠ 0 := by
    intro h0; apply hdet; rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.1.isPrimitive).1
    (irreducible_of_pisot hP hc0)

lemma pisot_real_root (p : ℤ[X]) (β : ℝ) (hP : IsPisotPoly p β) :
    (p.map (Int.castRingHom ℝ)).eval β = 0 := by
  have hr : (p.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
    by_contra hn
    have := hP.2.2.1
    rw [rootMultiplicity_eq_zero hn] at this
    exact absurd this (by norm_num)
  rw [IsRoot.def] at hr
  have e : (p.map (Int.castRingHom ℂ)).eval (β : ℂ) = (((p.map (Int.castRingHom ℝ)).eval β : ℝ) : ℂ) := by
    simp [eval_map, eval₂_eq_sum_range]
  rw [e] at hr; exact_mod_cast hr

theorem exact_lengths (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ) (hP : IsPisotPoly M.charpoly β)
    (hdet : M.det ≠ 0) (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a)
    (hℓ : ∀ b, ℓ b * β = ∑ a, ℓ a * (M a b : ℝ)) :
    ∃ (w : Fin n → Fin n → ℚ) (lam : ℝ), 0 < lam ∧ ∀ a, realVal (w a) β = lam * ℓ a := by
  have hirr := irreducible_rat_of_pisot M β hP hdet
  obtain ⟨w, hw0, hweig⟩ := exists_rat_left_eigen M hirr β (pisot_real_root _ β hP)
  set A := M.map (Int.castRingHom ℝ)
  set x : Fin n → ℝ := fun a => realVal (w a) β
  have hx : Aᵀ *ᵥ x = β • x := by
    ext b
    simp only [mulVec, dotProduct, transpose_apply, A, Matrix.map_apply, eq_intCast, Pi.smul_apply,
      smul_eq_mul]
    rw [← hweig b]
  have hℓA : Aᵀ *ᵥ ℓ = β • ℓ := by
    ext b
    simp only [mulVec, dotProduct, transpose_apply, A, Matrix.map_apply, eq_intCast, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_comm β, hℓ b]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hℓ0 : ℓ ≠ 0 := by
    intro h
    have hn : 0 < n := by
      by_contra h0; push Not at h0
      have : n = 0 := by omega
      subst this
      exact hw0 (funext fun i => i.elim0)
    have := hpos ⟨0, hn⟩; rw [h] at this; simp at this
  obtain ⟨c, hc0, hxc⟩ := left_eigen_parallel M β hP hdet x ℓ hw0 hℓ0 hx hℓA
  rcases lt_or_gt_of_ne hc0 with hneg | hpos'
  · refine ⟨fun a => -w a, -c, by linarith, fun a => ?_⟩
    have : realVal (-w a) β = -realVal (w a) β := by
      simp [realVal, Finset.sum_neg_distrib]
    rw [this]
    have := congrFun hxc a
    simp only [x, Pi.smul_apply, smul_eq_mul] at this
    rw [this]; ring
  · refine ⟨w, c, hpos', fun a => ?_⟩
    have := congrFun hxc a
    simpa [x] using this

end PisotSpec
