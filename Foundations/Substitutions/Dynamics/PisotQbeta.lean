import Foundations.Substitutions.Dynamics.PisotIndep
import Foundations.Substitutions.Dynamics.PisotCharpoly

/-!
# Exact left eigenvectors in `ℚ(β)`

* `exists_vec_of_poly`: every value `f(β)`, `f ∈ ℚ[X]`, is `realVal w β` for a coefficient
  vector `w : Fin N → ℚ` (reduce `f` mod the monic degree-`N` polynomial `p`).
* `exists_rat_left_eigen`: for an integer matrix with a real characteristic root `β`, there
  are coefficient vectors `w a` whose real values form a nonzero left `β`-eigenvector.
  (Kernel vector over the field `AdjoinRoot (minpoly ℚ β)`, pushed to `ℝ` by `root ↦ β`;
  no irreducibility of the characteristic polynomial is used.)
-/

open Polynomial Matrix

namespace PisotSpec

variable {N : ℕ}

theorem exists_vec_of_poly (p : ℚ[X]) (hm : p.Monic) (hdeg : p.natDegree = N) (β : ℝ)
    (hβ : (p.map (algebraMap ℚ ℝ)).eval β = 0) (f : ℚ[X]) :
    ∃ w : Fin N → ℚ, realVal w β = (f.map (algebraMap ℚ ℝ)).eval β := by
  set g := f %ₘ p
  have hg : (f.map (algebraMap ℚ ℝ)).eval β = (g.map (algebraMap ℚ ℝ)).eval β := by
    have h := modByMonic_add_div f p
    conv_lhs => rw [← h]
    simp [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hβ, g]
  have hgdeg : g.natDegree < N ∨ g = 0 := by
    by_cases h0 : g = 0
    · exact Or.inr h0
    · left
      have := degree_modByMonic_lt f hm
      rw [degree_eq_natDegree h0, degree_eq_natDegree hm.ne_zero, hdeg] at this
      exact_mod_cast this
  refine ⟨fun i => g.coeff i, ?_⟩
  rw [hg, realVal, eval_map, eval₂_eq_sum_range' (algebraMap ℚ ℝ) (n := N)]
  · rw [Finset.sum_range]
    simp
  · rcases hgdeg with h | h
    · exact h
    · rw [h, natDegree_zero]
      rcases Nat.eq_zero_or_pos N with hN | hN
      · exfalso; subst hN
        have : p = 1 := eq_one_of_monic_natDegree_zero hm hdeg
        rw [this] at hβ; simp at hβ
      · exact hN

variable {n : ℕ}

theorem exists_rat_left_eigen (M : Matrix (Fin n) (Fin n) ℤ) (β : ℝ)
    (hβ : ((M.charpoly).map (Int.castRingHom ℝ)).eval β = 0) :
    ∃ w : Fin n → Fin n → ℚ, (fun a => realVal (w a) β) ≠ 0 ∧
      ∀ b, ∑ a, (M a b : ℝ) * realVal (w a) β = β * realVal (w b) β := by
  set q := (M.charpoly).map (Int.castRingHom ℚ)
  have hqm : q.Monic := (charpoly_monic M).map _
  have hqdeg : q.natDegree = n := by simp [q, (charpoly_monic M).natDegree_map, charpoly_natDegree_eq_dim]
  have hqβ : (q.map (algebraMap ℚ ℝ)).eval β = 0 := by
    rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ))
      (Int.castRingHom ℝ)]; exact hβ
  have hint : IsIntegral ℚ β := ⟨q, hqm, by rw [← eval_map]; exact hqβ⟩
  set p := minpoly ℚ β with hp
  haveI : Fact (Irreducible p) := ⟨minpoly.irreducible hint⟩
  have hpq : p ∣ q := minpoly.dvd ℚ β (by rw [aeval_def, ← eval_map]; exact hqβ)
  set K := AdjoinRoot p
  have hroot : (p.map (algebraMap ℚ ℝ)).eval β = 0 := by
    rw [eval_map, ← aeval_def]; exact minpoly.aeval ℚ β
  set φ : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) β (by rw [← eval_map]; exact hroot)
  set MK : Matrix (Fin n) (Fin n) K := M.map (Int.castRingHom K)
  have hdetK : (Matrix.scalar (Fin n) (AdjoinRoot.root p) - MKᵀ).det = 0 := by
    rw [show Matrix.scalar (Fin n) (AdjoinRoot.root p) - MKᵀ = (Matrix.scalar (Fin n) (AdjoinRoot.root p) - MK)ᵀ by
      rw [transpose_sub]; simp, det_transpose, ← eval_charpoly,
      show MK.charpoly = (M.charpoly).map (Int.castRingHom K) from charpoly_map M _]
    have : (M.charpoly).map (Int.castRingHom K) = q.map (algebraMap ℚ K) := by
      rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ K).comp (Int.castRingHom ℚ))
        (Int.castRingHom K)]
    rw [this, eval_map]
    obtain ⟨r, hr⟩ := hpq
    rw [hr, eval₂_mul]
    exact mul_eq_zero_of_left (AdjoinRoot.eval₂_root p) _
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetK
  have hpoly : ∀ a, ∃ f : ℚ[X], AdjoinRoot.mk p f = y a := fun a => AdjoinRoot.mk_surjective (y a)
  choose f hf using hpoly
  have hval : ∀ a, φ (y a) = ((f a).map (algebraMap ℚ ℝ)).eval β := by
    intro a; rw [← hf a, AdjoinRoot.lift_mk, eval_map]
  choose w hw using fun a => exists_vec_of_poly q hqm hqdeg β hqβ (f a)
  refine ⟨w, ?_, ?_⟩
  · intro h0
    apply hy0
    funext a
    have h1 := congrFun h0 a
    simp only [Pi.zero_apply, hw, ← hval] at h1
    exact (map_eq_zero_iff φ φ.injective).1 h1
  · intro b
    have hb := congrFun hy b
    simp only [sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hb
    have hb' := congrArg φ hb
    simp only [mulVec, dotProduct, transpose_apply, MK, Matrix.map_apply, map_sum, map_mul,
      Matrix.scalar_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, eq_intCast, map_intCast] at hb'
    simp only [hw, ← hval]
    rw [AdjoinRoot.lift_root] at hb'
    rw [← hb']

end PisotSpec
