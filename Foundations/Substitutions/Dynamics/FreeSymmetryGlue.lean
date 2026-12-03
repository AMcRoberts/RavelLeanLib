import Mathlib
import Foundations.Substitutions.Dynamics.SymmetricPerronInvariance

/-!
# A free symmetry divides the gluing index (no class condition)

`M` is an `n × n` rational matrix, `f` irreducible with `dim ker f(M) = deg f` (the Perron factor), `π` a letter
permutation commuting with `M` whose orbits all have size `g` (parametrised by `e : O × Fin g ≃ Fin n`,
`e (o, j) = π^j o`), and `w` a real functional, constant on orbits, nonzero on `ker f(M)`, killing the rest parts of
the splitting. If `G • e_i = p + q` with `f(M) p = 0` and `w(q) = 0` for every basis vector (an integral splitting
constant `G`, e.g. `|GP|` via `card_smul_mem_glue`), then `g ∣ G`.

Proof. `(1 − π)` maps `ker f(M)` into an `M`-invariant subspace killed by `w`, so it is zero
(`invariant_subspace_trivial`): Perron-lattice vectors are constant on orbits. Applying `w`:
`G · w_i = g · Σ_{o ∈ O} p_o w_o`, so on `O` the vector `w_O ≠ 0` is an eigenvector of an integer matrix with
eigenvalue `G / g`; a rational eigenvalue of an integer matrix is an integer.

This is `symmetric_glue` without the class condition on the symmetry-fixed space. For a swap-closed trap
(`TrapSwapRank`: the swap commutes with the trap matrix, preserves the overlap length and is free) it gives: every
swap-invariant trap class has even gluing index; for the deck group `G` of a Galois cover, `|G|` divides the
gluing index of the cover's substitution.
-/

namespace Foundations.Substitutions.Dynamics.FreeSymmetryGlue

open Polynomial Matrix Module Foundations.Substitutions.Dynamics.SymmetricPerron

variable {n : ℕ}

/-- **Perron vectors are constant on the orbits of a symmetry preserving a functional nonzero on them.** -/
theorem perron_symmetric (M : Matrix (Fin n) (Fin n) ℚ) {f : ℚ[X]} (hf : Irreducible f)
    (hdim : finrank ℚ (V M f) = f.natDegree) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j, M (π i) (π j) = M i j) (w : Fin n → ℝ) (hw : ∀ i, w (π i) = w i)
    (hwV : ∃ v ∈ V M f, ∑ i, w i * (v i : ℝ) ≠ 0) (v : Fin n → ℚ) (hv : v ∈ V M f) :
    ∀ i, v (π i) = v i := by
  -- the permutation action commutes with `M`
  let P : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x i => x (π i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hPM : ∀ x, P (M *ᵥ x) = M *ᵥ P x := by
    intro x; ext i
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct]
    rw [← Equiv.sum_comp π]
    exact Finset.sum_congr rfl fun j _ => by rw [hπ]
  have hPpow : ∀ (k : ℕ) x, P (M ^ k *ᵥ x) = M ^ k *ᵥ P x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, hPM, ih]
  have hPf : ∀ x, P (aeval M f *ᵥ x) = aeval M f *ᵥ P x := by
    intro x
    rw [aeval_eq_sum_range, sum_mulVec, sum_mulVec, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mulVec, smul_mulVec, LinearMap.map_smul, hPpow]
  let W : Submodule ℚ (Fin n → ℚ) := (V M f).map (P - LinearMap.id)
  have hWV : W ≤ V M f := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ V M f := hx
    rw [mem_V] at hx' ⊢
    simp only [pact, LinearMap.sub_apply, LinearMap.id_apply, mulVec_sub] at hx' ⊢
    rw [← hPf, hx', map_zero, sub_zero]
  have hWM : ∀ x ∈ W, M *ᵥ x ∈ W := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨M *ᵥ x, ?_, ?_⟩
    · have hx' : x ∈ V M f := hx
      show M *ᵥ x ∈ V M f
      rw [mem_V] at hx' ⊢
      simp only [pact, mulVec_mulVec] at hx' ⊢
      have hc : aeval M f * M = M * aeval M f := by
        rw [aeval_eq_sum_range]
        exact (Commute.sum_left _ _ _ fun k _ => ((Commute.refl M).pow_left k).smul_left _).eq
      rw [hc, ← mulVec_mulVec, hx', mulVec_zero]
    · simp only [LinearMap.sub_apply, LinearMap.id_apply, mulVec_sub, hPM]
  -- `w` kills `W`
  have hwW : ∀ x ∈ W, ∑ i, w i * (x i : ℝ) = 0 := by
    rintro _ ⟨x, -, rfl⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, P, LinearMap.coe_mk,
      AddHom.coe_mk, Rat.cast_sub, mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    rw [← Equiv.sum_comp π (fun i => w i * (x i : ℝ))]
    exact Finset.sum_congr rfl fun i _ => by rw [hw]
  rcases invariant_subspace_trivial M hf hdim W hWV hWM with hbot | htop
  · intro i
    have : ((P - LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)) v) ∈ W := ⟨v, hv, rfl⟩
    rw [hbot, Submodule.mem_bot] at this
    have := congrFun this i
    simpa [P, sub_eq_zero] using this
  · exfalso
    obtain ⟨v0, hv0, hne⟩ := hwV
    rw [← htop] at hv0
    exact hne (hwW v0 hv0)

/-- A rational eigenvalue of an integer matrix with a nonzero real eigenvector is an integer. -/
theorem int_of_rat_eigen {m : Type*} [Fintype m] [DecidableEq m] (C : Matrix m m ℤ) (x : m → ℝ)
    (hx : x ≠ 0) (r : ℚ) (hr : (C.map (Int.castRingHom ℝ)) *ᵥ x = (r : ℝ) • x) : ∃ z : ℤ, (r : ℚ) = z := by
  have hdet : ((C.map (Int.castRingHom ℝ)) - (r : ℝ) • (1 : Matrix m m ℝ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨x, hx, ?_⟩
    rw [sub_mulVec, hr, smul_mulVec, one_mulVec, sub_self]
  have hroot : aeval (r : ℝ) C.charpoly = 0 := by
    have h1 : (C.map (Int.castRingHom ℝ)).charpoly.eval (r : ℝ) = 0 := by
      rw [Matrix.eval_charpoly]
      have : Matrix.scalar m (r : ℝ) - C.map (Int.castRingHom ℝ) =
          -((C.map (Int.castRingHom ℝ)) - (r : ℝ) • (1 : Matrix m m ℝ)) := by
        rw [Matrix.scalar_apply, neg_sub, Matrix.smul_one_eq_diagonal]
      rw [this, Matrix.det_neg, hdet, mul_zero]
    rw [Matrix.charpoly_map] at h1
    rw [aeval_def, algebraMap_int_eq, eval₂_eq_eval_map]
    exact h1
  have hrootQ : aeval r C.charpoly = 0 := by
    have : aeval (r : ℝ) C.charpoly = algebraMap ℚ ℝ (aeval r C.charpoly) := by
      rw [← aeval_algebraMap_apply]; rfl
    rw [this] at hroot
    exact (algebraMap ℚ ℝ).injective (by rw [hroot, map_zero])
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic (Matrix.charpoly_monic C) hrootQ
  exact ⟨z, by rw [← hz]; rfl⟩

/-- **A free symmetry divides the gluing index.** -/
theorem free_symmetry_dvd_glue (M : Matrix (Fin n) (Fin n) ℚ) {f : ℚ[X]} (hf : Irreducible f)
    (hdim : finrank ℚ (V M f) = f.natDegree) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j, M (π i) (π j) = M i j) (w : Fin n → ℝ) (hw : ∀ i, w (π i) = w i)
    (hwV : ∃ v ∈ V M f, ∑ i, w i * (v i : ℝ) ≠ 0)
    (G : ℕ) (hsplit : ∀ i : Fin n, ∃ p q : Fin n → ℤ, (G : ℤ) • (Pi.single i 1 : Fin n → ℤ) = p + q ∧
      (fun j => (p j : ℚ)) ∈ V M f ∧ ∑ j, w j * (q j : ℝ) = 0)
    (O : Finset (Fin n)) (g : ℕ) (hg : 0 < g) (e : O × Fin g ≃ Fin n)
    (he : ∀ oj : O × Fin g, e oj = (π ^ (oj.2 : ℕ)) oj.1) (hw0 : ∃ i, w i ≠ 0) : g ∣ G := by
  classical
  choose p q hpq hpV hq using hsplit
  have hsym : ∀ i, ∀ (k : ℕ) j, p i ((π ^ k) j) = p i j := by
    intro i k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      have := perron_symmetric M hf hdim π hπ w hw hwV _ (hpV i) j
      exact_mod_cast this
  have hwk : ∀ (k : ℕ) j, w ((π ^ k) j) = w j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih => intro j; rw [pow_succ, Equiv.Perm.mul_apply, ih, hw]
  -- `G w_i = g Σ_{o} p_i(o) w(o)`
  have hrel : ∀ i, (G : ℝ) * w i = g * ∑ o ∈ O, (p i o : ℝ) * w o := by
    intro i
    have h1 : (G : ℝ) * w i = ∑ j, w j * (p i j : ℝ) := by
      have hcoord : ∀ j, ((G : ℤ) • (Pi.single i 1 : Fin n → ℤ)) j = p i j + q i j := fun j =>
        congrFun (hpq i) j
      have : ∑ j, w j * (((G : ℤ) • (Pi.single i 1 : Fin n → ℤ)) j : ℝ) =
          ∑ j, w j * (p i j : ℝ) + ∑ j, w j * (q i j : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hcoord j]; push_cast; ring
      rw [hq i, add_zero] at this
      rw [← this]
      simp [Pi.single_apply, mul_comm]
    rw [h1, ← e.sum_comp (fun j => w j * (p i j : ℝ)), Fintype.sum_prod_type]
    simp only [he, hwk, hsym, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_coe_sort O]
    exact Finset.sum_congr rfl fun o _ => by ring
  -- restrict to `O`: an integer eigenvalue problem
  let C : Matrix O O ℤ := fun o o' => p o o'
  let x : O → ℝ := fun o => w o
  have hx : x ≠ 0 := by
    obtain ⟨i0, hi0⟩ := hw0
    obtain ⟨⟨o, j⟩, hoj⟩ := e.surjective i0
    intro h
    apply hi0
    rw [← hoj, he, hwk]
    exact congrFun h o
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hr : (C.map (Int.castRingHom ℝ)) *ᵥ x = (((G : ℚ) / g : ℚ) : ℝ) • x := by
    ext o
    have key : ∑ o' : O, (Int.castRingHom ℝ (C o o')) * x o' = ∑ j ∈ O, (p o j : ℝ) * w j := by
      rw [← Finset.sum_coe_sort O (fun j => (p o j : ℝ) * w j)]
      rfl
    have hro := hrel o
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    rw [key]
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hgR]
    show (∑ j ∈ O, (p o j : ℝ) * w j) * (g : ℝ) = (G : ℝ) * w o
    rw [hro]; ring
  obtain ⟨z, hz⟩ := int_of_rat_eigen C x hx ((G : ℚ) / g) hr
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hGz : (G : ℚ) = g * z := by rw [← hz]; field_simp
  have hGzI : (G : ℤ) = (g : ℤ) * z := by exact_mod_cast hGz
  exact Int.natCast_dvd_natCast.mp ⟨z, hGzI⟩

end Foundations.Substitutions.Dynamics.FreeSymmetryGlue
