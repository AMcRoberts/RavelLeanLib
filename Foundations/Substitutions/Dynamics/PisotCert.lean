import Foundations.Substitutions.Dynamics.PisotStein
import Foundations.Substitutions.Dynamics.PisotCharpoly
import Foundations.Substitutions.Dynamics.PisotSign
import Foundations.Substitutions.Dynamics.PisotBracket

/-!
# Pisot certificate for an integer matrix (soundness)

Every hypothesis of `pisot_of_cert` is a finite exact check over `ℤ`/`ℚ`:

* `c` agrees with `det (t·1 - M)` at `t = 0..n` (so `c = M.charpoly`);
* `1 < lo ≤ hi`, `c(lo) < 0 < c(hi)` (a root `β ∈ [lo, hi]`);
* `|c'(lo)| > (hi - lo) · derivBound c' (max |lo| |hi|)` (`β` is a simple root);
* Stein: `P = Lᵀ diag D L` with at most one negative pivot, and
  `P - Mᵀ P M = Lqᵀ diag Dq Lq` with `Dq > 0`, `det Lq ≠ 0`.

Conclusion: `M.charpoly` is a Pisot polynomial (`IsPisotPoly`), hence (with `det M ≠ 0`)
irreducible by `irreducible_of_pisot`.
-/

open Polynomial Matrix

namespace PisotSpec

variable {n : ℕ}

lemma eval_complex_of_real (p : ℤ[X]) (r : ℝ) :
    (p.map (Int.castRingHom ℂ)).eval (r : ℂ) = (((p.map (Int.castRingHom ℝ)).eval r : ℝ) : ℂ) := by
  simp [eval_map, eval₂_eq_sum_range]

lemma eval_real_of_rat (p : ℤ[X]) (q : ℚ) :
    (p.map (Int.castRingHom ℝ)).eval (q : ℝ) = (((p.map (Int.castRingHom ℚ)).eval q : ℚ) : ℝ) := by
  simp [eval_map, eval₂_eq_sum_range]

lemma map_rat_real (p : ℤ[X]) :
    (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = p.map (Int.castRingHom ℝ) := by
  rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]

theorem pisot_of_cert (M : Matrix (Fin n) (Fin n) ℤ) (c : ℤ[X]) (hdeg : c.natDegree ≤ n)
    (hval : ∀ t ∈ Finset.range (n + 1), c.eval (t : ℤ) = (Matrix.scalar (Fin n) (t : ℤ) - M).det)
    (lo hi : ℚ) (h1 : 1 < lo) (hlh : lo ≤ hi)
    (hlo : (c.map (Int.castRingHom ℚ)).eval lo < 0) (hhi : 0 < (c.map (Int.castRingHom ℚ)).eval hi)
    (hder : (hi - lo) * derivBound (derivative (c.map (Int.castRingHom ℚ))) (max |lo| |hi|) <
      |(derivative (c.map (Int.castRingHom ℚ))).eval lo|)
    (L Lq : Matrix (Fin n) (Fin n) ℚ) (D Dq : Fin n → ℚ) (i₀ : Fin n)
    (hD : ∀ i, i ≠ i₀ → 0 ≤ D i) (hDq : ∀ i, 0 < Dq i) (hLq : Lq.det ≠ 0)
    (hS : Lᵀ * diagonal D * L - (M.map (Int.castRingHom ℚ))ᵀ * (Lᵀ * diagonal D * L) * M.map (Int.castRingHom ℚ)
      = Lqᵀ * diagonal Dq * Lq) :
    ∃ β : ℝ, IsPisotPoly M.charpoly β := by
  have hc : c = M.charpoly := charpoly_eq_of_evals M c hdeg hval
  subst hc
  set c := M.charpoly
  -- a real root in the bracket
  set f : ℝ → ℝ := fun x => (c.map (Int.castRingHom ℝ)).eval x
  have hmem : (0 : ℝ) ∈ Set.Icc (f lo) (f hi) := by
    simp only [f, eval_real_of_rat]
    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
  obtain ⟨β, ⟨hβ1, hβ2⟩, hβ0⟩ := intermediate_value_Icc (by exact_mod_cast hlh)
    ((Polynomial.continuous _).continuousOn) hmem
  have hβgt : 1 < β := lt_of_lt_of_le (by exact_mod_cast h1) hβ1
  have hβroot : (c.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
    rw [IsRoot.def, eval_complex_of_real]; simp only [f] at hβ0; rw [hβ0, Complex.ofReal_zero]
  -- real Stein data
  set R : ℚ →+* ℝ := Rat.castHom ℝ
  set A : Matrix (Fin n) (Fin n) ℝ := M.map (Int.castRingHom ℝ)
  set Lr := L.map R
  set Dr : Fin n → ℝ := fun i => (D i : ℝ)
  have hAC : A.map (algebraMap ℝ ℂ) = M.map (Int.castRingHom ℂ) := by
    ext i j; simp [A]
  have hQpos : ∀ u : Fin n → ℂ, u ≠ 0 →
      0 < form (Lrᵀ * Matrix.diagonal Dr * Lr - Aᵀ * (Lrᵀ * Matrix.diagonal Dr * Lr) * A) u := by
    intro u hu
    have hSr := congrArg R.mapMatrix hS
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map,
      Matrix.diagonal_map (map_zero R)] at hSr
    have hA' : (M.map (Int.castRingHom ℚ)).map R = A := by ext i j; simp [A, R]
    rw [hA'] at hSr
    rw [show (Matrix.diagonal fun i => R (D i)) = Matrix.diagonal Dr by rfl] at hSr
    rw [hSr, form_LDL]
    have hLqu : (Lq.map R).map (algebraMap ℝ ℂ) *ᵥ u ≠ 0 := by
      intro h0
      have hdet : ((Lq.map R).map (algebraMap ℝ ℂ)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, h0⟩
      rw [Matrix.map_map, ← RingHom.coe_comp] at hdet
      set g := (algebraMap ℝ ℂ).comp R
      rw [show Lq.map ⇑g = g.mapMatrix Lq from rfl, ← RingHom.map_det] at hdet
      exact hLq ((map_eq_zero_iff g g.injective).1 hdet)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hLqu
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => ((Dq j : ℚ) : ℝ) * Complex.normSq
      (((Lq.map R).map (algebraMap ℝ ℂ) *ᵥ u) j)) (fun j _ => mul_nonneg (by exact_mod_cast (hDq j).le)
      (Complex.normSq_nonneg _)) (Finset.mem_univ i))
    exact mul_pos (by exact_mod_cast hDq i) (Complex.normSq_pos.2 hi)
  refine ⟨β, charpoly_monic M, hβgt, ?_, ?_⟩
  · -- simple root: c'(β) ≠ 0 by the proven sign test
    set v := derivative (c.map (Int.castRingHom ℚ))
    have hvlo : v.eval lo ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hder
      have : 0 ≤ (hi - lo) * derivBound v (max |lo| |hi|) := by
        apply mul_nonneg (by linarith)
        unfold derivBound
        exact Finset.sum_nonneg fun k _ => by
          have : (0 : ℚ) ≤ max |lo| |hi| := le_max_of_le_left (abs_nonneg _)
          positivity
      linarith
    have hsgn := sign_eq_of_bound v lo hi β hβ1 hβ2 hder
    have hvβ : (v.map (algebraMap ℚ ℝ)).eval β ≠ 0 := by
      intro h0; rw [h0, sign_zero] at hsgn
      exact hvlo (sign_eq_zero_iff.1 hsgn.symm)
    have hne0 : c.map (Int.castRingHom ℂ) ≠ 0 := ((charpoly_monic M).map _).ne_zero
    have hpos := (rootMultiplicity_pos hne0).2 hβroot
    have hnot : ¬ 1 < rootMultiplicity (β : ℂ) (c.map (Int.castRingHom ℂ)) := by
      rw [one_lt_rootMultiplicity_iff_isRoot hne0]
      rintro ⟨_, hd⟩
      apply hvβ
      rw [IsRoot.def, derivative_map, eval_complex_of_real] at hd
      have : (v.map (algebraMap ℚ ℝ)) = (derivative c).map (Int.castRingHom ℝ) := by
        simp only [v, derivative_map, map_rat_real]
      rw [this]; exact_mod_cast hd
    omega
  · -- every other root is inside the unit disk
    intro z hz hzβ
    by_contra hge; push Not at hge
    have hzroot : (c.map (Int.castRingHom ℂ)).IsRoot z :=
      (mem_roots ((charpoly_monic M).map _).ne_zero).1 hz
    obtain ⟨wz, hwz0, hwz⟩ := eigenvector_of_root M z hzroot
    obtain ⟨wβ, hwβ0, hwβ⟩ := eigenvector_of_root M β hβroot
    rw [← hAC] at hwz hwβ
    have hβn : 1 ≤ ‖(β : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hβgt.le
    exact stein_no_two A Lr Dr i₀ (fun i hi => by simp only [Dr]; exact_mod_cast hD i hi) hQpos wβ wz β z hwβ0 hwz0
      (Ne.symm hzβ) hwβ hwz hβn hge

theorem pisot_of_cert2 (M : Matrix (Fin n) (Fin n) ℤ) (c : ℤ[X]) (hdeg : c.natDegree ≤ n)
    (hval : ∀ t ∈ Finset.range (n + 1), c.eval (t : ℤ) = (Matrix.scalar (Fin n) (t : ℤ) - M).det)
    (lo hi : ℚ) (h1 : 1 < lo) (hlh : lo ≤ hi)
    (hlo : (c.map (Int.castRingHom ℚ)).eval lo < 0) (hhi : 0 < (c.map (Int.castRingHom ℚ)).eval hi)
    (hder2 : ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ hi → (derivative (c.map (Int.castRingHom ℝ))).eval x ≠ 0)
    (L Lq : Matrix (Fin n) (Fin n) ℚ) (D Dq : Fin n → ℚ) (i₀ : Fin n)
    (hD : ∀ i, i ≠ i₀ → 0 ≤ D i) (hDq : ∀ i, 0 < Dq i) (hLq : Lq.det ≠ 0)
    (hS : Lᵀ * diagonal D * L - (M.map (Int.castRingHom ℚ))ᵀ * (Lᵀ * diagonal D * L) * M.map (Int.castRingHom ℚ)
      = Lqᵀ * diagonal Dq * Lq) :
    ∃ β : ℝ, IsPisotPoly M.charpoly β := by
  have hc : c = M.charpoly := charpoly_eq_of_evals M c hdeg hval
  subst hc
  set c := M.charpoly
  -- a real root in the bracket
  set f : ℝ → ℝ := fun x => (c.map (Int.castRingHom ℝ)).eval x
  have hmem : (0 : ℝ) ∈ Set.Icc (f lo) (f hi) := by
    simp only [f, eval_real_of_rat]
    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
  obtain ⟨β, ⟨hβ1, hβ2⟩, hβ0⟩ := intermediate_value_Icc (by exact_mod_cast hlh)
    ((Polynomial.continuous _).continuousOn) hmem
  have hβgt : 1 < β := lt_of_lt_of_le (by exact_mod_cast h1) hβ1
  have hβroot : (c.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
    rw [IsRoot.def, eval_complex_of_real]; simp only [f] at hβ0; rw [hβ0, Complex.ofReal_zero]
  -- real Stein data
  set R : ℚ →+* ℝ := Rat.castHom ℝ
  set A : Matrix (Fin n) (Fin n) ℝ := M.map (Int.castRingHom ℝ)
  set Lr := L.map R
  set Dr : Fin n → ℝ := fun i => (D i : ℝ)
  have hAC : A.map (algebraMap ℝ ℂ) = M.map (Int.castRingHom ℂ) := by
    ext i j; simp [A]
  have hQpos : ∀ u : Fin n → ℂ, u ≠ 0 →
      0 < form (Lrᵀ * Matrix.diagonal Dr * Lr - Aᵀ * (Lrᵀ * Matrix.diagonal Dr * Lr) * A) u := by
    intro u hu
    have hSr := congrArg R.mapMatrix hS
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map,
      Matrix.diagonal_map (map_zero R)] at hSr
    have hA' : (M.map (Int.castRingHom ℚ)).map R = A := by ext i j; simp [A, R]
    rw [hA'] at hSr
    rw [show (Matrix.diagonal fun i => R (D i)) = Matrix.diagonal Dr by rfl] at hSr
    rw [hSr, form_LDL]
    have hLqu : (Lq.map R).map (algebraMap ℝ ℂ) *ᵥ u ≠ 0 := by
      intro h0
      have hdet : ((Lq.map R).map (algebraMap ℝ ℂ)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, h0⟩
      rw [Matrix.map_map, ← RingHom.coe_comp] at hdet
      set g := (algebraMap ℝ ℂ).comp R
      rw [show Lq.map ⇑g = g.mapMatrix Lq from rfl, ← RingHom.map_det] at hdet
      exact hLq ((map_eq_zero_iff g g.injective).1 hdet)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hLqu
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => ((Dq j : ℚ) : ℝ) * Complex.normSq
      (((Lq.map R).map (algebraMap ℝ ℂ) *ᵥ u) j)) (fun j _ => mul_nonneg (by exact_mod_cast (hDq j).le)
      (Complex.normSq_nonneg _)) (Finset.mem_univ i))
    exact mul_pos (by exact_mod_cast hDq i) (Complex.normSq_pos.2 hi)
  refine ⟨β, charpoly_monic M, hβgt, ?_, ?_⟩
  · -- simple root: c'(β) ≠ 0 by the proven sign test
    have hne0 : c.map (Int.castRingHom ℂ) ≠ 0 := ((charpoly_monic M).map _).ne_zero
    have hpos := (rootMultiplicity_pos hne0).2 hβroot
    have hnot : ¬ 1 < rootMultiplicity (β : ℂ) (c.map (Int.castRingHom ℂ)) := by
      rw [one_lt_rootMultiplicity_iff_isRoot hne0]
      rintro ⟨_, hd⟩
      apply hder2 β hβ1 hβ2
      rw [IsRoot.def, derivative_map, eval_complex_of_real] at hd
      rw [derivative_map]; exact_mod_cast hd
    omega
  · -- every other root is inside the unit disk
    intro z hz hzβ
    by_contra hge; push Not at hge
    have hzroot : (c.map (Int.castRingHom ℂ)).IsRoot z :=
      (mem_roots ((charpoly_monic M).map _).ne_zero).1 hz
    obtain ⟨wz, hwz0, hwz⟩ := eigenvector_of_root M z hzroot
    obtain ⟨wβ, hwβ0, hwβ⟩ := eigenvector_of_root M β hβroot
    rw [← hAC] at hwz hwβ
    have hβn : 1 ≤ ‖(β : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hβgt.le
    exact stein_no_two A Lr Dr i₀ (fun i hi => by simp only [Dr]; exact_mod_cast hD i hi) hQpos wβ wz β z hwβ0 hwz0
      (Ne.symm hzβ) hwβ hwz hβn hge

end PisotSpec
