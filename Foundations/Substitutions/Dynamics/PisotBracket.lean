import Foundations.Substitutions.Dynamics.PisotIrreducible

/-!
# Bracketing the Pisot root by sign changes

The automaton locates `β` by bisection on the sign of `p` over rationals `≥ 1`.
`bracket_of_signs`: a sign change of `p` on `[lo, hi]` with `lo ≥ 1` brackets `β`,
because every other real root of a Pisot polynomial has modulus `< 1`.
-/

open Polynomial

namespace PisotSpec

/-- A real root of `p` that is `≥ 1` is the Pisot root. -/
lemma real_root_ge_one_eq {p : ℤ[X]} {β r : ℝ} (hP : IsPisotPoly p β)
    (hr : (p.map (Int.castRingHom ℝ)).eval r = 0) (h1 : 1 ≤ r) : r = β := by
  have hpne : p.map (Int.castRingHom ℂ) ≠ 0 := (hP.1.map _).ne_zero
  have hroot : (r : ℂ) ∈ (p.map (Int.castRingHom ℂ)).roots := by
    rw [mem_roots hpne, IsRoot.def]
    have : (p.map (Int.castRingHom ℂ)).eval (r : ℂ) = (((p.map (Int.castRingHom ℝ)).eval r : ℝ) : ℂ) := by
      simp [eval_map, eval₂_eq_sum_range]
    rw [this, hr, Complex.ofReal_zero]
  by_contra hne
  have := hP.2.2.2 (r : ℂ) hroot (fun h => hne (Complex.ofReal_injective h))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
  linarith

/-- **Bracket invariant.** If `1 ≤ lo ≤ hi` and `p(lo) < 0 < p(hi)`, then `lo ≤ β ≤ hi`. -/
theorem bracket_of_signs {p : ℤ[X]} {β : ℝ} (hP : IsPisotPoly p β) (lo hi : ℚ)
    (h1 : 1 ≤ lo) (hlh : lo ≤ hi)
    (hlo : (p.map (Int.castRingHom ℚ)).eval lo < 0) (hhi : 0 < (p.map (Int.castRingHom ℚ)).eval hi) :
    (lo : ℝ) ≤ β ∧ β ≤ hi := by
  set f : ℝ → ℝ := fun x => (p.map (Int.castRingHom ℝ)).eval x
  have hcast : ∀ q : ℚ, f q = (((p.map (Int.castRingHom ℚ)).eval q : ℚ) : ℝ) := by
    intro q
    simp [f, eval_map, eval₂_eq_sum_range]
  have hf : ContinuousOn f (Set.Icc (lo : ℝ) hi) := (Polynomial.continuous _).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (f lo) (f hi) := by
    rw [hcast, hcast]
    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
  obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ :=
    intermediate_value_Icc (by exact_mod_cast hlh) hf hmem
  have hge : (1 : ℝ) ≤ r := le_trans (by exact_mod_cast h1) hr1
  have := real_root_ge_one_eq hP hr0 hge
  subst this
  exact ⟨hr1, hr2⟩

end PisotSpec
