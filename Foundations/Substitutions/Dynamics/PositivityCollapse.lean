import Mathlib

/-! # Positivity collapse of twisted fixed-point counts

For a nonnegative fixed-point count `P` on a finite set and a function `χ` with values on the unit circle,
`Re(Σ P − Σ P·χ) = Σ P·(1 − Re χ) ≥ 0`, with every term nonnegative. Hence if the `χ`-twisted count equals the untwisted
count, `P` vanishes wherever `χ ≠ 1`: every fixed configuration lies in the kernel of `χ`. This is the Stepanov
endgame of CLAUDE_FOLLOWUP Update 182, in the positivity form that needs no norm or multiplicity argument. -/

namespace Foundations.Substitutions.Dynamics.PositivityCollapse

open Finset

theorem collapse {G : Type*} [Fintype G] (P : G → ℝ) (hP : ∀ z, 0 ≤ P z) (χ : G → ℂ) (hχ : ∀ z, ‖χ z‖ = 1)
    (heq : ∑ z, (P z : ℂ) * χ z = ∑ z, (P z : ℂ)) : ∀ z, χ z ≠ 1 → P z = 0 := by
  have hre : ∑ z, P z * (1 - (χ z).re) = 0 := by
    have h := congrArg Complex.re heq
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at h
    have e : ∑ z, P z * (1 - (χ z).re) = ∑ z, P z - ∑ z, P z * (χ z).re := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e, h, sub_self]
  have hnn : ∀ z ∈ (univ : Finset G), 0 ≤ P z * (1 - (χ z).re) := by
    intro z _
    refine mul_nonneg (hP z) (sub_nonneg.2 ?_)
    calc (χ z).re ≤ ‖χ z‖ := Complex.re_le_norm _
      _ = 1 := hχ z
  intro z hz
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 hre z (mem_univ z)
  rcases mul_eq_zero.1 h0 with h | h
  · exact h
  · exfalso
    apply hz
    have hre1 : (χ z).re = 1 := by linarith
    have him : (χ z).im = 0 := by
      have hn := hχ z
      have h2 : (χ z).re ^ 2 + (χ z).im ^ 2 = 1 := by
        have := Complex.sq_norm (χ z)
        rw [hn, Complex.normSq_apply] at this
        nlinarith [this]
      rw [hre1] at h2
      nlinarith [sq_nonneg (χ z).im]
    exact Complex.ext (by simp [hre1]) (by simp [him])

end Foundations.Substitutions.Dynamics.PositivityCollapse
