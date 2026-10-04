import Mathlib

/-!
# A sup-recursion lemma for tile radii

If a function `ν` is bounded on `S` and every `x ∈ S` either satisfies `ν x ≤ ρ` or is bounded by
`c + θ ν y` for some `y ∈ S`, with `c + θ ρ ≤ ρ` and `0 ≤ θ < 1`, then `ν ≤ ρ` on `S`.
-/

namespace Foundations.Substitutions

theorem bounded_rec_le {X : Type*} {S : Set X} (ν : X → ℝ) {c θ ρ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (hcρ : c + θ * ρ ≤ ρ) (hbdd : ∃ M, ∀ x ∈ S, ν x ≤ M)
    (hrec : ∀ x ∈ S, ν x ≤ ρ ∨ ∃ y ∈ S, ν x ≤ c + θ * ν y) : ∀ x ∈ S, ν x ≤ ρ := by
  obtain ⟨M, hM⟩ := hbdd
  by_cases hne : S.Nonempty
  · set s : ℝ := sSup (ν '' S) with hs
    have hbd : BddAbove (ν '' S) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
    have hle : ∀ x ∈ S, ν x ≤ s := fun x hx => le_csSup hbd ⟨x, hx, rfl⟩
    have hs_le : s ≤ max ρ (c + θ * s) := by
      apply csSup_le (hne.image ν)
      rintro _ ⟨x, hx, rfl⟩
      rcases hrec x hx with h | ⟨y, hy, h⟩
      · exact h.trans (le_max_left _ _)
      · refine h.trans ((le_max_right _ _).trans' ?_)
        have := hle y hy
        nlinarith
    have hsρ : s ≤ ρ := by
      by_contra hlt
      push Not at hlt
      have h1 : s ≤ c + θ * s := by
        rcases max_cases ρ (c + θ * s) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hs_le; linarith
        · rw [h] at hs_le; exact hs_le
      nlinarith
    intro x hx
    exact (hle x hx).trans hsρ
  · intro x hx; exact absurd ⟨x, hx⟩ hne

end Foundations.Substitutions
