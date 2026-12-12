import PublicWilson

/-! Transfer of explicit finite-lattice estimates to the limit in `WilsonFamily.Converges`.

The limits are taken in the order fixed by `Converges`: first the mesh limit `N → ∞` at each fixed
suitable physical volume `p = volumeOrder k`, then `k → ∞`. A bound passes to the limit only if it
is assumed, eventually in `N` at each such volume, with a bound `B k` that does not depend on `N`,
and `B k` converges. Nothing here interchanges the two limits. -/

namespace Foundations.Substitutions.WilsonTick

open Filter Topology _root_.YangMills

/-- A bound passes through an iterated limit, inner limit first. -/
theorem iterated_bound {x : ℕ → ℕ → ℂ} {r : ℕ → ℂ} {s : ℂ} {B : ℕ → ℝ} {Binf : ℝ}
    (hin : ∀ᶠ k in atTop, Tendsto (fun N => x k N) atTop (𝓝 (r k)))
    (hout : Tendsto r atTop (𝓝 s)) (hB : Tendsto B atTop (𝓝 Binf))
    (hest : ∀ᶠ k in atTop, ∀ᶠ N in atTop, ‖x k N‖ ≤ B k) : ‖s‖ ≤ Binf := by
  have hr : ∀ᶠ k in atTop, ‖r k‖ ≤ B k := by
    filter_upwards [hin, hest] with k h1 h2
    exact le_of_tendsto h1.norm h2
  exact le_of_tendsto_of_tendsto hout.norm hB hr

variable {g : GaugeGroup} (C : WilsonFamily g) {vo : ℕ → ℕ}
  {u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}

/-- An explicit bound on the smeared correlations, uniform in the mesh at each volume of the
sequence, passes to the limit of `Converges`. -/
theorem converges_bound (hc : C.Converges vo u) {n : ℕ} (v : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest n) {B : ℕ → ℝ} {Binf : ℝ} (hB : Tendsto B atTop (𝓝 Binf))
    (hest : ∀ᶠ k in atTop, ∀ᶠ N in atTop, ‖C.smear N (vo k) v t‖ ≤ B k) :
    ‖∫ x, t x * u v x‖ ≤ Binf := by
  obtain ⟨hsuit, row, hrow, hlim⟩ := hc n v t
  exact iterated_bound (x := fun k N => C.smear N (vo k) v t) (r := fun k => row (vo k))
    (hsuit.mono fun k hk => hrow _ hk) hlim hB hest

/-- Connected (centered) version: an explicit bound on
`S₂ - S₁ S₁'` for the actual smeared correlations passes to the same combination of limits. -/
theorem connected_bound (hc : C.Converges vo u) {n₂ n₁ n₁' : ℕ} (v₂ : Fin n₂ → C.Token)
    (t₂ : WilsonFamily.SeparatedTest n₂) (v₁ : Fin n₁ → C.Token) (t₁ : WilsonFamily.SeparatedTest n₁)
    (v₁' : Fin n₁' → C.Token) (t₁' : WilsonFamily.SeparatedTest n₁') {B : ℕ → ℝ} {Binf : ℝ}
    (hB : Tendsto B atTop (𝓝 Binf))
    (hest : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖C.smear N (vo k) v₂ t₂ - C.smear N (vo k) v₁ t₁ * C.smear N (vo k) v₁' t₁'‖ ≤ B k) :
    ‖(∫ x, t₂ x * u v₂ x) - (∫ x, t₁ x * u v₁ x) * ∫ x, t₁' x * u v₁' x‖ ≤ Binf := by
  obtain ⟨s2, row2, hrow2, hlim2⟩ := hc n₂ v₂ t₂
  obtain ⟨s1, row1, hrow1, hlim1⟩ := hc n₁ v₁ t₁
  obtain ⟨s1', row1', hrow1', hlim1'⟩ := hc n₁' v₁' t₁'
  refine iterated_bound (x := fun k N => C.smear N (vo k) v₂ t₂ -
      C.smear N (vo k) v₁ t₁ * C.smear N (vo k) v₁' t₁')
    (r := fun k => row2 (vo k) - row1 (vo k) * row1' (vo k)) ?_
    (hlim2.sub (hlim1.mul hlim1')) hB hest
  filter_upwards [s2, s1, s1'] with k a b c
  exact (hrow2 _ a).sub ((hrow1 _ b).mul (hrow1' _ c))

end Foundations.Substitutions.WilsonTick
