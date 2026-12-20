import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandLimit

/-! # Every unbounded amplitude penalty detects a lost contribution -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {N p K : ℕ} {m o : ℕ → ℕ}

def height (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p d) : ℝ :=
  ∑ a : Fin d → Letter, ‖(family g slope).finiteMoment N p (basis ∘ a) x‖

theorem above_cut {x : Sites g slope N p d} (bad : ¬ below g slope N p K x) :
    (K:ℝ) < height g slope N p x := by
  unfold below at bad
  push Not at bad
  obtain ⟨a,h⟩ := bad
  exact h.trans_le (Finset.single_le_sum (f := fun a : Fin d → Letter =>
    ‖(family g slope).finiteMoment N p (basis ∘ a) x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a))

def instrument (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (f : ℝ → ℝ) (N p : ℕ) :=
  ∑ x : Sites g slope N p d, f (height g slope N p x) *
    ‖Recut.testWeights g slope t N p x * (family g slope).finiteMoment N p v x‖

theorem charge (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) {f : ℝ → ℝ} (nn : ∀ x, 0 ≤ x → 0 ≤ f x)
    {B : ℝ} (bp : 0 ≤ B) (high : ∀ x ≥ (K:ℝ), B ≤ f x) (N p : ℕ) :
    B * ‖escaped g slope v t K N p‖ ≤ instrument g slope v t f N p := by
  classical
  unfold escaped instrument
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) bp).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · rw [norm_zero,mul_zero]
    exact mul_nonneg (nn _ (by unfold height; positivity)) (norm_nonneg _)
  · next bad => exact mul_le_mul_of_nonneg_right (high _ (above_cut bad).le) (norm_nonneg _)

def Overload (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :=
  (∃ p, (family g slope).suitable p t ∧ ∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ f x) →
    Tendsto f atTop atTop → ∀ B : ℝ, ∃ᶠ j in atTop, B < instrument g slope v t f (m j) p) ∨
  (∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ f x) → Tendsto f atTop atTop →
    ∀ B : ℝ, ∃ᶠ a in atTop, ∃ᶠ j in atTop, B < instrument g slope v t f (m j) (o a))

theorem escape_overload {v : Fin d → Token} {t : WilsonFamily.SeparatedTest d}
    (h : Escape g slope m o v t) : Overload g slope m o v t := by
  obtain ⟨ε,ep,h⟩ := h
  have event (f : ℝ → ℝ) (nn : ∀ x, 0 ≤ x → 0 ≤ f x) (far : Tendsto f atTop atTop) (B : ℝ) :
      ∀ᶠ K : ℕ in atTop, ∀ N p, ε < ‖escaped g slope v t K N p‖ →
        B < instrument g slope v t f N p := by
    let M := (|B|+1)/ε
    have mp : 0 < M := by unfold M; positivity
    obtain ⟨r,hr⟩ := eventually_atTop.mp (far.eventually_ge_atTop M)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with K large N p bad
    have low : B < M*ε := by
      unfold M
      rw [div_mul_cancel₀ _ ep.ne']
      linarith [le_abs_self B]
    exact ((low.trans (mul_lt_mul_of_pos_left bad mp))).trans_le
      (charge g slope v t nn mp.le (fun x hx => hr x (large.trans hx)) N p)
  rcases h with ⟨p,hp,b⟩|b
  · refine .inl ⟨p,hp,fun f nn far B => ?_⟩
    obtain ⟨K,hK,pay⟩ := (b.and_eventually (event f nn far B)).exists
    exact hK.mono fun j hj => pay _ _ hj
  · refine .inr fun f nn far B => ?_
    obtain ⟨K,hK,pay⟩ := (b.and_eventually (event f nn far B)).exists
    exact hK.mono fun a ha => ha.mono fun j hj => pay _ _ hj

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
