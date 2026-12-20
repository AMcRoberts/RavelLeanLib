import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandVariation

/-! # The positive lattice bound gives local L¹ convergence of the continuum levels -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}

theorem variation_bound (hs : 0 < slope) (ho : StrictMono o) (h : Resolved g slope m o r H)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    {f : ℝ → ℝ} (nn : ∀ x, 0 ≤ x → 0 ≤ f x) {B : ℝ}
    (bd : ∀ᶠ a in atTop, ∀ᶠ j in atTop, mass g slope t f (m j) (o a) ≤ B)
    {M : ℝ} (mp : 0 < M) {K L : ℕ}
    (high : ∀ x ≥ (K:ℝ), M ≤ f x) (high' : ∀ x ≥ (L:ℝ), M ≤ f x) :
    (∫ x, ‖t x * combine H v K x - t x * combine H v L x‖) ≤ size v * B / M := by
  have base (j : ℕ) : Integrable (fun x => t x * combine H v j x) volume :=
    ((h d v j).2 (probe t)).1
  apply continuous_phase_bound ((base K).sub (base L))
  intro u c hu
  let w := rotate t u c
  have lim (k : ℕ) := ((h d v k).2 w).2
  have eq : (fun x => u x * ((fun x => t x * combine H v K x) -
      (fun x => t x * combine H v L x)) x) =
      (fun x => w x * combine H v K x - w x * combine H v L x) := by
    funext x
    simp only [Pi.sub_apply,mul_sub,← mul_assoc]
    rfl
  rw [eq,integral_sub ((h d v K).2 w).1 ((h d v L).2 w).1]
  apply le_of_tendsto (((lim K).2.sub (lim L).2).norm)
  filter_upwards [bd,box_eventually w ho] with a ha ok
  apply le_of_tendsto (((lim K).1 _ ok).sub ((lim L).1 _ ok)).norm
  filter_upwards [ha] with j hj
  apply (le_div_iff₀' mp).mpr
  exact (rotate_cost g slope v t u c hu nn mp.le high high' _ _).trans
    ((instrument_bound hs v t nn _ _).trans (mul_le_mul_of_nonneg_left hj (size_pos v).le))

theorem level_cauchy (hs : 0 < slope) (ho : StrictMono o) (h : Resolved g slope m o r H)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (good : ¬ Concentration g slope m o t) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ L ≥ K₀,
      (∫ x, ‖t x * combine H v K x - t x * combine H v L x‖) < ε := by
  have n := (not_or.mp good).2
  push Not at n
  obtain ⟨f,nn,far,B,bd⟩ := n
  intro ε ep
  let M := (|size v * B|+1)/ε
  have mp : 0 < M := by unfold M; positivity
  obtain ⟨x,hx⟩ := eventually_atTop.mp (far.eventually_ge_atTop M)
  obtain ⟨k,hk⟩ := exists_nat_gt x
  have high (i : ℕ) (hi : k ≤ i) : ∀ y ≥ (i:ℝ), M ≤ f y :=
    fun y hy => hx y (hk.le.trans ((Nat.cast_le.mpr hi).trans hy))
  refine ⟨k,fun K hK L hL => (variation_bound hs ho h v t nn bd mp
    (high K hK) (high L hL)).trans_lt ?_⟩
  rw [div_lt_iff₀ mp,show ε*M=|size v * B|+1 by unfold M; field_simp]
  linarith [le_abs_self (size v * B)]

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
