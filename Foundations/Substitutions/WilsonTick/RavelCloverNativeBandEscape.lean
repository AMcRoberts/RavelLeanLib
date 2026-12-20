import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandGauge

/-! # One positive test of the full tensor for all choices of complex coefficients -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {m o : ℕ → ℕ}

def mass (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest d)
    (f : ℝ → ℝ) (N p : ℕ) :=
  ∑ x : Sites g slope N p d, f (height g slope N p x) *
    (‖Recut.testWeights g slope t N p x‖ * height g slope N p x)

def size (v : Fin d → Token) := 1 + ∑ a : Fin d → Letter, ‖weight v a‖

theorem size_pos (v : Fin d → Token) : 0 < size v := by unfold size; positivity

theorem height_bound (hs : 0 < slope) (v : Fin d → Token)
    (N p : ℕ) (x : Sites g slope N p d) :
    ‖(family g slope).finiteMoment N p v x‖ ≤ size v * height g slope N p x := by
  rw [expand_moment hs]
  unfold height
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold size
  exact (Finset.single_le_sum (f := fun a : Fin d → Letter => ‖weight v a‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)

theorem instrument_bound (hs : 0 < slope) (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    {f : ℝ → ℝ} (nn : ∀ x, 0 ≤ x → 0 ≤ f x) (N p : ℕ) :
    instrument g slope v t f N p ≤ size v * mass g slope t f N p := by
  unfold instrument mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_mul]
  have e := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (height_bound (g := g) hs v N p x)
      (norm_nonneg (Recut.testWeights g slope t N p x)))
    (nn (height g slope N p x) (by unfold height; positivity))
  exact e.trans_eq (by ring)

def Concentration (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (t : WilsonFamily.SeparatedTest d) :=
  (∃ p, (family g slope).suitable p t ∧ ∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ f x) →
    Tendsto f atTop atTop → ∀ B : ℝ, ∃ᶠ j in atTop, B < mass g slope t f (m j) p) ∨
  (∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ f x) → Tendsto f atTop atTop →
    ∀ B : ℝ, ∃ᶠ a in atTop, ∃ᶠ j in atTop, B < mass g slope t f (m j) (o a))

theorem escape_concentration (hs : 0 < slope) {v : Fin d → Token}
    {t : WilsonFamily.SeparatedTest d} (h : Escape g slope m o v t) :
    Concentration g slope m o t := by
  have force (f : ℝ → ℝ) (nn : ∀ x, 0 ≤ x → 0 ≤ f x) (B : ℝ) (N p : ℕ)
      (h : size v * B < instrument g slope v t f N p) : B < mass g slope t f N p :=
    lt_of_mul_lt_mul_left (h.trans_le (instrument_bound hs v t nn N p)) (size_pos v).le
  rcases escape_overload h with ⟨p,hp,b⟩|b
  · exact .inl ⟨p,hp,fun f nn far B =>
      (b f nn far (size v * B)).mono fun _ a => force f nn B _ _ a⟩
  exact .inr fun f nn far B => (b f nn far (size v * B)).mono fun _ a =>
    a.mono fun _ l => force f nn B _ _ l

theorem tensor_alternative (hs : 0 < slope) (ho : StrictMono o) {r : Rows} {H : Densities}
    (h : Resolved g slope m o r H) (t : WilsonFamily.SeparatedTest d) :
    (∀ v : Fin d → Token, Recovered g slope m o r H v t) ∨
      ((∃ v, Escape g slope m o v t) ∧ Concentration g slope m o t) := by
  by_cases lost : ∃ v, Escape g slope m o v t
  · exact .inr ⟨lost,escape_concentration hs (Classical.choose_spec lost)⟩
  exact .inl fun v => recovery ho h ((tail_cases g slope m o v t).resolve_left
    (fun e => lost ⟨v,e⟩))

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.tensor_alternative
