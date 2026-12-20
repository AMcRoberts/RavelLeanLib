import Foundations.Substitutions.WilsonTick.RavelCloverNativeProbeLimit
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWord

/-! # Uniform spectral control of Wilson insertions with arbitrary spectators -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {ι : Type} [Fintype ι]
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

theorem uniform_probe (hs : 0 ≤ slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (cut : HasEnergyCutoffs ρ)
    (t v : ι → ℝ) (ht : ∀ i, 0 < t i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in nested, ∀ Y : halfField g slope (m a.2) (o a.1) → ℝ, Continuous Y →
      pairing g slope (m a.2) (o a.1)
        (probe g slope (m a.2) (o a.1) (ticks (m a.2) t) v) Y ^ 2 ≤
        (‖∑ i, (v i : ℂ) • traceState cut (ht i)‖^2 + ε) *
          pairing g slope (m a.2) (o a.1) Y Y := by
  filter_upwards [ticks_fit L ht,(cost_limit L R cut t v ht).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he))] with a fit h Y cy
  have c := sharp_probe (g := g) hs (m a.2) (o a.1) (ticks (m a.2) t) v
    (fun _ => Nat.succ_pos _) fit
  exact (c.1.2 Y cy).trans (mul_le_mul_of_nonneg_right h.le (pairing_nonneg hs _ _ cy))

theorem uniform_words (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (cut : HasEnergyCutoffs ρ)
    (t v : ι → ℝ) (ht : ∀ i, 0 < t i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in nested, ∀ n, ∀ y : Sites g slope (m a.2) (o a.1) n,
      Fits g slope (m a.2) (o a.1) y →
      let D := (moment g slope (m a.2) (o a.1) (join y y)).re
      0 ≤ D ∧ mixed g slope (m a.2) (o a.1) (ticks (m a.2) t) v y ^ 2 ≤
        (‖∑ i, (v i : ℂ) • traceState cut (ht i)‖^2 + ε) * D := by
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  filter_upwards [ticks_fit L ht,uniform_probe hs.le L R cut t v ht he,
    (L.meshMono.tendsto_atTop.comp nested_mesh).eventually env] with a fit bound e n y hy
  have hz : 0 < traceNormalization g slope (m a.2) := e.2.2.1
  dsimp only
  rw [joined_moment hz hy hy,Complex.ofReal_re,
    mixed_eq hz (ticks (m a.2) t) v (fun _ => Nat.succ_pos _) fit hy]
  have cy := word_cont g slope (m a.2) (o a.1) y
  exact ⟨pairing_nonneg hs.le _ _ cy,bound _ cy⟩

theorem bounded_observables (hs : 0 ≤ slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (cut : HasEnergyCutoffs ρ)
    (t v : ι → ℝ) (ht : ∀ i, 0 < t i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in nested, ∀ Y : halfField g slope (m a.2) (o a.1) → ℝ,
      Continuous Y → (∀ U, |Y U| ≤ 1) →
      pairing g slope (m a.2) (o a.1)
        (probe g slope (m a.2) (o a.1) (ticks (m a.2) t) v) Y ^ 2 ≤
        ‖∑ i, (v i : ℂ) • traceState cut (ht i)‖^2 + ε := by
  filter_upwards [uniform_probe hs L R cut t v ht he] with a b Y cy y
  let μ := law g slope (m a.2) (o a.1)
  let W := ravelWilsonFamily g slope
  have prob : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure W.haar := W.probability
    change IsProbabilityMeasure (wilsonLaw g (ravelLattice g slope (m a.2) (o a.1))
      (W.beta (m a.2) (o a.1)) W.haar)
    infer_instance
  have price : pairing g slope (m a.2) (o a.1) Y Y ≤ 1 := by
    refine (integral_mono (reflForm_integrable μ cy cy) (integrable_const (1:ℝ)) ?_).trans_eq ?_
    · intro U
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_one₀ (y _) (abs_nonneg _) (y _))
    · simp
  exact (b _ cy).trans (mul_le_of_le_one_right (by positivity) price)

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.uniform_words
