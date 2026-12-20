import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandTail

/-! # Recovering ordered Wilson limits through the amplitude integrals -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}

def Recovered (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (r : Rows) (H : Densities)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :=
  (∀ᶠ a in atTop, (family g slope).suitable (o a) t) ∧
    ∃ row : ℕ → ℂ, ∃ z : ℂ,
      (∀ p, (family g slope).suitable p t →
        Tendsto (fun j => full g slope v t (m j) p) atTop (𝓝 (row p)) ∧
        Tendsto (fun K => combineRow r v K (probe t) p) atTop (𝓝 (row p))) ∧
      Tendsto (fun a => row (o a)) atTop (𝓝 z) ∧
      Tendsto (fun K => ∫ x, t x * combine H v K x) atTop (𝓝 z)

theorem recovery (ho : StrictMono o) (resolved : Resolved g slope m o r H)
    {v : Fin d → Token} {t : WilsonFamily.SeparatedTest d} (small : SmallTail g slope m o v t) :
    Recovered g slope m o r H v t := by
  have fit : ∀ᶠ a in atTop, (family g slope).suitable (o a) t :=
    (box_eventually (probe t) ho).mono fun a h => (box_iff g slope t _).mpr h
  let R := fun K => combineRow r v K (probe t)
  have fixed (p) (hp : (family g slope).suitable p t) (K : ℕ) :
      Tendsto (fun j => cut g slope v t K (m j) p) atTop (𝓝 (R K p)) :=
    ((resolved d v K).2 (probe t)).2.1 p ((box_iff g slope t p).mp hp)
  have outer (K : ℕ) :
      Tendsto (fun a => R K (o a)) atTop (𝓝 (∫ x, t x * combine H v K x)) :=
    ((resolved d v K).2 (probe t)).2.2
  have rows (p : ℕ) : ∃ z, (family g slope).suitable p t →
      Tendsto (fun j => full g slope v t (m j) p) atTop (𝓝 z) := by
    by_cases hp : (family g slope).suitable p t
    · suffices ∃ z, Tendsto (fun j => full g slope v t (m j) p) atTop (𝓝 z) from
        this.imp (fun _ h _ => h)
      apply complex_limit_by_approximation
      intro ε ep
      obtain ⟨K,hK⟩ := (small.1 p hp ε ep).exists
      refine ⟨_,(fixed p hp K).cauchySeq,?_⟩
      simpa only [dist_eq_norm,exact_split] using hK
    · exact ⟨0,fun h => (hp h).elim⟩
  choose row hrow using rows
  have bound (p) (hp : (family g slope).suitable p t) (K : ℕ) {ε : ℝ}
      (a : ∀ᶠ j in atTop, ‖escaped g slope v t K (m j) p‖ ≤ ε) :
      dist (row p) (R K p) ≤ ε := by
    apply le_of_tendsto ((hrow p hp).dist (fixed p hp K))
    simpa only [dist_eq_norm,exact_split] using a
  have close (ε : ℝ) (ep : 0 < ε) : ∀ᶠ K in atTop, ∀ᶠ a in atTop,
      dist (row (o a)) (R K (o a)) ≤ ε := by
    filter_upwards [small.2 ε ep] with K h
    filter_upwards [h,fit] with a b f
    exact bound _ f K b
  obtain ⟨z,hz⟩ := complex_limit_by_approximation (fun a => row (o a)) (by
    intro ε ep
    obtain ⟨K,b⟩ := (close ε ep).exists
    exact ⟨_,(outer K).cauchySeq,b⟩)
  refine ⟨fit,row,z,fun p hp => ⟨hrow p hp,?_⟩,hz,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [small.1 p hp (ε/2) (half_pos ep)] with K h
    rw [dist_comm]
    exact (bound p hp K h).trans_lt (half_lt_self ep)
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [close (ε/2) (half_pos ep)] with K h
    rw [dist_comm]
    exact (le_of_tendsto (hz.dist (outer K)) h).trans_lt (half_lt_self ep)

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
