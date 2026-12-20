import Foundations.Substitutions.WilsonTick.RavelCloverNativeLCP

/-! # From a persistent difference of Wilson reads to its observable carrier -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


open scoped InnerProductSpace
open CloverSplit (nested)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}
  {s t δ : ℝ}

/-- Every persistent spatial difference has a witness whose norm decreases
strictly, but which remains distinguishable by a time-difference probe
after any finite delay, even if the sampling grid starts arbitrarily late. -/
theorem survival (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (sp : 0 < s) (st : s < t) (hp : 0 < δ)
    (h : Distinction g slope m o s t δ) :
    ∃ cut : HasEnergyCutoffs ρ, ∃ hn : ρ (Iio 0) = 0, ∃ d : TraceSpace ρ,
      d ∈ mobile hn ∧ δ^2 ≤ 32*G s*(inner ℂ (traceState cut (half_pos sp)) d).re ∧
      ∀ u : ℝ, ∀ hu : 0 < u,
        (0 < ‖evolve hn hu.le d‖ ∧ ‖evolve hn hu.le d‖ < ‖d‖) ∧
        ∀ a : ℝ, ∀ ha : 0 < a, ∀ v : ℝ, ∀ hv : 0 < v,
          ∃ n : ℕ, inner ℂ (increment hn cut ha hv n) (evolve hn hu.le d) ≠ 0 := by
  obtain ⟨cut,hn,d,nz,mem,b,all⟩ := wilson_carrier hs L R sp st hp h
  refine ⟨cut,hn,d,mem,b,fun u hu => ⟨strict_mobile hn hu mem nz,fun a ha v hv => ?_⟩⟩
  obtain ⟨nonzero,mob,_⟩ := all u hu.le
  by_contra! none
  apply nonzero
  apply mobile_probes hn cut ha hv mob (mobile hn).zero_mem
  intro n
  rw [inner_zero_right,none n]

/-- In the absence of positive energy the conclusion is uniform in the
placements, even if the locations change at every mesh and volume. -/
theorem static_uniform (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (static : ρ (Ioi 0) = 0)
    (sp : 0 < s) (st : s < t) (hp : 0 < δ) :
    ∀ᶠ a in nested, ∀ x y : Site (ravelLattice g slope (m a.2) (o a.1)),
      interior (g := g) (slope := slope) (N := m a.2) (p := o a.1) s t x →
      interior (g := g) (slope := slope) (N := m a.2) (p := o a.1) s t y →
      |pair g slope (m a.2) (o a.1) x 0 - pair g slope (m a.2) (o a.1) y 0| < δ := by
  have no : ¬ Distinction g slope m o s t δ := by
    intro h
    have b := strict_drop hs L sp st hp h
    obtain ⟨cut,hn,_,_,read,_⟩ := R
    rw [read t (sp.trans st),read s sp] at b
    exact ((strict_energy hn cut sp st).mp b).ne' static
  filter_upwards [not_frequently.mp no] with a e x y hx hy
  exact lt_of_not_ge fun ge => e ⟨x,y,hx,hy,ge⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.survival
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.static_uniform
