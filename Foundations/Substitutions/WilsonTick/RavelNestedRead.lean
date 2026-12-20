import Foundations.Substitutions.WilsonTick.RavelNestedOrder
import Foundations.Substitutions.WilsonTick.RavelWilsonCutLaw

/-! # Convergence along the ordered Wilson limits, without another diagonal -/
namespace Foundations.Substitutions.WilsonTick.CloverSplit
open MeasureTheory Filter Set Topology YangMills CompactlySupported
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : Bool → ℕ → ℝ → ℝ} {G : Bool → ℝ → ℝ} {ρ τ : Measure ℝ}
  (hg : g.IsSimple) (hs : 0 < slope)
  (L : Joint g slope m o F G) (hr : Represents (G true) ρ) (ht : Represents (G false) τ)

include hg hs L hr ht in
theorem transfer {X : ℕ → ℕ → ℝ} {z : ℝ}
    (h : ∀ (N p : ℕ → ℕ), Tendsto N atTop atTop → Tendsto p atTop atTop →
      NativeLimit g hs N p (ρ+τ) → Tendsto (fun i => X (N i) (p i)) atTop (𝓝 z)) :
    Tendsto (fun a : ℕ × ℕ => X (m a.2) (o a.1)) nested (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra bad
  have f : ∃ᶠ a in nested, ¬ dist (X (m a.2) (o a.1)) z < ε := by
    intro he
    exact bad (he.mono fun _ h => not_not.mp h)
  obtain ⟨u,hb,hm,ho,law⟩ := persistent_law hg hs L hr ht f
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (h _ _ hm ho law) ε he).exists
  exact hb i hi

include hg hs L hr ht in
theorem nested_vague (f : C_c(ℝ,ℝ)) :
    Tendsto (fun a : ℕ × ℕ => ∫ E, f E ∂nativeEnergy g hs (m a.2) (o a.1))
      nested (𝓝 (∫ E, f E ∂(ρ+τ))) :=
  transfer hg hs L hr ht (X := fun N p => ∫ E, f E ∂nativeEnergy g hs N p)
    (fun _ _ _ _ law => law.vague f)

variable {N p : ℕ → ℕ}

theorem original_read (hN : Tendsto N atTop atTop) (hp : Tendsto p atTop atTop)
    (law : NativeLimit g hs N p ρ) (t : ℝ) (pos : 0 < t) (n : ℕ → ℕ)
    (time : Tendsto (fun i => wilsonTime (N i) (n i)) atTop (𝓝 t)) :
    Tendsto (fun i => stripTrace g slope (N i) (p i) (n i)) atTop (𝓝 (energyRead ρ t)) := by
  have low := law.moving _ pos _ time
  have den : Tendsto (fun i => (p i:ℝ)+1) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hp
  have up := ((time.div_atTop den).const_add 1).mul low
  rw [add_zero,one_mul] at up
  have fit := (ordered_address (g := g) (slope := slope) hN hp pos time).and
    (hN.eventually_ge_atTop 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low up
    (fit.mono fun i hi => (spectralLaw_bounds hs.le _ hi.2 hi.1.1 hi.1.2).1)
    (fit.mono fun i hi => (spectralLaw_bounds hs.le _ hi.2 hi.1.1 hi.1.2).2)

include hg hs L hr ht in
theorem nested_square {r : ℝ} (h : 0 < r) :
    Tendsto (fun a : ℕ × ℕ => meshSquare g slope (m a.2) (o a.1) r)
      nested (𝓝 (spectralSquare (ρ+τ) r)) :=
  transfer hg hs L hr ht (X := fun N p => meshSquare g slope N p r)
    (fun _ _ hm ho law => meshSquare_limit hm law.cut (original_read hs hm ho law) h)

end
end Foundations.Substitutions.WilsonTick.CloverSplit

#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.nested_vague
#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.nested_square
