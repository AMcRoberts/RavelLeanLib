import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryConstruction

/-! # The original iterated limits on the regular coordinates -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}


def Iterated (m o : ℕ → ℕ) (B : ℕ → ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ a : ℕ → ℂ, (∀ᶠ i in atTop, Tendsto (fun k => B (m k) (o i)) atTop (𝓝 (a (o i)))) ∧
    Tendsto (fun i => a (o i)) atTop (𝓝 z)

variable {T : Family g slope}

theorem Built.iterated {base : ℕ → Law} {P : Law}
    (h : Built T m o row base ν P) (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {i j : ℕ}
    (hi : 0 < slack ν (i+1)) (hj : 0 < slack ν (j+1)) :
    Iterated m o (fun N p => readWord T N p i j)
      ((∫ x, readout ν (i+1) x * readout ν (j+1) x ∂(ν : Measure Cube) : ℝ) : ℂ) := by
  rw [← decode_eq]
  refine ⟨fun p => (decode (row p) (i+1) (j+1) : ℂ),?_,
    Complex.continuous_ofReal.continuousAt.tendsto.comp (decode_limit h.recorded.vol hi hj)⟩
  have e := word_entry hg hs L (withVacuum T) (i+1) (j+1)
  rw [eventually_curry_iff] at e
  filter_upwards [e,(slack_limit h.recorded.vol (i+1)).eventually (lt_mem_nhds hi),
    (slack_limit h.recorded.vol (j+1)).eventually (lt_mem_nhds hj)] with a eq u v
  have q := recover (fun k => records_wilson (source T) (m k) (o a))
    L.meshMono.tendsto_atTop (h.recorded.mesh (o a)) u v
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp q).congr' ?_
  exact eq.mono fun k z => z.symm

theorem Built.pairs {base : ℕ → Law} {P : Law}
    (h : Built T m o row base ν P) (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {i j : ℕ}
    (hi : (T i).arity = 1) (hj : (T j).arity = 1) :
    Iterated m o (fun N p => readWord T N p i j)
      ((∫ x, readout ν (i+1) x * readout ν (j+1) x ∂(ν : Measure Cube) : ℝ) : ℂ) :=
  h.iterated hg hs L (h.singles i hi) (h.singles j hj)

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.History.Built.pairs
