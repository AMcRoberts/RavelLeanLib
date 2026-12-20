import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutIntegral

/-! # A necessary Wilson integral test for escape in the limiting history -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def Doublet (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ R : ℕ, ∃ A : ℝ, 1 ≤ A ∧
    ∀ k : ℕ, ∀ γ : ℝ, 0 < γ → ∃ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      let H := R*(N+2)
      let d := oddScale s N
      2^(k+1)*H ≤ half N p ∧
      ∃ c ≤ H, ∃ u : Sites g slope N p 1, ∃ v : Sites g slope N p r,
        Strip d c u ∧ Strip d (H-c) v ∧ Apart (2*d+1) v ∧
        c = siteTime (u 0) + d + 1 ∧ diag g slope N p v ≤ A ∧
        ‖moment g slope N p (attach c u v)‖ ≤ A ∧
        γ < pairing g slope N p (centeredHalf g slope N p (attach c u v))
          (centeredHalf g slope N p (attach c u v)) ∧
        ∀ j ≤ k, A * γ^(2^(j+1)) < periodic g slope N p c j (u 0) v

theorem to_integrals (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (h : ColumnGrowth g slope m o n) : Doublet g slope m o n := by
  obtain ⟨s,sp,sm,R,A,ha,grow⟩ := h
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨s,sp,sm,R,A,ha,fun k γ gp => ?_⟩
  apply (grow (k+1) γ gp).mp
  filter_upwards [(L.meshMono.tendsto_atTop.comp nested_mesh).eventually env] with a e h
  exact ⟨h.1,signal e.2.2.1 h.2⟩

theorem escape_test (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) (sep : Function.Injective (T i).time)
    (lost : slack ν (i+1) = 0) :
    ∃ r, 1 ≤ r ∧ 1+r ≤ (T i).arity ∧
      (∀ j ≤ r, ControlledArity g slope m o j) ∧ Doublet g slope m o r := by
  obtain ⟨r,hr,le,lower,h⟩ := history_column hg hs L v sep lost
  exact ⟨r,hr,le,lower,to_integrals hg hs L h⟩

theorem history_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) {row base : ℕ → Law} {ν P : Law}
    (v : Built T m o row base ν P) {j : ℕ}
    (si : Function.Injective (T i).time) (sj : Function.Injective (T j).time) :
    Iterated m o (fun N p => readWord T N p i j)
      ((∫ x, readout ν (i+1) x * readout ν (j+1) x ∂(ν : Measure Cube) : ℝ) : ℂ) ∨
    ∃ r, 1 ≤ r ∧ 1+r ≤ max (T i).arity (T j).arity ∧
      (∀ b ≤ r, ControlledArity g slope m o b) ∧ Doublet g slope m o r := by
  rcases v.alternative i with hi|⟨hi,_⟩
  · rcases v.alternative j with hj|⟨hj,_⟩
    · exact .inl (v.iterated hg hs L hi hj)
    obtain ⟨r,pos,sz,bd,h⟩ := escape_test hg hs L v sj hj
    exact .inr ⟨r,pos,sz.trans (le_max_right _ _),bd,h⟩
  obtain ⟨r,pos,sz,bd,h⟩ := escape_test hg hs L v si hi
  exact .inr ⟨r,pos,sz.trans (le_max_left _ _),bd,h⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.history_alternative
