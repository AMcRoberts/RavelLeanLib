import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVEscape

/-! # An intermediate clover peak on the selected physical refinement -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

structure Run (g : GaugeGroup) (slope : ℝ) (N p : ℕ → ℕ) (r : ℕ → ℝ) : Prop where
  fine : Tendsto N atTop atTop
  volume : Tendsto p atTop atTop
  domain : ∀ i, 0 < r i ∧ r i ≤ traceRadius
  small : Tendsto r atTop (𝓝 0)
  wide : Tendsto (fun i => resolution (N i) (r i)) atTop atTop
  peak : Tendsto (fun i => signal g slope (N i) (p i) (r i)) atTop (𝓝 1)

theorem obtain_run (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (inter : Intermediate g slope m o) :
    ∃ u v : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧
      ∃ r, Run g slope (m ∘ u) (o ∘ v) r := by
  let δ := fun i : ℕ => ((i:ℝ)+1)⁻¹
  have dp (i) : 0 < δ i := by unfold δ; positivity
  have down : Tendsto δ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have ex (i : ℕ) : ∃ a : ℕ × ℕ, i ≤ a.1 ∧ i ≤ a.2 ∧
      ∃ t ∈ Ioo (0:ℝ) (δ i), BandAt g slope m o a t ∧
        (i:ℝ) < resolution (m a.2) t ∧ 1-δ i < signal g slope (m a.2) (o a.1) t := by
    obtain ⟨a,h,h₁,h₂⟩ := ((inter _ (dp i) i (1-δ i) (by linarith [dp i])).and
      ((CloverSplit.nested_volume.eventually_ge_atTop i).and
        (nested_mesh.eventually_ge_atTop i))).exists
    exact ⟨a,h₁,h₂,h⟩
  choose a hv hu t mem band ticks high using ex
  have um : Tendsto (fun i => (a i).2) atTop atTop := tendsto_atTop_mono hu tendsto_id
  have vm : Tendsto (fun i => (a i).1) atTop atTop := tendsto_atTop_mono hv tendsto_id
  refine ⟨_,_,um,vm,t,hm.tendsto_atTop.comp um,ho.tendsto_atTop.comp vm,
    fun i => ⟨(mem i).1,(band i).2.1⟩,?_,?_,?_⟩
  · exact squeeze_zero (fun i => (mem i).1.le) (fun i => (mem i).2.le) down
  · exact tendsto_atTop_mono (fun i => (ticks i).le) tendsto_natCast_atTop_atTop
  have low := down.const_sub 1
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    (Eventually.of_forall fun i => (high i).le) ?_
  filter_upwards [(hm.tendsto_atTop.comp um).eventually (scale_exact hg hs)] with i e
  have j : 1 ≤ oddScale (t i) (m (a i).2) := by
    apply Nat.le_floor
    push_cast
    linarith only [(band i).2.2.1]
  exact (e _).1 _ (mem i).1 (band i).2.1 j

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
