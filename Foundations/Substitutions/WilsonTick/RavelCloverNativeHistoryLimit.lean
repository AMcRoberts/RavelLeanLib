import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryMeasure

/-! # Ordinary mesh and volume limits of the common observation law -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace History
open CloverSplit (nested nested_limit nested_mesh nested_volume)
abbrev Law := ProbabilityMeasure Cube

theorem entry_limit {ι : Type*} {l : Filter ι} {A : ι → Law} {ν : Law}
    (h : Tendsto A l (𝓝 ν)) (i j : ℕ) :
    Tendsto (fun k => entry (A k) i j) l (𝓝 (entry ν i j)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (product i j)

theorem slack_limit {ι : Type*} {l : Filter ι} {A : ι → Law} {ν : Law}
    (h : Tendsto A l (𝓝 ν)) (i : ℕ) :
    Tendsto (fun k => slack (A k) i) l (𝓝 (slack ν i)) :=
  tendsto_const_nhds.sub (entry_limit h i i)

theorem decode_limit {ι : Type*} {l : Filter ι} {A : ι → Law} {ν : Law}
    (h : Tendsto A l (𝓝 ν)) {i j : ℕ} (hi : 0 < slack ν i) (hj : 0 < slack ν j) :
    Tendsto (fun k => decode (A k) i j) l (𝓝 (decode ν i j)) :=
  (entry_limit h i j).div (((slack_limit h i).sqrt).mul (slack_limit h j).sqrt)
    (mul_pos (Real.sqrt_pos.mpr hi) (Real.sqrt_pos.mpr hj)).ne'

theorem mesh_laws (A : ℕ → ℕ → Law) (m : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ row : ℕ → Law,
      ∀ p, Tendsto (fun k => A (m (r k)) p) atTop (𝓝 (row p)) := by
  obtain ⟨row,r,hr,lim⟩ := CompactSpace.tendsto_subseq (fun k => A (m k))
  exact ⟨r,hr,row,fun p => (continuous_apply p).continuousAt.tendsto.comp lim⟩

structure Ordered (A : ℕ → ℕ → Law) (m o : ℕ → ℕ) (row : ℕ → Law) (ν : Law) : Prop where
  mesh : ∀ p, Tendsto (fun k => A (m k) p) atTop (𝓝 (row p))
  vol : Tendsto (fun j => row (o j)) atTop (𝓝 ν)

theorem volume_law {A : ℕ → ℕ → Law} {m : ℕ → ℕ} {row : ℕ → Law}
    (h : ∀ p, Tendsto (fun k => A (m k) p) atTop (𝓝 (row p))) (o : ℕ → ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ ν : Law, Ordered A m (o ∘ q) row ν := by
  obtain ⟨ν,q,hq,lim⟩ := CompactSpace.tendsto_subseq (fun j => row (o j))
  exact ⟨q,hq,ν,h,lim⟩

variable {A : ℕ → ℕ → Law} {m o : ℕ → ℕ} {row : ℕ → Law} {ν : Law}

theorem Ordered.limit (h : Ordered A m o row ν) :
    Tendsto (fun a : ℕ × ℕ => A (m a.2) (o a.1)) nested (𝓝 ν) := by
  rw [tendsto_def]
  intro S hs
  obtain ⟨U,us,op,mem⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ a in nested, A (m a.2) (o a.1) ∈ S
  rw [eventually_curry_iff]
  filter_upwards [h.vol.eventually (op.mem_nhds mem)] with i hi
  exact (h.mesh (o i)).eventually (mem_of_superset (op.mem_nhds hi) us)

def projectFirst (k : ℕ) (x : Cube) : Fin k → Set.Icc (-1:ℝ) 1 := fun i => x i.val

theorem projectFirst_cont (k : ℕ) : Continuous (projectFirst k) := continuous_pi fun i => continuous_apply i.val

def marginal (ν : Law) (k : ℕ) :=
  ν.map (projectFirst_cont k).measurable.aemeasurable

def forget {k l : ℕ} (h : k ≤ l) (x : Fin l → Set.Icc (-1:ℝ) 1) :
    Fin k → Set.Icc (-1:ℝ) 1 := fun i => x (Fin.castLE h i)

theorem forget_cont {k l : ℕ} (h : k ≤ l) : Continuous (forget h) :=
  continuous_pi fun i => continuous_apply (Fin.castLE h i)

theorem consistency (ν : Law) {k l : ℕ} (h : k ≤ l) :
    (marginal ν l).map (forget_cont h).measurable.aemeasurable = marginal ν k := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold marginal
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (forget_cont h).measurable (projectFirst_cont _).measurable]
  rfl

theorem Ordered.marginals (h : Ordered A m o row ν) (k : ℕ) :
    Tendsto (fun a : ℕ × ℕ => marginal (A (m a.2) (o a.1)) k) nested (𝓝 (marginal ν k)) :=
  (ProbabilityMeasure.continuous_map (projectFirst_cont k)).continuousAt.tendsto.comp h.limit

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
