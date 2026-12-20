import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryTower

/-! # Original Wilson correlations integrated on one limiting space -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}


def readout (ν : Law) (i : ℕ) (x : Cube) := (x i).val / Real.sqrt (slack ν i)

theorem readout_cont (ν : Law) (i : ℕ) : Continuous (readout ν i) :=
  (continuous_subtype_val.comp (continuous_apply i)).div_const _

theorem decode_eq (ν : Law) (i j : ℕ) :
    decode ν i j = ∫ x, readout ν i x * readout ν j x ∂(ν : Measure Cube) := by
  simp only [decode,entry,readout,div_mul_div_comm,integral_div]
  rfl

variable {T : Family g slope}

theorem single_margin (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (v : Ordered (wilson (observe T)) m o row ν) {i : ℕ} (hi : (T i).arity = 1) :
    0 < slack ν i ∧ ∃ s : ℝ, 0 < s ∧ decode ν i i = G (s+s) := by
  obtain ⟨s,sp,h⟩ := singleton_limit hg hs L (T i) hi
  have q : Tendsto (fun a : ℕ × ℕ => kernel (observe T) (m a.2) (o a.1) i i)
      nested (𝓝 (G (s+s))) := h
  have r := fun a : ℕ × ℕ => records_wilson (observe T) (m a.2) (o a.1)
  have top := L.meshMono.tendsto_atTop.comp nested_mesh
  have p := margin_pos r top v.limit (i := i) (B := G (s+s)+1)
    ((q.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le)
  exact ⟨p,s,sp,tendsto_nhds_unique (recover r top v.limit p p) q⟩

theorem diagonal (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (v : Ordered (wilson (observe T)) m o row ν) (i : ℕ) :
    (0 < slack ν i ∧ Tendsto (fun a : ℕ × ℕ => readWord T (m a.2) (o a.1) i i)
      nested (𝓝 (decode ν i i : ℂ))) ∨
    (slack ν i = 0 ∧ Tendsto (fun a : ℕ × ℕ => (readWord T (m a.2) (o a.1) i i).re)
      nested atTop) := by
  rcases diag_alternative (fun a : ℕ × ℕ => records_wilson (observe T) (m a.2) (o a.1))
    (L.meshMono.tendsto_atTop.comp nested_mesh) v.limit i with ⟨h,_⟩|⟨h,a⟩
  · exact .inl ⟨h,word_limit hg hs L v h h⟩
  · refine .inr ⟨h,a.congr' ?_⟩
    filter_upwards [word_entry hg hs L T i i] with j e
    rw [e,Complex.ofReal_re]

theorem finite_correlations (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (v : Ordered (wilson (observe T)) m o row ν) {i j : ℕ}
    (hi : 0 < slack ν i) (hj : 0 < slack ν j) :
    Tendsto (fun a : ℕ × ℕ => readWord T (m a.2) (o a.1) i j)
      nested (𝓝 ((∫ x, readout ν i x * readout ν j x ∂(ν : Measure Cube) : ℝ) : ℂ)) := by
  rw [← decode_eq]
  exact word_limit hg hs L v hi hj

theorem singleton_correlations (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (v : Ordered (wilson (observe T)) m o row ν) {i j : ℕ}
    (hi : (T i).arity = 1) (hj : (T j).arity = 1) :
    Tendsto (fun a : ℕ × ℕ => readWord T (m a.2) (o a.1) i j)
      nested (𝓝 ((∫ x, readout ν i x * readout ν j x ∂(ν : Measure Cube) : ℝ) : ℂ)) :=
  finite_correlations hg hs L v (single_margin hg hs L v hi).1 (single_margin hg hs L v hj).1

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
