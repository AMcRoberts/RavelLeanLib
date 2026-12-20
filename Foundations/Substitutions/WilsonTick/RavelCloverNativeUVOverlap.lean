import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVIdentification

/-! # Sampling the physical limit at the very same radii on finer Wilson lattices -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


variable {N p : ℕ → ℕ} {r : ℕ → ℝ}

def Finer (g : GaugeGroup) (slope : ℝ) (G : ℝ → ℝ) (r : ℕ → ℝ) (A B : ℕ → ℕ) :=
  ∀ i, ∀ t ∈ Icc (r i) traceRadius, |atTime g slope (A i) (B i) t - G t| < r i

theorem finer (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (run : Run g slope N p r) :
    ∃ u v : ℕ → ℕ, (∀ i, N i < m (u i) ∧ p i < o (v i)) ∧
      Finer g slope G r (m ∘ u) (o ∘ v) := by
  have e (i) : ∃ a : ℕ × ℕ, (N i < m a.2 ∧ p i < o a.1) ∧
      ∀ t ∈ Icc (r i) traceRadius, |sample g slope m o a t - G t| < r i := by
    exact ((((L.meshMono.tendsto_atTop.comp nested_mesh).eventually_gt_atTop (N i)).and
      ((L.volumeMono.tendsto_atTop.comp CloverSplit.nested_volume).eventually_gt_atTop (p i))).and
        (physical_uniform hg hs L R (run.domain i).1)).exists
  choose a bigger fit using e
  exact ⟨fun i => (a i).2,fun i => (a i).1,bigger,fit⟩

theorem fine_error (run : Run g slope N p r) {A B : ℕ → ℕ}
    (fine : Finer g slope G r A B) {t : ℝ} (tp : 1 ≤ t) :
    Tendsto (fun i => profile g slope A B r i t - blowup G t (r i)) atTop (𝓝 0) := by
  have w := weight_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨run.small,Eventually.of_forall fun i => (run.domain i).1⟩ : Tendsto r atTop (𝓝[>] 0))
  have z := w.mul run.small
  rw [zero_mul] at z
  have s := run.small.mul_const t
  rw [zero_mul] at s
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ z
  filter_upwards [s.eventually (gt_mem_nhds radius_pos)] with i hi
  have low := le_mul_of_one_le_right (run.domain i).1.le tp
  have wt := zoomWeight_pos (run.domain i).1 ((run.domain i).2.trans_lt radius_lt)
  rw [Real.norm_eq_abs,profile,blowup,mul_comm t,← mul_sub,abs_mul,abs_of_pos wt]
  exact mul_le_mul_of_nonneg_left (fine i _ ⟨low,hi.le⟩).le wt.le

theorem physical_seq (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (run : Run g slope N p r) :
    ∃ μ, LimitMeasure G μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n : ℕ, Tendsto (fun i => blowup G ((n:ℝ)+1) (r (φ i))) atTop
        (𝓝 (energyRead μ ((n:ℝ)+1))) := by
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have top : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let W := V.map r
  have fine : (W : Filter ℝ) ≤ 𝓝[>] 0 := by
    have z : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨run.small,Eventually.of_forall fun i => (run.domain i).1⟩
    exact z.mono_left top
  obtain ⟨μ,law⟩ := physical_measure hg hs L R fine
  let seq (i n : ℕ) := blowup G ((n:ℝ)+1) (r i)
  let point (n : ℕ) := energyRead μ ((n:ℝ)+1)
  have lim : Tendsto seq (V : Filter ℕ) (𝓝 point) := by
    apply tendsto_pi_nhds.mpr
    intro n
    exact (law.2.2.2.2 _ (by positivity : 0 < (n:ℝ)+1)).comp
      (show Tendsto r (V : Filter ℕ) (W : Filter ℝ) from le_rfl)
  have ne : NeBot (𝓝 point ⊓ Filter.map seq atTop) :=
    Filter.neBot_of_le (le_inf lim (Filter.map_mono top))
  obtain ⟨φ,hφ,conv⟩ := Filter.subseq_tendsto_of_neBot ne
  exact ⟨μ,⟨W,fine,law⟩,φ,hφ,tendsto_pi_nhds.mp conv⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
