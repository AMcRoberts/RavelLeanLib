import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSource

/-! # The two scales of one Wilson sequence and their exact limiting discrepancy -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

theorem Run.refine {N p : ℕ → ℕ} {r : ℕ → ℝ} (h : Run g slope N p r)
    {φ : ℕ → ℕ} (mono : StrictMono φ) : Run g slope (N ∘ φ) (p ∘ φ) (r ∘ φ) :=
  ⟨h.fine.comp mono.tendsto_atTop,h.volume.comp mono.tendsto_atTop,fun i => h.domain (φ i),
    h.small.comp mono.tendsto_atTop,h.wide.comp mono.tendsto_atTop,h.peak.comp mono.tendsto_atTop⟩

theorem discrepancy {N p : ℕ → ℕ} {r : ℕ → ℝ} {ν : Measure ℝ} {A t : ℝ}
    (run : Run g slope N p r) (tan : Tangent g slope N p r ν)
    (law : UVRead G A) (tp : 0 < t) :
    Tendsto (fun i => signal g slope (N i) (p i) (r i*t) - zoomWeight (r i*t)*G (r i*t))
      atTop (𝓝 (t^8 * energyRead ν t - A)) := by
  have ratio := zoom_scale_ratio (Eventually.of_forall run.domain) run.small tp
  have c := tan.moving t tp (fun _ => t) tendsto_const_nhds
  have z : Tendsto (fun i => r i*t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => mul_pos (run.domain i).1 tp⟩
    simpa using run.small.mul_const t
  unfold UVRead at law
  refine ((ratio.mul c).sub (law.comp z)).congr fun i => ?_
  have w := zoomWeight_pos (run.domain i).1 ((run.domain i).2.trans_lt radius_lt)
  simp only [profile,← mul_assoc,div_mul_cancel₀ _ w.ne',Function.comp_apply,signal,atTime]

def TwoScales (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (G : ℝ → ℝ) :=
  ∃ u v φ : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧ StrictMono φ ∧
    ∃ r : ℕ → ℝ, ∃ ν : Measure ℝ,
      Run g slope (m ∘ u) (o ∘ v) r ∧
      Tangent g slope (m ∘ u) (o ∘ v) r ν ∧
      (∀ i, r i < guardRadius (φ i)^2 ∧
        ∀ t ∈ Icc (guardRadius (φ i)) traceRadius,
          |atTime g slope (m (u i)) (o (v i)) t - G t| < guardRadius (φ i)) ∧
      (∀ A, UVRead G A → ∀ t, 0 < t →
        Tendsto (fun i => signal g slope (m (u i)) (o (v i)) (r i*t) -
          zoomWeight (r i*t)*G (r i*t)) atTop (𝓝 (t^8*energyRead ν t - A)))

theorem simultaneous (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (inter : Intermediate g slope m o) :
    TwoScales g slope m o G := by
  obtain ⟨u,v,hu,hv,r,run,fit⟩ := aligned_run hg hs L R inter
  obtain ⟨φ,hφ,ν,tan⟩ := tangent hg hs run
  exact ⟨u ∘ φ,v ∘ φ,φ,hu.comp hφ.tendsto_atTop,hv.comp hφ.tendsto_atTop,hφ,
    r ∘ φ,ν,run.refine hφ,tan,fun i => fit (φ i),fun _ law _ tp =>
      discrepancy (run.refine hφ) tan law tp⟩

theorem spectral_sources (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    (∃ s ∈ Ioc (0:ℝ) traceRadius, zoomWeight s * energyRead ρ s = 1) ∨
    (∃ b > (0:ℝ), ∀ J : ℕ, 0 < J → ∃ c > (0:ℝ), ∃ᶠ a in nested,
      b ≤ relative g slope (m a.2) (o a.1) ∧
      ∀ r : ℝ, 2 ≤ r*((m a.2:ℝ)+2) → r*((m a.2:ℝ)+2) ≤ J →
        c ≤ signal g slope (m a.2) (o a.1) r) ∨
    (Vanishes g slope m o ∧ TwoScales g slope m o G) := by
  exact (sources hg hs L R).imp_right fun h => h.imp_right fun v =>
    ⟨v.1,simultaneous hg hs L R v.2⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.spectral_sources
