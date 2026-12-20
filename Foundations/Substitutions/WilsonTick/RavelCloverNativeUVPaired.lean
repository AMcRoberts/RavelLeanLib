import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVClosure

/-! # Closed probes and norm conservation for the two actual Wilson refinements -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


open scoped InnerProductSpace ENNReal
variable {μ : Measure ℝ}


variable {N p : ℕ → ℕ} {r : ℕ → ℝ}

theorem refinement_carrier (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (run : Run g slope N p r)
    (tan : Tangent g slope N p r ν) :
    ∃ u v : ℕ → ℕ, (∀ i, N i < m (u i) ∧ p i < o (v i)) ∧
      Finer g slope G r (m ∘ u) (o ∘ v) ∧
      ∃ μ, LimitMeasure G μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ cut : HasEnergyCutoffs (ν+μ), ∃ hn : (ν+μ) (Iio 0) = 0,
      ∃ x : TraceSpace (ν+μ),
        let f := fun n => residual g slope N p (m ∘ u) (o ∘ v) r n ∘ φ
        (∀ n : ℕ, Tendsto (f n) atTop
          (𝓝 (⟪traceState cut (show 0 < (n:ℝ)+1/2 by positivity),x⟫_ℂ).re)) ∧
        (x = 0 ↔ ν = μ) ∧
        (∀ t : ℝ, ∀ tp : 0 < t, ‖evolve hn tp.le x‖ = ‖x‖ ↔ x = 0) ∧
        (∀ q k : ℕ, 0 < k → (Closed f q k ↔ x = 0)) ∧
        (UVRead G 0 → (⟪traceState cut (by norm_num : (0:ℝ) < 1/2),x⟫_ℂ).re = 1 ∧
          ∀ t : ℝ, ∀ tp : 0 < t, 0 < ‖evolve hn tp.le x‖ ∧ ‖evolve hn tp.le x‖ < ‖x‖) := by
  obtain ⟨u,v,bigger,fine,μ,physical,φ,mono,lim,_⟩ := compare hg hs L R run tan
  have := tan.finite
  obtain ⟨V,below,w⟩ := physical
  have := w.1
  let f := fun n => residual g slope N p (m ∘ u) (o ∘ v) r n ∘ φ
  obtain ⟨cut,hn,x,read,eq,fixed,detect⟩ := paired_detection tan.touch w f lim
  refine ⟨u,v,bigger,fine,μ,⟨V,below,w⟩,φ,mono,cut,hn,x,read,eq,
    fun t tp => (fixed t tp).trans eq.symm,fun q k kp => (detect q k kp).trans eq.symm,?_⟩
  intro zero
  have e := read 0
  simp only [Nat.cast_zero,zero_add] at e
  have val := tendsto_nhds_unique e ((zero_defect run fine zero).comp mono.tendsto_atTop)
  refine ⟨val,?_⟩
  have nz : x ≠ 0 := by
    intro z
    rw [z,inner_zero_right,Complex.zero_re] at val
    exact zero_ne_one val
  intro t tp
  have mobileX : x ∈ mobile hn := by
    intro y hy
    rw [fixed_free hn cut (paired_ceiling tan.touch w) hy,inner_zero_left]
  exact strict_mobile hn tp mobileX nz

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.refinement_carrier
