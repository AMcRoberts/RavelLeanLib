import Foundations.Substitutions.WilsonTick.RavelTraceBoundaryTime

/-! # Wilson reconstruction on the two-point time axis

One mesh refinement supplies all volume orders. The spectral integral
defines the continuation on the ordered two-time tube at coincident
spatial arguments. Its boundary is a continuous linear functional on
Schwartz tests of the time difference (in Fourier cycles).
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace FourierTransform
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {ρ : Measure ℝ}

def timeTube (ρ : Measure ℝ) (z : Hierarchy.OPEComplexTimes 2) :=
  timeLaplace ρ (-Complex.I * (z 1 - z 0))

theorem timeTube_analytic (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ) :
    DifferentiableOn ℂ (timeTube ρ) (Hierarchy.orderedTube 2) := by
  let d := fun z : Fin 2 → ℂ => -Complex.I * (z 1 - z 0)
  have hd : Differentiable ℂ d := by unfold d; fun_prop
  apply (trace_laplace_holomorphic ρ hn cut).comp hd.differentiableOn
  intro z hz
  have u : (z 0).im < (z 1).im := hz (show (0:Fin 2) < 1 by decide)
  change 0 < (d z).re
  simp [d,sub_pos.mpr u]

theorem timeTube_root (ρ : Measure ℝ) (x y : ℝ) :
    timeTube ρ ![(x:ℂ)*Complex.I,(y:ℂ)*Complex.I] = (energyRead ρ (y-x) : ℂ) := by
  unfold timeTube
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [show -Complex.I * ((y:ℂ)*Complex.I-(x:ℂ)*Complex.I) = ((y-x:ℝ):ℂ) by
    rw [← sub_mul,Complex.ofReal_sub]
    linear_combination -(y-x)*Complex.I_sq, timeLaplace_axis]

def timeTestPair (h x : ℝ) : Hierarchy.OPEComplexTimes 2 :=
  ![0,↑(-2*Real.pi*x) + (h:ℂ) * Complex.I]

theorem timeTestPair_eq (ρ : Measure ℝ) (h x : ℝ) :
    timeTube ρ (timeTestPair h x) = timeLaplace ρ (timeLine h x) := by
  unfold timeTube timeTestPair timeLine
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,sub_zero]
  congr 1
  push_cast
  linear_combination -(h:ℂ)*Complex.I_sq

def boundaryFunctional (ρ : Measure ℝ) [ρ.HasTemperateGrowth] :
    SchwartzMap ℝ ℂ →L[ℂ] ℂ :=
  (SchwartzMap.integralCLM ℂ ρ).comp (SchwartzMap.fourierTransformCLM ℂ)

theorem wilson_time_boundary (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, ∃ Gp : ℕ → ℝ → ℝ,
    let C := refineWilsonMesh (ravelTraceWilsonFamily g slope (traceNormalization g slope)) φ hφ
    WilsonRegularity C ∧
    (∀ p : ℕ, ∀ t : ℝ, 0 < t → t < (p : ℝ)+1 → ∀ j : ℕ → ℕ,
      Tendsto (fun i => oddTraceTime (φ i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => C.finiteMoment i p (fun _ : Fin 2 => RavelTraceToken.trace 1)
        ![(0 : Site (ravelLattice g slope (φ i) p)), tsite (ravelLattice g slope (φ i) p) (2*j i+1)])
        atTop (𝓝 (Gp p t : ℂ))) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ ρ : Measure ℝ, ∃ cut : HasEnergyCutoffs ρ, ∃ hn : ρ (Iio 0) = 0,
        IsFiniteMeasureOnCompacts ρ ∧ TraceControlled ρ ∧
        DifferentiableOn ℂ (timeTube ρ) (Hierarchy.orderedTube 2) ∧
        (∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 < t,
          Tendsto (fun i => (Gp (p (q i)) (s+t) : ℂ)) atTop
            (𝓝 ⟪traceState cut a,traceState cut b⟫_ℂ) ∧
          timeTube ρ ![-(s:ℂ)*Complex.I,(t:ℂ)*Complex.I] =
            ⟪traceState cut a,traceState cut b⟫_ℂ) ∧
        (∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 ≤ t,
          evolve hn b (traceState cut a) = traceState cut (add_pos_of_nonneg_of_pos b a)) ∧
        ∃ B : SchwartzMap ℝ ℂ →L[ℂ] ℂ, ∀ f : SchwartzMap ℝ ℂ,
          B f = timeBoundary ρ f ∧
          Tendsto (fun h => ∫ x, timeTube ρ (timeTestPair h x) * f x) (𝓝[>] 0) (𝓝 (B f)) := by
  obtain ⟨φ,hφ,Gp,reg,mesh,volumeLimit⟩ := wilson_trace_states hg hs
  refine ⟨φ,hφ,Gp,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,ρ,cut,hn,hc,cap,gram,step,_⟩ := volumeLimit p hp
  have : ρ.HasTemperateGrowth := trace_temperate cut cap
  refine ⟨q,hq,ρ,cut,hn,hc,cap,timeTube_analytic hn cut,?_,step,
    boundaryFunctional ρ,fun f => ⟨rfl,?_⟩⟩
  · intro s t a b
    refine ⟨gram s t a b,?_⟩
    rw [traceState_gram,← Complex.ofReal_neg,timeTube_root,sub_neg_eq_add,add_comm t s]
  · simp_rw [timeTestPair_eq]
    exact time_boundary_limit hn cut cap f

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_time_boundary
