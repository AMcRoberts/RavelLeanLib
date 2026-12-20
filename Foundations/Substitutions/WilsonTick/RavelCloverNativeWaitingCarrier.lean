import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingSurvivors
import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPaired
import Foundations.Substitutions.WilsonTick.RavelTraceCarrier

/-! # Closed probes and norm conservation for the two actual Wilson refinements -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
open Foundations.Spectral.UnifiedCarrierGap
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


open scoped InnerProductSpace ENNReal
variable {μ : Measure ℝ}


variable {N p : ℕ → ℕ} {r : ℕ → ℝ}


/-- At each positive time shift the shifted difference probes are faithful
on the combined coarse and physical energy space. -/
def closedProbe (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (n : ℕ) (x : TraceSpace ρ) :=
  ‖⟪increment hn cut one_pos one_pos n,x⟫_ℂ‖

theorem faithful_closed (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (cap : Ceiling ρ) : FaithfulProbes (closedProbe hn cut) := by
  intro x hx
  exact (closed_detect hn cut cap one_pos one_pos x).mp
    fun n => norm_eq_zero.mp (hx n)

/-- The fixed signed carrier is tested before taking the length of
the comparison strip to infinity. -/
theorem carrier_collar [IsFiniteMeasureOnCompacts ν]
    (a : TraceTouch ν) (b : Physical G U μ)
    (collar : ∀ j : ℕ, ∃ r₀ C : ℝ, ∀ q : ℝ, ∃ L : ℝ, q ≤ L-r₀ ∧
      |(energyRead ν (j+5/2) - energyRead μ (j+5/2)) -
       (energyRead ν (j+7/2) - energyRead μ (j+7/2))| * (L-r₀) ≤ C) :
    ν = μ := by
  let _ := b.1
  let cut := common_cut a.cut b.2.2.1
  let hn := common_support a.supported b.2.1
  obtain ⟨x,read,nz⟩ := signed_vector a b cut
  let probe := closedProbe hn cut
  have faithful : FaithfulProbes probe := faithful_closed hn cut (paired_ceiling a b)
  apply nz.mp
  apply faithful_vanish_of_collar probe faithful x
  intro j
  obtain ⟨r₀,C,h⟩ := collar j
  refine ⟨r₀,C,fun q => ?_⟩
  obtain ⟨L,big,cap⟩ := h q
  refine ⟨L,big,?_⟩
  unfold probe closedProbe increment
  dsimp only
  rw [abs_of_nonneg (norm_nonneg _),inner_sub_left,evolve_trace,read,read,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show (j:ℝ)+1+1+1/2 = j+5/2 by ring,
    show (1:ℝ)+(j+1+1)+1/2 = j+7/2 by ring]
  exact cap

/-- A finite unweighted first moment would bound the whole trace at
time zero. Use exp(-E) + E ≥ 1 before integrating, including E=0. -/
theorem finite_moment_read (R : CloverSplit.Represents G ρ)
    (fin : Integrable (fun E : ℝ => E) ρ) : UVRead G 0 := by
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  have one : Integrable (fun _ : ℝ => (1:ℝ)) ρ := by
    apply ((energyRead_integrable cut (by norm_num : (0:ℝ)<1)).add fin).mono'
      aestronglyMeasurable_const
    filter_upwards with E
    rw [norm_one,Pi.add_apply,neg_one_mul]
    linarith only [Real.add_one_le_exp (-E)]
  let _ := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp one
  apply (finite_energy_zero cut hn).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact congrArg (fun u => zoomWeight t*u) (read t ht).symm

theorem finite_moment_tangent (R : CloverSplit.Represents G ρ)
    (fin : Integrable (fun E : ℝ => E) ρ)
    (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) (b : Physical G U μ) :
    ∀ t : ℝ, 0 < t → energyRead μ t = 0 := by
  intro t ht
  have z := uv_dilate (finite_moment_read R fin) ht
  rw [zero_div] at z
  exact tendsto_nhds_unique (b.2.2.2.2 t ht) (z.mono_left fine)

/-- Unit contact of the coarse Wilson profile and the Pisot collar on
closed probes together force access at all mark levels. -/
theorem carrier_access [IsFiniteMeasureOnCompacts ν]
    (R : CloverSplit.Represents G ρ) (fine : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (a : TraceTouch ν) (b : Physical G U μ)
    (collar : ∀ j : ℕ, ∃ r₀ C : ℝ, ∀ q : ℝ, ∃ L : ℝ, q ≤ L-r₀ ∧
      |(energyRead ν (j+5/2) - energyRead μ (j+5/2)) -
       (energyRead ν (j+7/2) - energyRead μ (j+7/2))| * (L-r₀) ≤ C) :
    ¬ Integrable (fun E : ℝ => E) ρ := by
  intro fin
  have eq := carrier_collar a b collar
  have h := finite_moment_tangent R fin fine b 1 one_pos
  rw [← eq,a.contact] at h
  exact one_ne_zero h

end UV
end
end Foundations.Substitutions.WilsonTick.CloverNative
