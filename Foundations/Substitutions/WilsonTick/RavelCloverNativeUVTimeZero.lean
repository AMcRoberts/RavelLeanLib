import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVEnergy

/-! # A zero-time Hilbert vector for the fourth resolvent of the trace -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

def kernelFour (E : ℝ) : ℂ := Complex.ofReal (((1+|E|:ℝ)^4 : ℝ)⁻¹)

theorem kernelFour_norm (E : ℝ) : ‖kernelFour E‖^2 = inverseMass E := by
  rw [kernelFour,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,← pow_mul]
  rfl

theorem source_mem (h : Integrable inverseMass ρ) : MemLp kernelFour 2 ρ := by
  have c : Continuous kernelFour := by
    have c : Continuous (fun E : ℝ => ((1+|E|)^4)⁻¹) := Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
    exact Complex.continuous_ofReal.comp c
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  exact h.congr (Eventually.of_forall fun E => (kernelFour_norm E).symm)

def source (h : Integrable inverseMass ρ) : TraceSpace ρ :=
  (source_mem h).toLp _

theorem source_ae (h : Integrable inverseMass ρ) :
    ⇑(source h) =ᵐ[ρ] kernelFour := (source_mem h).coeFn_toLp

def fourthPower (x y : TraceSpace ρ) :=
  ∀ᵐ E ∂ρ, y E = (((1+E:ℝ)^4 : ℝ) : ℂ) * x E

theorem source_trace (h : Integrable inverseMass ρ) (cut : HasEnergyCutoffs ρ)
    (hn : ρ (Iio 0) = 0) (tp : 0 < t) :
    fourthPower (evolve hn tp.le (source h)) (traceState cut tp) := by
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  unfold fourthPower
  filter_upwards [pos,evolve_ae hn tp.le (source h),source_ae h,traceState_ae cut tp]
    with E ep a b c
  rw [a,b,c,kernelFour,abs_of_nonneg ep,mul_left_comm,← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity),Complex.ofReal_one,mul_one]

theorem fourth_unique {x y z : TraceSpace ρ} (a : fourthPower x y)
    (b : fourthPower x z) : y = z := by
  apply Lp.ext
  filter_upwards [a,b] with _ u v using u.trans v.symm

theorem trace_norm_integral (x : TraceSpace ρ) :
    ‖x‖^2 = ∫ E, ‖x E‖^2 ∂ρ := by
  have eq := L2.inner_def (𝕜 := ℂ) x x
  rw [inner_self_eq_norm_sq_to_K] at eq
  have a : ((‖x‖^2 : ℝ) : ℂ) = ((∫ E, ‖x E‖^2 ∂ρ : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow,← integral_complex_ofReal]
    refine eq.trans ?_
    apply integral_congr_ae
    filter_upwards with E
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  exact Complex.ofReal_injective a

theorem source_norm (h : Integrable inverseMass ρ) :
    ‖source h‖^2 = ∫ E, inverseMass E ∂ρ := by
  rw [trace_norm_integral]
  apply integral_congr_ae
  filter_upwards [source_ae h] with E e
  rw [e,kernelFour_norm]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.source_trace
