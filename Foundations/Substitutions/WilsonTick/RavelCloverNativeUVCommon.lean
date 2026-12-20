import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSpread

import Foundations.Substitutions.WilsonTick.RavelCloverNativeLCP

/-! # The actual spectral difference on a common Hilbert space -/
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


theorem common_cut (a : HasEnergyCutoffs ν) (b : HasEnergyCutoffs μ) :
    HasEnergyCutoffs (ν+μ) := by
  intro t ht
  rw [lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨a t ht,b t ht⟩

theorem common_support (a : ν (Iio 0) = 0) (b : μ (Iio 0) = 0) :
    (ν+μ) (Iio 0) = 0 := by simp [a,b]

theorem common_read (a : HasEnergyCutoffs ν) (b : HasEnergyCutoffs μ)
    {t : ℝ} (ht : 0 < t) :
    energyRead (ν+μ) t = energyRead ν t + energyRead μ t :=
  integral_add_measure (energyRead_integrable a ht) (energyRead_integrable b ht)

section
variable [SigmaFinite ρ] [SigmaFinite ν] (le : ν ≤ ρ) (cut : HasEnergyCutoffs ρ)
  {s t : ℝ}

def part (ν ρ : Measure ℝ) (t E : ℝ) :=
  (ν.rnDeriv ρ E).toReal • timeFactor t E

omit [SigmaFinite ν] in
include le cut in
theorem part_mem (tp : 0 < t) : MemLp (part ν ρ t) 2 ρ := by
  have z : Measurable (timeFactor t) := (by unfold timeFactor; fun_prop : Continuous _).measurable
  apply (timeFactor_mem cut tp).of_le
    (((ν.measurable_rnDeriv ρ).ennreal_toReal.smul z).aestronglyMeasurable)
  filter_upwards [Measure.rnDeriv_le_one_of_le le] with E h
  change ‖part ν ρ t E‖ ≤ ‖timeFactor t E‖
  rw [part,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞) (show ν.rnDeriv ρ E ≤ 1 from h))

def piece (tp : 0 < t) : TraceSpace ρ := (part_mem le cut tp).toLp _

theorem piece_read (sp : 0 < s) (tp : 0 < t) :
    ⟪traceState cut sp,piece le cut tp⟫_ℂ = (energyRead ν (s+t) : ℂ) := by
  rw [L2.inner_def,energyRead,← integral_complex_ofReal]
  refine Eq.trans ?_ (integral_rnDeriv_smul (f := timeFactor (s+t))
    (Measure.absolutelyContinuous_of_le le))
  apply integral_congr_ae
  filter_upwards [traceState_ae cut sp,(part_mem le cut tp).coeFn_toLp] with E a b
  change ⟪traceState cut sp E,(part_mem le cut tp).toLp _ E⟫_ℂ = _
  rw [a,b,part,RCLike.inner_apply,smul_mul_assoc,timeFactor_add]
  congr 1
  change timeFactor t E * star (timeFactor s E) = _
  rw [show star (timeFactor s E) = timeFactor s E from Complex.conj_ofReal _,mul_comm]

end

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
