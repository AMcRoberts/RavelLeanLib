import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryDensity

/-! # The compact observation law and its exact inverse -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → C(Ω,ℝ))


def weighted (N : ℕ) : ProbabilityMeasure Ω := by
  refine ⟨μ.withDensity (fun x => ENNReal.ofReal (density μ F N x)),⟨?_⟩⟩
  have h := (density_cont μ F N).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun x => (density_pos μ F N x).le),
    mass_one,ENNReal.ofReal_one]

def observation (N : ℕ) : ProbabilityMeasure Cube :=
  (weighted μ F N).map (encode_cont μ F N).measurable.aemeasurable

def product (i j : ℕ) : BoundedContinuousFunction Cube ℝ :=
  BoundedContinuousFunction.mkOfCompact
    (⟨fun x => (x i).val * (x j).val,by fun_prop⟩ : C(Cube,ℝ))

def entry (ν : ProbabilityMeasure Cube) (i j : ℕ) :=
  ∫ x, product i j x ∂(ν : Measure Cube)

def slack (ν : ProbabilityMeasure Cube) (i : ℕ) := budget i - entry ν i i

def decode (ν : ProbabilityMeasure Cube) (i j : ℕ) :=
  entry ν i j / (Real.sqrt (slack ν i) * Real.sqrt (slack ν j))

theorem exact_entry {N i j : ℕ} (hi : i < N) (hj : j < N) :
    entry (observation μ F N) i j = amp μ F i * amp μ F j * gram μ F i j := by
  unfold entry observation
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    (encode_cont μ F N).measurable.aemeasurable (product i j).continuous.aestronglyMeasurable]
  change (∫ x, product i j (encode μ F N x)
    ∂μ.withDensity (fun x => ENNReal.ofReal (density μ F N x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (density_cont μ F N).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),gram,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hp := density_pos μ F N x
  rw [ENNReal.toReal_ofReal hp.le,smul_eq_mul]
  change density μ F N x * (coord μ F N i x * coord μ F N j x) = _
  rw [coord,if_pos hi,coord,if_pos hj,div_mul_div_comm,← sq,Real.sq_sqrt hp.le,
    mul_div_cancel₀ _ hp.ne']
  ring

theorem exact_slack {N i : ℕ} (hi : i < N) :
    slack (observation μ F N) i = amp μ F i ^ 2 := by
  rw [slack,exact_entry μ F hi hi,← sq,← amp_identity μ F i,add_sub_cancel_right]

theorem exact_decode {N i j : ℕ} (hi : i < N) (hj : j < N) :
    decode (observation μ F N) i j = gram μ F i j := by
  rw [decode,exact_entry μ F hi hj,exact_slack μ F hi,exact_slack μ F hj,
    Real.sqrt_sq (amp_pos μ F i).le,Real.sqrt_sq (amp_pos μ F j).le,
    mul_div_cancel_left₀ _ (mul_pos (amp_pos μ F i) (amp_pos μ F j)).ne']

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
