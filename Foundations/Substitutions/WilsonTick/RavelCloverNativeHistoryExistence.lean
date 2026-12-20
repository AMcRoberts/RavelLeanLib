import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryReadout

/-! # The empty word recovers the original probability on observations -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}

def vacuum (x : Cube) := (x 0).val ^ 2 / (budget 0 / 2)

theorem vacuum_nn (x : Cube) : 0 ≤ vacuum x :=
  div_nonneg (sq_nonneg _) (half_pos (budget_pos 0)).le

theorem vacuum_cont : Continuous vacuum := by unfold vacuum; fun_prop

def vacant (g : GaugeGroup) (slope : ℝ) : Track g slope :=
  ⟨0,Fin.elim0,fun _ _ => Fin.elim0⟩

def withVacuum (T : Family g slope) : Family g slope
  | 0 => vacant g slope
  | i+1 => T i

def source (T : Family g slope) := observe (withVacuum T)

theorem source_zero (T : Family g slope) (N p : ℕ) :
    ⇑(source T N p 0) = fun _ => 1 := by
  funext U
  change field g slope N p (n := 0) (advance ((vacant g slope).sites N p) 1) U = 1
  simp [field]

theorem kernel_zero (T : Family g slope) (N p : ℕ) :
    kernel (source T) N p 0 0 = 1 := by
  have := law_prob g slope N p
  unfold kernel
  rw [source_zero,plane_one continuous_const (fun _ _ _ => rfl)]
  simp

section
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → C(Ω,ℝ))

theorem undo_weight {N : ℕ} (hn : 0 < N) (unit : gram μ X 0 0 = 1) (f : C(Cube,ℝ)) :
    (∫ x, vacuum x * f x ∂(observation μ X N : Measure Cube)) =
      ∫ z, (X 0 z)^2 * f (encode μ X N z) ∂μ := by
  have a := amp_identity μ X 0
  rw [unit] at a
  have e : amp μ X 0 ^ 2 = budget 0 / 2 := by linarith
  unfold observation
  rw [ProbabilityMeasure.toMeasure_map,integral_map (encode_cont μ X N).measurable.aemeasurable
    (show Continuous (fun x => vacuum x * f x) from vacuum_cont.mul f.continuous).aestronglyMeasurable]
  change (∫ z, vacuum (encode μ X N z) * f (encode μ X N z)
    ∂μ.withDensity (fun x => ENNReal.ofReal (density μ X N x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (density_cont μ X N).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  have hp := density_pos μ X N z
  rw [ENNReal.toReal_ofReal hp.le,smul_eq_mul]
  change density μ X N z * (coord μ X N 0 z ^ 2 / (budget 0 / 2) * _) = _
  rw [coord,if_pos hn,div_pow,Real.sq_sqrt hp.le,mul_pow,e]
  have bp := budget_pos 0
  field_simp

end

def vacuumMass (ν : Law) := ∫ x, vacuum x ∂(ν : Measure Cube)

theorem vacuum_balance (ν : Law) :
    vacuumMass ν = entry ν 0 0 / (budget 0 / 2) := by
  simp only [vacuumMass,vacuum,pow_two,integral_div]
  rfl

theorem unit_mass {T : Family g slope} (hm : StrictMono m)
    (v : Ordered (wilson (source T)) m o row ν) : vacuumMass ν = 1 := by
  let r := fun a : ℕ × ℕ => records_wilson (source T) (m a.2) (o a.1)
  have q : slack ν 0 = budget 0 / 2 := by
    apply tendsto_nhds_unique (slack_limit v.limit 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hm.tendsto_atTop.comp nested_mesh).eventually_gt_atTop 0] with a h
    have eq := (r a).balance (i := 0) h
    rw [kernel_zero] at eq
    change budget 0 / 2 = slack (wilson (source T) (m a.2) (o a.1)) 0
    linarith
  unfold slack at q
  rw [vacuum_balance,show entry ν 0 0 = budget 0 / 2 by linarith,
    div_self (half_pos (budget_pos _)).ne']

def physical (ν : Law) (u : vacuumMass ν = 1) : Law := by
  refine ⟨(ν : Measure Cube).withDensity (fun x => ENNReal.ofReal (vacuum x)),⟨?_⟩⟩
  have h := vacuum_cont.integrable_of_hasCompactSupport
    (μ := (ν : Measure Cube)) (HasCompactSupport.of_compactSpace _)
  unfold vacuumMass at u
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall vacuum_nn),u,ENNReal.ofReal_one]

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
