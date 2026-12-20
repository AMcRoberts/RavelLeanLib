import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryState

/-! # Exact accounting on the zero set of the vacuum coordinate -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}


def ratio (ν : Law) (i : ℕ) (x : Cube) := readout ν i x / Real.sqrt (vacuum x)

def boundary (ν : Law) (i j : ℕ) :=
  ∫ x in {x : Cube | vacuum x = 0}, readout ν i x * readout ν j x ∂(ν : Measure Cube)

theorem boundary_nn (ν : Law) (i : ℕ) : 0 ≤ boundary ν i i :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem boundary_formula (ν : Law) (u : vacuumMass ν = 1) (i j : ℕ) :
    decode ν i j = (∫ x, ratio ν i x * ratio ν j x ∂(physical ν u : Measure Cube)) +
      boundary ν i j := by
  let S := {x : Cube | vacuum x = 0}
  have ms : MeasurableSet S := (isClosed_eq vacuum_cont continuous_const).measurableSet
  let f := fun x => readout ν i x * readout ν j x
  have fi : Integrable f (ν : Measure Cube) :=
    ((readout_cont ν i).mul (readout_cont ν j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : (∫ x, ratio ν i x * ratio ν j x ∂(physical ν u : Measure Cube)) =
      ∫ x in Sᶜ, f x ∂(ν : Measure Cube) := by
    change (∫ x, ratio ν i x * ratio ν j x
      ∂(ν : Measure Cube).withDensity (fun x => ENNReal.ofReal (vacuum x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul vacuum_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_indicator ms.compl]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (vacuum_nn _),smul_eq_mul]
    by_cases z : vacuum x = 0
    · rw [z,zero_mul,Set.indicator_of_notMem (show x ∉ Sᶜ from fun h => h z)]
    rw [Set.indicator_of_mem (show x ∈ Sᶜ from z),ratio,ratio,div_mul_div_comm,
      ← sq,Real.sq_sqrt (vacuum_nn x),mul_div_cancel₀ _ z]
  rw [eq,decode_eq,add_comm]
  exact (integral_add_compl ms fi).symm

theorem boundary_gram (ν : Law) {d : ℕ} (a : Fin d → ℕ) (v : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * boundary ν (a i) (a j) := by
  let S := {x : Cube | vacuum x = 0}
  let μ := (ν : Measure Cube).restrict S
  let f := fun i x => v i * readout ν (a i) x
  have hi (i j) : Integrable (fun x => f i x * f j x) μ :=
    (((readout_cont ν (a i)).const_mul (v i)).mul
      ((readout_cont ν (a j)).const_mul (v j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have pos : 0 ≤ ∫ x, (∑ i, f i x) * (∑ i, f i x) ∂μ :=
    integral_nonneg fun _ => mul_self_nonneg _
  refine pos.trans_eq ?_
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold boundary
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by unfold f; ring)

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
