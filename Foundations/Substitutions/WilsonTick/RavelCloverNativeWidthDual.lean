import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthGrid

/-! # Compact dual coordinates for two-time Wilson smears -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open CloverSplit (nested nested_volume nested_mesh)
open scoped ENNReal

variable {N : ℕ} {F : ℕ → ℕ → ℝ} {C : ℝ}

def ControlledGrid (N : ℕ) (F : ℕ → ℕ → ℝ) (C : ℝ) :=
  ∀ z, |grid N F z| ≤ C

theorem grid_product_bound (h : ControlledGrid N F C) (f : Test) (z : Q) :
    ‖f z * grid N F z‖ ≤ C * ‖f‖ := by
  rw [norm_mul,mul_comm,Real.norm_eq_abs]
  exact mul_le_mul (h z) (ContinuousMap.norm_coe_le_norm f z) (norm_nonneg _)
    ((abs_nonneg _).trans (h z))

theorem grid_integrable (h : ControlledGrid N F C) (f : Test) :
    Integrable (fun z => f z * grid N F z) volume :=
  (integrable_const (C*‖f‖)).mono'
    ((f.continuous.measurable.mul (grid_contained N F)).aestronglyMeasurable)
    (Eventually.of_forall (grid_product_bound h f))

def functional (h : ControlledGrid N F C) : Test →ₗ[ℝ] ℝ where
  toFun := tested N F
  map_add' f u := by
    simp only [tested_eq,ContinuousMap.add_apply,add_mul]
    exact integral_add (grid_integrable h f) (grid_integrable h u)
  map_smul' a f := by
    simp only [tested_eq,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,
      RingHom.id_apply]

theorem tested_bound (h : ControlledGrid N F C) (f : Test) : ‖tested N F f‖ ≤ C * ‖f‖ := by
  rw [tested_eq]
  simpa using norm_integral_le_of_norm_le_const (μ := volume)
    (Eventually.of_forall (grid_product_bound h f))

abbrev Responses (C : ℝ) := (WeakDual.toStrongDual ⁻¹'
  Metric.closedBall (0 : StrongDual ℝ Test) C : Set (WeakDual ℝ Test))

instance compactResponses (C : ℝ) : CompactSpace ↥(Responses C) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall _ _)

instance metrizableResponses (C : ℝ) : TopologicalSpace.MetrizableSpace ↥(Responses C) :=
  WeakDual.metrizable_of_isCompact ℝ Test _ (WeakDual.isCompact_closedBall _ _)

def represented (cp : 0 ≤ C) (h : ControlledGrid N F C) : Responses C := by
  let L := (functional h).mkContinuous C (tested_bound h)
  refine ⟨StrongDual.toWeakDual L,?_⟩
  change L ∈ Metric.closedBall (0 : StrongDual ℝ Test) C
  have z : ‖(L : StrongDual ℝ Test)‖ ≤ C := L.opNorm_le_bound cp (tested_bound h)
  exact Metric.mem_closedBall.mpr ((dist_zero_right (L : StrongDual ℝ Test)).trans_le z)

open scoped Classical in
def coordinate (N : ℕ) (F : ℕ → ℕ → ℝ) (cp : 0 ≤ C) : Responses C :=
  if h : ControlledGrid N F C then represented cp h else
    ⟨0,by
      change (0 : StrongDual ℝ Test) ∈ Metric.closedBall 0 C
      simpa [Metric.mem_closedBall] using cp⟩

theorem coord_eq (cp : 0 ≤ C) (h : ControlledGrid N F C) (f : Test) :
    (coordinate N F cp).val f = tested N F f := by
  rw [coordinate,dif_pos h]
  rfl

theorem evaluate {ι : Type*} {l : Filter ι} {R : ι → Responses C} {v : Responses C}
    (h : Tendsto R l (𝓝 v)) (f : Test) :
    Tendsto (fun j => (R j).val f) l (𝓝 (v.val f)) :=
  ((WeakDual.eval_continuous f).comp continuous_subtype_val).continuousAt.tendsto.comp h
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
