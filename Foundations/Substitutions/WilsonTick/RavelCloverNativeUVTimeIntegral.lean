import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSmearing

/-! # Whole-time convergence in the source norm along the prescribed Wilson limits -/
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

def sourceError (X Y : ℝ → ℝ) := ∫ t, |sheet X t - sheet Y t| ∂future
def finiteRead (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (a : ℕ × ℕ) :=
  grid g slope (m a.2) (o a.1)

theorem grid_meas (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    Measurable (sheet (grid g slope N p)) := by
  have tick : Measurable (fun u => oddScale u N) :=
    ((measurable_id'.mul_const _).div_const _).nat_floor
  have h : Measurable (atTime g slope N p) :=
    (measurable_of_countable (fun k => read g slope N p (2*k+1))).comp tick
  have c : Continuous (stencil 0) := by unfold stencil; fun_prop
  exact c.measurable.mul (h.indicator measurableSet_Ioc)

theorem sheet_convergence (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    Integrable (sheet G) future ∧
    (∀ᶠ a in nested, Integrable (sheet (finiteRead g slope m o a)) future) ∧
    Tendsto (fun a => sourceError (finiteRead g slope m o a) G) nested (𝓝 0) := by
  obtain ⟨B,cap,u⟩ := sheet_cap hg hs
  have b : ∀ᶠ j in atTop, ∀ p, ∀ᵐ t ∂future, ‖sheet (grid g slope (m j) p) t‖ ≤ B t := by
    filter_upwards [L.meshMono.tendsto_atTop.eventually u] with j hj p
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hj p t ht
  have meas (p j) := (grid_meas g slope (m j) p).aestronglyMeasurable (μ := future)
  have mesh (p) : ∀ᵐ t ∂future,
      Tendsto (fun j => sheet (grid g slope (m j) p) t) atTop (𝓝 (sheet (inside p (F p)) t)) := by
    filter_upwards with t
    by_cases h : t ∈ Ioc (0:ℝ) (((p:ℝ)+1)/2)
    · have small : t < (p:ℝ)+1 := by linarith [h.2,Nat.cast_nonneg (α := ℝ) p]
      simp only [sheet,grid,inside,indicator_of_mem h]
      exact (L.mesh p t ⟨h.1,small⟩ _
        ((oddScale_tendsto h.1.le).comp L.meshMono.tendsto_atTop)).const_mul _
    simp only [sheet,grid,inside,indicator_of_notMem h,mul_zero]
    exact tendsto_const_nhds
  have row (p) := aestronglyMeasurable_of_tendsto_ae atTop (meas p) (mesh p)
  have vol : ∀ᵐ t ∂future,
      Tendsto (fun i => sheet (inside (o i) (F (o i))) t) atTop (𝓝 (sheet G t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t tp
    apply ((L.volume t tp).const_mul (stencil 0 t)).congr'
    filter_upwards [(tendsto_natCast_atTop_atTop.comp L.volumeMono.tendsto_atTop).eventually_ge_atTop
      (2*t)] with i hi
    have m : t ∈ Ioc (0:ℝ) (((o i:ℝ)+1)/2) := ⟨tp,by simp only [Function.comp_apply] at hi; linarith⟩
    rw [sheet,inside,indicator_of_mem m]
  have q (p) : ∀ᵐ t ∂future, ‖sheet (inside p (F p)) t‖ ≤ B t := by
    obtain ⟨j,hj⟩ := eventually_atTop.1 b
    filter_upwards [mesh p,ae_all_iff.mpr (fun k => hj (k+j) (Nat.le_add_left _ _) p)]
      with t ht bound
    exact le_of_tendsto ht.norm (eventually_atTop.2 ⟨j,fun i hi => by
      simpa only [Nat.sub_add_cancel hi] using bound (i-j)⟩)
  have z : ∀ᵐ t ∂future, ‖sheet G t‖ ≤ B t := by
    filter_upwards [vol,ae_all_iff.mpr q] with t ht bound
    exact le_of_tendsto ht.norm (Eventually.of_forall fun i => bound (o i))
  have gm := aestronglyMeasurable_of_tendsto_ae atTop (fun i => row (o i)) vol
  have bd (X : ℝ → ℝ) (v : ∀ᵐ t ∂future, ‖sheet X t‖ ≤ B t) :
      ∀ᵐ t ∂future, ‖|sheet X t - sheet G t|‖ ≤ B t+B t := by
    filter_upwards [v,z] with t a d
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add a d)
  refine ⟨cap.mono' gm z,?_,?_⟩
  · filter_upwards [nested_mesh.eventually b] with a u
    exact cap.mono' (meas (o a.1) a.2) (u _)
  apply nested_limit (X := fun i j => sourceError (grid g slope (m j) (o i)) G)
    (Y := fun i => sourceError (inside (o i) (F (o i))) G)
  · refine Eventually.of_forall fun i => ?_
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun j => ((meas (o i) j).sub gm).norm)
      (b.mono fun _ a => bd _ (a (o i))) (cap.add cap)
      ((mesh (o i)).mono fun _ e => (e.sub_const _).abs)
  have v := tendsto_integral_filter_of_dominated_convergence
    (μ := future) (F := fun i t => |sheet (inside (o i) (F (o i))) t - sheet G t|)
    (f := fun t => |sheet G t-sheet G t|) _
    (Eventually.of_forall fun i => ((row (o i)).sub gm).norm)
    (Eventually.of_forall fun i => bd _ (q (o i))) (cap.add cap)
    (vol.mono fun _ e => (e.sub_const _).abs)
  simpa only [sourceError,sub_self,abs_zero,integral_zero] using v


end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.sheet_convergence
