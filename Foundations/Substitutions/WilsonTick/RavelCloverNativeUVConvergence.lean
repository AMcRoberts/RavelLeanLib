import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVIntegral

/-! # Strong convergence of Wilson time densities through the contact region -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

abbrev timeLaw := (volume : Measure ℝ).restrict (Ioc 0 traceRadius)
def critical (X : ℝ → ℝ) (t : ℝ) := t^7 * X t
def errorMass (X Y : ℝ → ℝ) := ∫ t, |critical X t - critical Y t| ∂timeLaw

theorem critical_measurable (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    Measurable (critical (atTime g slope N p)) := by
  have tick : Measurable (fun u => oddScale u N) :=
    ((measurable_id'.mul_const _).div_const _).nat_floor
  exact (measurable_id'.pow_const 7).mul
    ((measurable_of_countable (fun k => read g slope N p (2*k+1))).comp tick)

theorem critical_majorant (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    ∃ C ≥ (1:ℝ), (∀ᶠ j in atTop, ∀ p, ∀ᵐ t ∂timeLaw,
      ‖critical (atTime g slope (m j) p) t‖ ≤ C*density t) ∧
      (∀ p, ∀ᵐ t ∂timeLaw, ‖critical (F p) t‖ ≤ C*density t) ∧
      ∀ᵐ t ∂timeLaw, ‖critical G t‖ ≤ C*density t := by
  obtain ⟨C,cp,cap⟩ := critical_cap hg hs
  have b := L.meshMono.tendsto_atTop.eventually cap
  have q (p : ℕ) (t : ℝ) (tm : t ∈ Ioc (0:ℝ) traceRadius) :
      ‖critical (F p) t‖ ≤ C*density t := by
    have small : t < (p:ℝ)+1 := by linarith [tm.2,radius_lt,Nat.cast_nonneg (α := ℝ) p]
    have e := L.mesh p t ⟨tm.1,small⟩ _ ((oddScale_tendsto tm.1.le).comp L.meshMono.tendsto_atTop)
    apply le_of_tendsto (e.const_mul (t^7)).norm
    filter_upwards [b] with j h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg tm.1.le 7)]
    exact h p t tm
  refine ⟨C,cp,?_,fun p => ?_,?_⟩
  · filter_upwards [b] with j h p
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t tm
    rw [critical,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg tm.1.le 7)]
    exact h p t tm
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t tm using q p t tm
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t tm
  exact le_of_tendsto ((L.volume t tm.1).const_mul (t^7)).norm
    (Eventually.of_forall fun i => q (o i) t tm)

theorem critical_convergence (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    Integrable (critical G) timeLaw ∧
    (∀ᶠ a in nested, Integrable (critical (sample g slope m o a)) timeLaw) ∧
    Tendsto (fun a => errorMass (sample g slope m o a) G) nested (𝓝 0) := by
  obtain ⟨C,_,b,q,z⟩ := critical_majorant hg hs L
  have h : Integrable density timeLaw := density_mass.1
  have cap := h.const_mul C
  have meas (p j) := (critical_measurable g slope (m j) p).aestronglyMeasurable (μ := timeLaw)
  have mesh (p) : ∀ᵐ t ∂timeLaw,
      Tendsto (fun j => critical (atTime g slope (m j) p) t) atTop (𝓝 (critical (F p) t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t tm
    have small : t < (p:ℝ)+1 := by linarith [tm.2,radius_lt,Nat.cast_nonneg (α := ℝ) p]
    exact (L.mesh p t ⟨tm.1,small⟩ _
      ((oddScale_tendsto tm.1.le).comp L.meshMono.tendsto_atTop)).const_mul _
  have row (p) := aestronglyMeasurable_of_tendsto_ae atTop (meas p) (mesh p)
  have vol : ∀ᵐ t ∂timeLaw,
      Tendsto (fun i => critical (F (o i)) t) atTop (𝓝 (critical G t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t tm using (L.volume t tm.1).const_mul _
  have gm := aestronglyMeasurable_of_tendsto_ae atTop (fun i => row (o i)) vol
  have bd (X : ℝ → ℝ) (v : ∀ᵐ t ∂timeLaw, ‖critical X t‖ ≤ C*density t) :
      ∀ᵐ t ∂timeLaw, ‖|critical X t - critical G t|‖ ≤ C*density t+C*density t := by
    filter_upwards [v,z] with t a d
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add a d)
  refine ⟨cap.mono' gm z,?_,?_⟩
  · filter_upwards [nested_mesh.eventually b] with a u
    exact cap.mono' (meas (o a.1) a.2) (u _)
  apply nested_limit (X := fun i j => errorMass (atTime g slope (m j) (o i)) G)
    (Y := fun i => errorMass (F (o i)) G)
  · refine Eventually.of_forall fun i => ?_
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun j => ((meas (o i) j).sub gm).norm)
      (b.mono fun _ a => bd _ (a (o i))) (cap.add cap)
      ((mesh (o i)).mono fun _ e => (e.sub_const _).abs)
  have v := tendsto_integral_filter_of_dominated_convergence
    (μ := timeLaw) (F := fun i t => |critical (F (o i)) t - critical G t|)
    (f := fun t => |critical G t-critical G t|) _
    (Eventually.of_forall fun i => ((row (o i)).sub gm).norm)
    (Eventually.of_forall fun i => bd _ (q (o i))) (cap.add cap)
    (vol.mono fun _ e => (e.sub_const _).abs)
  simpa only [errorMass,sub_self,abs_zero,integral_zero] using v

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.critical_convergence
