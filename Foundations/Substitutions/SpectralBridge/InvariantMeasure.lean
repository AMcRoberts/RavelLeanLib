import Foundations.Substitutions.SpectralBridge.AlmostPeriodicFlow

/-! Every continuous real flow on a nonempty compact metrizable space has an invariant
probability measure: a limit of time averages along one orbit. -/

namespace SpectralBridge.InvariantMeasure

open Foundations Foundations.FiniteAdelicCarrier.Executable MeasureTheory Topology Filter

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem exists_invariant (F : RealFlow Y) (cont : ∀ t, Continuous (F.act t)) (orbits : ∀ y, Continuous fun t => F.act t y)
    [Nonempty Y] : ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ ∀ t, MeasurePreserving (F.act t) μ μ := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨y⟩ := ‹Nonempty Y›
  let orb : ℝ → Y := fun t => F.act t y
  have orbm : Measurable orb := (orbits y).measurable
  -- time averages
  let base : ℕ → Measure ℝ := fun N => (ENNReal.ofReal (N+1))⁻¹ • volume.restrict (Set.Ioc 0 ((N:ℝ)+1))
  have prob (N : ℕ) : IsProbabilityMeasure ((base N).map orb) := by
    refine Measure.isProbabilityMeasure_map_iff orbm.aemeasurable |>.mpr ⟨?_⟩
    simp only [base, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity) ENNReal.ofReal_ne_top
  let ν : ℕ → ProbabilityMeasure Y := fun N => ⟨(base N).map orb,prob N⟩
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨μ,_,lim⟩ := (isCompact_univ (X := ProbabilityMeasure Y)).ultrafilter_le_nhds (𝒰.map ν) (by simp)
  have lim' : Tendsto ν (𝒰 : Filter ℕ) (𝓝 μ) := lim
  refine ⟨μ,inferInstance,fun s => ⟨(cont s).measurable,?_⟩⟩
  have fm : IsFiniteMeasure ((μ : Measure Y).map (F.act s)) := Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map (cont s).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have conv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim'
  let fs : BoundedContinuousFunction Y ℝ := f.compContinuous ⟨F.act s,cont s⟩
  have c₁ := conv fs
  have c₂ := conv f
  -- the two averages differ by at most two short pieces
  have avg (h : BoundedContinuousFunction Y ℝ) (N : ℕ) : ∫ x, h x ∂(ν N : Measure Y) = ((N:ℝ)+1)⁻¹ * ∫ t in (0:ℝ)..((N:ℝ)+1), h (orb t) := by
    change ∫ x, h x ∂((base N).map orb) = _
    rw [integral_map orbm.aemeasurable h.continuous.aestronglyMeasurable, intervalIntegral.integral_of_le (by positivity)]
    simp only [base]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have close (N : ℕ) : |(∫ x, fs x ∂(ν N : Measure Y)) - (∫ x, f x ∂(ν N : Measure Y))| ≤ 2 * |s| * ‖f‖/((N:ℝ)+1) := by
    rw [avg, avg, ← mul_sub]
    have g : Continuous fun t => f (orb t) := f.continuous.comp (orbits y)
    have ii (a b : ℝ) : IntervalIntegrable (fun t => f (orb t)) volume a b := g.intervalIntegrable a b
    have sh : ∫ t in (0:ℝ)..((N:ℝ)+1), fs (orb t) = ∫ t in s..((N:ℝ)+1+s), f (orb t) := by
      have e : (fun t => fs (orb t)) = fun t => f (orb (t+s)) := by
        funext t
        change f (F.act s (F.act t y)) = f (F.act (t+s) y)
        rw [← F.add_act, add_comm]
      rw [e, intervalIntegral.integral_comp_add_right (fun t => f (orb t)) s, zero_add]
    have d : (∫ t in s..((N:ℝ)+1+s), f (orb t)) - (∫ t in (0:ℝ)..((N:ℝ)+1), f (orb t)) =
        (∫ t in ((N:ℝ)+1)..((N:ℝ)+1+s), f (orb t)) - (∫ t in (0:ℝ)..s, f (orb t)) := by
      have a₁ := intervalIntegral.integral_add_adjacent_intervals (ii 0 s) (ii s ((N:ℝ)+1+s))
      have a₂ := intervalIntegral.integral_add_adjacent_intervals (ii 0 ((N:ℝ)+1)) (ii ((N:ℝ)+1) ((N:ℝ)+1+s))
      linarith
    have b (p q : ℝ) : |∫ t in p..q, f (orb t)| ≤ ‖f‖ * |q-p| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => f.norm_coe_le_norm _
    rw [sh, d, abs_mul, abs_inv, abs_of_pos (show (0:ℝ) < (N:ℝ)+1 by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ := b ((N:ℝ)+1) ((N:ℝ)+1+s)
    have h₂ := b 0 s
    rw [add_sub_cancel_left] at h₁
    rw [sub_zero] at h₂
    have := abs_sub (∫ t in ((N:ℝ)+1)..((N:ℝ)+1+s), f (orb t)) (∫ t in (0:ℝ)..s, f (orb t))
    linarith
  have zero : Tendsto (fun N : ℕ => 2 * |s| * ‖f‖/((N:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have zero' : Tendsto (fun N : ℕ => 2 * |s| * ‖f‖/((N:ℝ)+1)) (𝒰 : Filter ℕ) (𝓝 0) := zero.mono_left (Ultrafilter.of_le _)
  have diff := c₁.sub c₂
  have small := squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact close N) zero'
  have eq := tendsto_nhds_unique diff small
  exact sub_eq_zero.mp eq

end SpectralBridge.InvariantMeasure
