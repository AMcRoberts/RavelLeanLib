import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVCritical

/-! # Exact mass of the critical logarithmic envelope down to time zero -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


def criticalMass (t : ℝ) := -(Real.log t)⁻¹

theorem criticalMass_deriv (tm : t ∈ Ioc (0:ℝ) traceRadius) :
    HasDerivAt criticalMass (density t) t := by
  have l := Real.log_neg tm.1 (tm.2.trans_lt radius_lt)
  have eq := ((Real.hasDerivAt_log tm.1.ne').inv l.ne).neg
  unfold criticalMass density
  convert eq using 1
  all_goals first | rfl | ring

theorem criticalMass_cont : ContinuousOn criticalMass (Icc 0 traceRadius) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl|tp
  · apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt criticalMass
    simpa using Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot.neg
  exact (criticalMass_deriv ⟨tp,ht.2⟩).continuousAt.continuousWithinAt

theorem density_integral (tm : t ∈ Ioc (0:ℝ) traceRadius) :
    IntegrableOn density (Ioc 0 t) ∧
    (∫ x in Ioc 0 t, density x) = criticalMass t := by
  have c := criticalMass_cont.mono (Icc_subset_Icc_right tm.2)
  have ok (x : ℝ) (hx : x ∈ Ioo 0 t) : x ∈ Ioc 0 traceRadius :=
    ⟨hx.1,hx.2.le.trans tm.2⟩
  have der (x) (hx : x ∈ Ioo 0 t) := criticalMass_deriv (ok x hx)
  have h := intervalIntegral.integrableOn_deriv_of_nonneg c der
    (fun x hx => (density_pos (ok x hx)).le)
  refine ⟨h,?_⟩
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le tm.1.le c der
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le tm.1.le).mpr h)
  rw [intervalIntegral.integral_of_le tm.1.le,show criticalMass 0=0 by simp [criticalMass],sub_zero] at a
  exact a

theorem density_mass : IntegrableOn density (Ioc 0 traceRadius) ∧
    (∫ x in Ioc 0 traceRadius, density x) = 1 := by
  simpa [criticalMass,traceRadius] using density_integral (t := traceRadius) ⟨radius_pos,le_rfl⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
