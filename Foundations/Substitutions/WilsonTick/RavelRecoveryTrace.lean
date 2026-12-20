import Foundations.Substitutions.WilsonTick.RavelRecoveryCell
import Foundations.Substitutions.WilsonTick.RavelTraceCoefficient

/-! # Trace recovery on a shrinking physical length scale -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module Topology
noncomputable section
variable {g : GaugeGroup}

def localDepth (D : ℝ) (a : ℕ) := recoveryDepth D (Real.sqrt (Real.sqrt (Real.sqrt D))) a

private theorem mesh_denominator (C : WilsonFamily g) :
    Tendsto (fun N => (C.mesh N)⁻¹) atTop atTop := by
  simpa only [WilsonFamily.mesh,inv_inv,Function.comp_def] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp C.denominatorStrict.tendsto_atTop

theorem physical_depth_zero (C : WilsonFamily g) (a : ℕ) :
    Tendsto (fun N => C.mesh N * (localDepth (C.mesh N)⁻¹ a : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun D : ℝ => (D⁻¹ * (localDepth D a : ℝ))) atTop (𝓝 0) := by
    have r : Tendsto (fun D : ℝ => Real.log D / Real.sqrt D) atTop (𝓝 0) := by
      simp_rw [Real.sqrt_eq_rpow]
      exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    have h' := ((r.const_mul (16*(a:ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    rw [mul_zero,add_zero] at h'
    refine squeeze_zero' ?_ ?_ h'
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with D hd
      positivity
    filter_upwards [eventually_gt_atTop (1:ℝ)] with D hd
    have hp : 0 < D := by linarith
    let t := Real.sqrt (Real.sqrt (Real.sqrt D))
    have ht : t^4 = Real.sqrt D := by
      unfold t
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have he := Nat.ceil_lt_add_one (mul_nonneg
      (Real.log_nonneg (one_le_pow₀ hd.le : 1 ≤ D^a)) (by positivity : 0 ≤ 16*t^4))
    apply (mul_le_mul_of_nonneg_left he.le (inv_nonneg.mpr hp.le)).trans_eq
    rw [ht,Real.log_pow]
    change _ = 16 * (a:ℝ) * (Real.log D / Real.sqrt D) + D⁻¹
    field_simp
    linear_combination (16 * (a:ℝ) * Real.log D) * Real.sq_sqrt hp.le
  simpa only [Function.comp_def,inv_inv] using h.comp (mesh_denominator C)

def traceDepth (C : WilsonFamily g) (a k q N : ℕ) :=
  localDepth (C.mesh N)⁻¹ (8*(q+1)+(a+k)*2)

def recoveredProfile (C : WilsonFamily g) (Z : ℕ → ℝ) (a k q N p n : ℕ) :=
  let L := C.period p * C.denominator N
  Z N^2 * recoveredPair (wilsonLaw g L (C.beta N p) C.haar) (traceDepth C a k q N)
    (tsite L n) 0

/-- Uniform in the separation index and in every polynomially growing box.
The normalization may be chosen at each mesh. -/
theorem recovery_trace_error {C : WilsonFamily g} (hg : g.IsSimple) (reg : WilsonRegularity C)
    (a k q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p, (C.period p).val ≤ (C.denominator N).val ^ q →
      ∀ Z : ℕ → ℝ, Z N ^ 2 ≤ ((C.mesh N)⁻¹)^a → ∀ n,
        |cellMomentProfile C Z N p n - recoveredProfile C Z a k q N p n| ≤
          7776 * C.mesh N^k := by
  filter_upwards [recoveredPair_mesh hg reg 8 (a+k) q,(mesh_denominator C).eventually_ge_atTop 1]
    with N h hd
  intro p hp Z hz n
  let D := (C.mesh N)⁻¹
  let L := C.period p * C.denominator N
  let μ := wilsonLaw g L (C.beta N p) C.haar
  let t := Real.sqrt (Real.sqrt (Real.sqrt D))
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hd))
  have et : D = t^8 := by
    have hp' : 0 < D := lt_of_lt_of_le zero_lt_one hd
    unfold t
    rw [show (8:ℕ) = 2*2*2 by decide,pow_mul,pow_mul,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),Real.sq_sqrt hp'.le]
  have b := h p hp t ht et.le (tsite L n) 0
  have e : cellMomentProfile C Z N p n = Z N^2 * cellPair μ (tsite L n) 0 :=
    congrArg Complex.re (cellMoment_pair C Z N p (tsite L n) 0)
  have hm : 0 < C.mesh N := by unfold WilsonFamily.mesh; positivity
  rw [e,recoveredProfile,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul hz b (abs_nonneg _) (by positivity)).trans_eq
  rw [pow_add,inv_pow]
  field_simp

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.physical_depth_zero
#print axioms Foundations.Substitutions.WilsonTick.recovery_trace_error
