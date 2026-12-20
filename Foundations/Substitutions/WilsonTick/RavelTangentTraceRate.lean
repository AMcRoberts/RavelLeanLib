import Foundations.Substitutions.WilsonTick.RavelTangentCellPair
import Foundations.Substitutions.WilsonTick.RavelNormalizationBound

/-! # Scale of the Lie projection error after trace normalization -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def tangentMomentProfile (C : WilsonFamily g) (Z : ℕ → ℝ) (N p n : ℕ) :=
  let L := C.period p * C.denominator N
  Z N^2 * tangentPair (wilsonLaw g L (C.beta N p) C.haar) (tsite L n) 0

def projectedTraceError (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) (r : ℝ) :=
  let C := ravelWilsonFamily g slope
  let Z := traceNormalization g slope
  zoomWeight r * (cellMomentProfile C Z N p n - tangentMomentProfile C Z N p n)

theorem projected_trace_bound (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ A > 0, ∀ᶠ N : ℕ in atTop, ∀ p n (r : ℝ), 0 < r → r ≤ 1 → 1 ≤ ((N:ℝ)+2)*r →
      |projectedTraceError g slope N p n r| ≤
        A * ((((N:ℝ)+2)*r)^8 / Real.log ((N:ℝ)+2)) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  obtain ⟨K,hK,bound⟩ := wilson_tangent_pair_rate g C.haar
  obtain ⟨B,hB,hnorm⟩ := normalization_upper hg hs
  refine ⟨B*K/slope^3,by positivity,?_⟩
  have hmesh : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hcoupling : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hmesh).const_mul_atTop hs
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratio : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, Function.comp_apply] using (hsmall.comp hmesh).const_mul slope
  filter_upwards [hnorm,hcoupling.eventually_ge_atTop 2, hratio.eventually (gt_mem_nhds zero_lt_one)] with
    N hZ hN hr p n r r0 r1 addr
  have hβ : slope * Real.log ((N : ℝ) + 2) ≤ (N : ℝ) + 2 :=
    (div_le_one (by positivity)).1 hr.le
  let l := ravelLattice g slope N p
  have hlen : (N : ℝ) + 2 ≤ (l.val : ℝ) := by
    change (N : ℝ) + 2 ≤ ((C.period p * C.denominator N).val : ℝ)
    have hcp : 1 ≤ (C.period p).val := (C.period p).pos
    have hdn : (C.denominator N).val = N + 2 := rfl
    rw [PNat.mul_coe, hdn]
    exact_mod_cast le_mul_of_one_le_left (Nat.zero_le (N + 2)) hcp

  let D := (N:ℝ)+2
  have hd : 0 < D := by unfold D; positivity
  have hlog : 0 < Real.log D := Real.log_pos (by unfold D; linarith [Nat.cast_nonneg (α := ℝ) N])
  have h := bound l ((p + 1) * (N + 2)) (ravel_lattice_even slope N p) (ravel_h_ge N p)
    (slope * Real.log D) hN (hβ.trans hlen) (tsite l n) 0
  let Z := traceNormalization g slope
  let μ := wilsonLaw g l (slope * Real.log D) C.haar
  have m : cellMomentProfile C Z N p n = Z N ^ 2 * cellPair μ (tsite l n) 0 :=
    congrArg Complex.re (cellMoment_pair C Z N p (tsite l n) 0)
  have step : |cellPair μ (tsite l n) 0 - tangentPair μ (tsite l n) 0| ≤
      K / (slope * Real.log D)^3 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h
  have le : Real.log r⁻¹ ≤ Real.log D :=
    Real.log_le_log (by positivity) ((inv_le_iff_one_le_mul₀ r0).mpr addr)
  have low : 0 ≤ Real.log r⁻¹ := Real.log_nonneg (one_le_inv₀ r0 |>.mpr r1)
  change |zoomWeight r * (cellMomentProfile C Z N p n - Z N^2 * tangentPair μ (tsite l n) 0)| ≤ _
  rw [m,← mul_sub,zoomWeight,abs_mul,abs_mul (Z N^2),abs_of_nonneg (sq_nonneg (Z N)),
    abs_of_nonneg (by positivity : 0 ≤ r^8 * (Real.log r⁻¹)^2)]
  have first := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low le 2) (by positivity : 0 ≤ r^8)
  refine (mul_le_mul first (mul_le_mul hZ step (abs_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  unfold D at hlog ⊢
  field_simp

theorem projected_trace_vanishes (hg : g.IsSimple) (hs : 0 < slope)
    (p n : ℕ → ℕ) (r : ℕ → ℝ)
    (addr : ∀ᶠ N : ℕ in atTop, 0 < r N ∧ r N ≤ 1 ∧ 1 ≤ ((N:ℝ)+2)*r N)
    (sc : Tendsto (fun N : ℕ => (((N:ℝ)+2)*r N)^8 / Real.log ((N:ℝ)+2)) atTop (𝓝 0)) :
    Tendsto (fun N => projectedTraceError g slope N (p N) (n N) (r N)) atTop (𝓝 0) := by
  obtain ⟨A,_,hb⟩ := projected_trace_bound hg hs
  have h := sc.const_mul A
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [hb,addr] with N b a
  exact b _ _ _ a.1 a.2.1 a.2.2

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.projected_trace_vanishes
