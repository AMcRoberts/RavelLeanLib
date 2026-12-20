import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVMatched

/-! # A quantitative physical comparison with the actual continuum two-point reading -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

theorem physical_cut (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (left : Regular g slope N p) (i₁ : Integrable (critical (atTime g slope N p)) timeLaw)
    (sm : s ∈ Ioc (0:ℝ) traceRadius) {d : ℝ} (dp : 0 < d) (fit : s+s*d ≤ traceRadius)
    (wide : 8 ≤ s*((N:ℝ)+2)) :
    |zoomWeight s * (atTime g slope N p s - G s)| ≤
      1024*d + 2048*(s*((N:ℝ)+2))⁻¹ +
      (Real.log s⁻¹)^2 * errorMass (atTime g slope N p) G / d := by
  obtain ⟨z,intg,lim⟩ := critical_convergence hg hs L
  have fine := L.meshMono.tendsto_atTop.comp nested_mesh
  have e := ((fixed L sm.1 (sm.2.trans_lt radius_lt)).const_sub
    (atTime g slope N p s) |>.const_mul (zoomWeight s)).abs
  have b := (((lim.const_add (errorMass (atTime g slope N p) G)).const_mul
    ((Real.log s⁻¹)^2)).div_const d).const_add (1024*d+2048*(s*((N:ℝ)+2))⁻¹)
  rw [add_zero] at b
  apply le_of_tendsto_of_tendsto e b
  filter_upwards [intg,fine.eventually (regular_grid hg hs),fine.eventually_ge_atTop N]
    with a i₂ reg le
  refine (matched_cut hs left (reg (o a.1)) le i₁ i₂ sm dp fit wide).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (error_triangle i₁ i₂ z) (sq_nonneg _)) dp.le)

/-- One admission price for the lattice tick and the total unmatched critical mass. -/
def toll (D e : ℝ) := D⁻¹ + Real.sqrt e

theorem physical_rate (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (left : Regular g slope N p) (i₁ : Integrable (critical (atTime g slope N p)) timeLaw)
    (sp : 0 < s) (sm : 2*s ≤ traceRadius) (wide : 8 ≤ s*((N:ℝ)+2)) :
    |zoomWeight s * (atTime g slope N p s - G s)| ≤
      3073*toll (resolution N s)
        ((Real.log s⁻¹)^2*errorMass (atTime g slope N p) G) := by
  let E := (Real.log s⁻¹)^2*errorMass (atTime g slope N p) G
  let D := resolution N s
  have ep : 0 ≤ E := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  have rp : 0 < D := by unfold D resolution; positivity
  let d := toll D E
  have dp : 0 < d := by unfold d toll; positivity
  have mem : s ∈ Ioc (0:ℝ) traceRadius := ⟨sp,by linarith⟩
  change |zoomWeight s * (atTime g slope N p s - G s)| ≤ 3073*d
  by_cases h : d ≤ 1
  · have fit : s+s*d ≤ traceRadius := by nlinarith
    apply (physical_cut hg hs L left i₁ mem dp fit wide).trans
    have b : E/d ≤ d := by
      rw [div_le_iff₀ dp,← sq]
      exact (Real.sq_sqrt ep).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left (inv_pos.mpr rp).le) 2)
    have a : D⁻¹ ≤ d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    change 1024*d+2048*D⁻¹+E/d ≤ _
    linarith only [b,a,dp]
  have k : 1 ≤ oddScale s N := by apply Nat.le_floor; push_cast; linarith
  have x := left.2.1 s mem
  rw [resolved g slope N p k] at x
  have y := limit_cap L sp mem.2 hg hs
  have yn := mul_nonneg (zoomWeight_pos sp (mem.2.trans_lt radius_lt)).le
    (limit_order L hs sp le_rfl).1
  rw [mul_sub]
  change zoomWeight s * atTime g slope N p s ∈ Icc 0 1 at x
  exact abs_le.mpr ⟨by linarith [x.1],by linarith [x.2]⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.physical_rate
