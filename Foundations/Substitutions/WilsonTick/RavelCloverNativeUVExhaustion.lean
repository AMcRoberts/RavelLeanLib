import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPhysicalCut

/-! # An expanding interval of simultaneous physical and Wilson agreement -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

def margin (N : ℕ) (E : ℝ) :=
  (Real.sqrt ((N:ℝ)+2))⁻¹ + Real.sqrt (Real.sqrt E)

def edge (N : ℕ) (E : ℝ) :=
  max (Real.sqrt ((N:ℝ)+2))⁻¹ (Real.exp (-(margin N E)⁻¹))

theorem edge_control (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (left : Regular g slope N p) (i₁ : Integrable (critical (atTime g slope N p)) timeLaw)
    (large : 64 ≤ (N:ℝ)+2) :
    let E := errorMass (atTime g slope N p) G
    ∀ s ∈ Icc (edge N E) (traceRadius/2),
      |zoomWeight s * (atTime g slope N p s - G s)| ≤ 6146 * margin N E := by
  intro E s sm
  let D := (N:ℝ)+2
  let J := Real.sqrt D
  let a := margin N E
  have dp : 0 < D := by unfold D; positivity
  have jp : 0 < J := Real.sqrt_pos.mpr dp
  have ap : 0 < a := by unfold a margin; positivity
  have hi : 8 ≤ J := (Real.le_sqrt (by norm_num) dp.le).mpr (by norm_num; exact large)
  obtain ⟨l,r⟩ := max_le_iff.mp sm.1
  have sp := (inv_pos.mpr jp).trans_le l
  have wide : J ≤ s*D := by
    calc
      J = J⁻¹ * D := by
        rw [inv_mul_eq_div,eq_div_iff jp.ne',← sq]
        exact Real.sq_sqrt dp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right l dp.le
  have fit : 2*s ≤ traceRadius := by linarith [sm.2]
  apply (physical_rate hg hs L left i₁ sp fit (hi.trans wide)).trans
  have small : s < 1 := by linarith [radius_lt]
  have lp := Real.log_pos (one_lt_inv_iff₀.mpr ⟨sp,small⟩)
  have log : Real.log s⁻¹ ≤ a⁻¹ := by
    rw [Real.log_inv,neg_le]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) r
  have ep : 0 ≤ E := integral_nonneg fun _ => abs_nonneg _
  have lt : Real.sqrt (Real.sqrt E) ≤ a := le_add_of_nonneg_left (inv_pos.mpr jp).le
  have b : Real.sqrt E ≤ a^2 := (Real.sq_sqrt (Real.sqrt_nonneg E)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) lt 2)
  have rate : Real.sqrt ((Real.log s⁻¹)^2 * E) ≤ a := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq lp.le]
    apply (mul_le_mul log b (Real.sqrt_nonneg _) (inv_pos.mpr ap).le).trans
    rw [sq,inv_mul_cancel_left₀ ap.ne']
  have k : (s*D)⁻¹ ≤ a := (inv_anti₀ jp wide).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  change 3073*((s*D)⁻¹+Real.sqrt ((Real.log s⁻¹)^2 * E)) ≤ 6146*a
  linarith only [k,rate]

theorem physical_exhaustion (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    ∃ a b : ℕ × ℕ → ℝ, Tendsto a nested (𝓝 0) ∧ Tendsto b nested (𝓝 0) ∧
      ∀ᶠ z in nested, 0 < a z ∧ ∀ s ∈ Icc (a z) (traceRadius/2),
        |zoomWeight s * (sample g slope m o z s - G s)| ≤ b z := by
  obtain ⟨_,intg,lim⟩ := critical_convergence hg hs L
  let E := fun z => errorMass (sample g slope m o z) G
  have fine := L.meshMono.tendsto_atTop.comp nested_mesh
  have far : Tendsto (fun z : ℕ × ℕ => (m z.2:ℝ)+2) nested atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp fine)
  have tick := (Real.tendsto_sqrt_atTop.comp far).inv_tendsto_atTop
  have h : Tendsto (fun z => margin (m z.2) (E z)) nested (𝓝 0) := by
    have w := tick.add lim.sqrt.sqrt
    rw [Real.sqrt_zero,Real.sqrt_zero,add_zero] at w
    exact w
  have hp : Tendsto (fun z => margin (m z.2) (E z)) nested (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun z => by
      change 0 < margin _ _
      unfold margin
      positivity⟩
  have v := Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
    (by simpa using (tendsto_inv_nhdsGT_zero.comp hp)))
  refine ⟨fun z => edge (m z.2) (E z),fun z => 6146*margin (m z.2) (E z),?_,?_,?_⟩
  · have w := tick.max v
    rw [max_self] at w
    exact w
  · simpa only [mul_zero] using h.const_mul 6146
  filter_upwards [fine.eventually (regular_grid hg hs),intg,far.eventually_ge_atTop 64]
    with z reg i big
  exact ⟨(Real.exp_pos _).trans_le (le_max_right _ _),edge_control hg hs L (reg _) i big⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.physical_exhaustion
