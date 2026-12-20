import Foundations.Substitutions.WilsonTick.RavelSliceConvexity
import Foundations.Substitutions.WilsonTick.RavelTraceThermalBounds

/-! # Strict and quantitative propagation of the original Wilson trace signal -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup}

/-- One coupling threshold suffices for all periods and all separations
with disjoint time interiors. -/
theorem slice_signal (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 3 ≤ h → β ≤ (l.val:ℝ) →
      let C := sliceF (wilsonLaw g l β haar)
      ∀ n : ℕ, 2 ≤ n → n+2 ≤ l.val →
        0 < C n ∧ C 2 * (C 3 / C 2)^(n-2) ≤ C n := by
  obtain ⟨u,hu⟩ := positive_price (gaugeCore g) (gaugeCore_simple hg)
  have hp : 0 < holonomyEnergy (g := g) u := hu
  obtain ⟨D,_,h⟩ := wilson_slice_moments g haar
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_gt_atTop (21600 * Real.exp D / holonomyEnergy (g := g) u)] with β hb hlower
  intro l m hl hm hL C n hn fit
  let μ := wilsonLaw g l β haar
  have bp : 0 < β := by linarith
  have small : 75 * sliceMean μ < holonomyEnergy (g := g) u := by
    have a := h l m hl (by omega) β hb hL 0 1
    simp only [pow_one,integral_const_mul,Nat.factorial_one,Nat.cast_one,one_mul] at a
    change β / 2 * sliceMean μ ≤ _ at a
    apply lt_of_mul_lt_mul_left _ bp.le
    linarith [(div_lt_iff₀ hp).mp hlower]
  have p := strict_slice_three haar hl hm bp u small
  exact strict_slice_propagate haar hl (by omega) bp.le hm p hn fit

/-- Actual logarithmic schedule. The mesh threshold is independent of the
physical period, the separation index and the field normalization. -/
theorem ravel_trace_strict (hg : g.IsSimple) {slope : ℝ} (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      let C := ravelTwoPoint g slope N p
      ∀ n, 2 ≤ n → n+2 ≤ (ravelLattice g slope N p).val →
        0 < C n ∧ C 2 * (C 3 / C 2)^(n-2) ≤ C n := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have hmesh : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hcoupling : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hmesh).const_mul_atTop hs
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratio : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2) / ((N : ℝ) + 2))
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero,Function.comp_apply] using (hsmall.comp hmesh).const_mul slope
  filter_upwards [hcoupling.eventually (slice_signal hg W.haar),
    hratio.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℕ)] with N h hr hn
  intro p
  have hl : (ravelLattice g slope N p).val = 2 * ((p+1)*(N+2)) :=
    ravel_lattice_even slope N p
  have le : (N:ℝ)+2 ≤ ((ravelLattice g slope N p).val:ℝ) := by
    exact_mod_cast (show N+2 ≤ (ravelLattice g slope N p).val by rw [hl]; nlinarith)
  exact h _ _ hl (by nlinarith) (((div_le_one (by positivity)).mp hr.le).trans le)

theorem renormalized_trace_strict (hg : g.IsSimple) {slope : ℝ} (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, ∀ p n, 2 ≤ n → n+2 ≤ (ravelLattice g slope N p).val →
      ∀ Z : ℕ → ℝ, Z N ≠ 0 →
        0 < ((ravelTraceWilsonFamily g slope Z).finiteMoment N p
          (fun _ : Fin 2 => RavelTraceToken.trace 1)
          ![(0 : Site (ravelLattice g slope N p)),tsite (ravelLattice g slope N p) n]).re := by
  filter_upwards [ravel_trace_strict hg hs] with N h p n hn fit Z hz
  rw [ravelTraceWilsonFamily_two_point,Complex.ofReal_re]
  exact mul_pos (sq_pos_of_ne_zero hz) (h p n hn fit).1

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_strict
#print axioms Foundations.Substitutions.WilsonTick.renormalized_trace_strict
