import Foundations.Substitutions.WilsonTick.RavelCloverNativeCloverProduct

/-! # A common per-insertion upper bound on the original Wilson moments -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace Recut
def unitCost (g : GaugeGroup) (slope C : ℝ) (N p : ℕ) :=
  C * |scale g slope N p| / (slope * Real.log ((N:ℝ)+2))

theorem coupling_range (g : GaugeGroup) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p, let β := (ravelWilsonFamily g slope).beta N p;
      2 ≤ β ∧ β ≤ ((ravelLattice g slope N p).val:ℝ) := by
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have top := (Real.tendsto_log_atTop.comp far).const_mul_atTop hs
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have u := (h.comp far).const_mul slope
  rw [mul_zero] at u
  filter_upwards [top.eventually_ge_atTop 2,u.eventually (gt_mem_nhds zero_lt_one)] with N lo hi p
  refine ⟨lo,?_⟩
  change slope * (Real.log ((N:ℝ)+2)/((N:ℝ)+2)) < 1 at hi
  rw [← mul_div_assoc, div_lt_one (by positivity : 0 < (N:ℝ)+2)] at hi
  change slope * Real.log ((N:ℝ)+2) ≤ _
  apply hi.le.trans
  rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
  exact_mod_cast (show N+2 ≤ 2*((p+1)*(N+2)) by
    have : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
    omega)

theorem moment_ceiling (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > 0, ∀ᶠ N in atTop, ∀ p n, ∀ x : Sites g slope N p n, Function.Injective x →
      ‖moment g slope N p x‖ ≤ unitCost g slope C N p ^ n := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨D,dp,all⟩ := Masks.thermal_product W.haar
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨12*D,by positivity,?_⟩
  filter_upwards [coupling_range g hs,env] with N range h p n x hx
  let β := W.beta N p
  have bp : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (range p).1
  let μ := law g slope N p
  let a := |scale g slope N p| / (β/12)
  let Q := fun U : Config g slope N p => ∏ i, |β/12 * (cloverEnergy (x i) U - sliceMean μ)|
  have q : (∫ U, Q U ∂μ) ≤ D^n := all _ _ (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) β (range p).1 (range p).2 n x hx
  have eq (U : Config g slope N p) : ‖field g slope N p x U‖ = a^n * Q U := by
    rw [Real.norm_eq_abs,field,Finset.abs_prod]
    have d (i) : |scale g slope N p * (cloverEnergy (x i) U - sliceMean μ)| =
        a * |β/12 * (cloverEnergy (x i) U - sliceMean μ)| := by
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < β/12)]
      unfold a
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    change (∏ i, |scale g slope N p * (cloverEnergy (x i) U - sliceMean μ)|) = _
    simp only [d,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Q]
  rw [field_integral h.2.2.1,Complex.norm_real]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [eq,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left q (by unfold a; positivity : 0 ≤ a^n)).trans_eq ?_
  rw [← mul_pow]
  apply congrArg (· ^ n)
  change |scale g slope N p| / (β/12) * D = 12*D*|scale g slope N p|/β
  field_simp

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.moment_ceiling
