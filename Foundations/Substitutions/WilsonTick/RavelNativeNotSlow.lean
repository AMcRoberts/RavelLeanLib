import Foundations.Substitutions.WilsonTick.RavelTraceResidual

/-! # A quantitative witness outside the slow span -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {s : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem dyadic_lower (hg : g.IsSimple) (hs : 0 < s) :
    ∃ c > 0, ∀ᶠ M : ℕ in atTop, ∀ L : ℕ+,
      c ≤ dyadicZ g s M^2 * sliceF (fineLaw haar L s M) 4 := by
  obtain ⟨b,bp,base⟩ := uniform_four haar hg
  obtain ⟨K,kp,h⟩ := envelope_control hg hs
  have mesh := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have rise : Tendsto (levelCoupling s) atTop atTop :=
    (Real.tendsto_log_atTop.comp mesh).const_mul_atTop hs
  have small : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ratio : Tendsto (fun M => levelCoupling s M / (2:ℝ)^M) atTop (𝓝 0) := by
    simpa only [levelCoupling,mul_div_assoc,mul_zero,Function.comp_apply] using (small.comp mesh).const_mul s
  have t : Tendsto (fun M : ℕ => 2^M-2 : ℕ → ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually_ge_atTop
      (k+2)] with i hi
    omega
  refine ⟨b/(4*K),by positivity,?_⟩
  filter_upwards [t.eventually h,rise.eventually base,ratio.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop (3:ℕ)] with M hM h4 hratio deep L
  have le : 8 ≤ (2:ℕ)^M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) deep
  have len : (dyadicLen L M).val = 2 * (dyadicLen L (M-1)).val := by
    have e := dyadicLen_succ L (M-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ M)] at e
  have size : 2^M ≤ (dyadicLen L M).val := le_mul_of_one_le_right (Nat.zero_le _) L.pos
  have fit : levelCoupling s M ≤ ((dyadicLen L M).val:ℝ) :=
    ((div_le_one (by positivity : (0:ℝ)<2^M)).mp hratio.le).trans (by exact_mod_cast size)
  let X := sliceF (fineLaw haar L s M) 4
  have x : b ≤ levelCoupling s M^2 * X := h4 _ _ len (by omega) fit
  have pos := pos_of_mul_pos_right (bp.trans_le x) (sq_nonneg _)
  have z : (levelCoupling s M/2)^2 ≤ K * dyadicZ g s M ^ 2 := by
    have e : ((2^M-2:ℕ):ℝ)+2 = (2:ℝ)^M := by
      rw [Nat.cast_sub (by omega : 2 ≤ (2:ℕ)^M),Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel]
    unfold levelCoupling
    rw [← e]
    exact hM.2.2.2
  rw [div_le_iff₀ (by positivity)]
  change b ≤ dyadicZ g s M^2 * X * (4*K)
  linarith [mul_le_mul_of_nonneg_right z pos.le]

theorem residual_not_slow (hg : g.IsSimple) (hs : 0 < s) :
    ∃ c > 0, ∀ L : ℕ+, (∀ j, 1 < (dyadicLen L j).val) →
      ∀ S : ContactSplit (gaugeCore g), ∀ m, ∀ᶠ M : ℕ in atTop,
        c ≤ residualPair haar S L s (fun _ => 4) m M := by
  obtain ⟨c,hc,a⟩ := dyadic_lower haar hg hs
  refine ⟨c/2,half_pos hc,fun L len S m => ?_⟩
  have slow := ordered_slow haar S hg hs len (fun _ => 4) m
  filter_upwards [a,slow.eventually (gt_mem_nhds (half_pos hc))] with M hi hm
  rw [residual_exact]
  linarith [hi L]

/-- Subtracting the moving part of the coarse face preserves the limit at
any sequence of time indices. This does not exchange the mesh and UV limits. -/
theorem residual_limit_iff (hg : g.IsSimple) (hs : 0 < s) (len : ∀ j, 1 < (dyadicLen L j).val)
    (S : ContactSplit (gaugeCore g)) (m : ℕ) (t : ℕ → ℕ) (r : ℝ) :
    Tendsto (residualPair haar S L s t m) atTop (𝓝 r) ↔
      Tendsto (fun M => dyadicZ g s M^2 * sliceF (fineLaw haar L s M) (t M)) atTop (𝓝 r) := by
  have slow := ordered_slow haar S hg hs len t m
  constructor
  · intro a
    have b := a.add slow
    rw [add_zero] at b
    refine b.congr fun M => ?_
    rw [residual_exact]
    exact sub_add_cancel _ _
  · intro a
    have b := a.sub slow
    rw [sub_zero] at b
    exact b.congr fun M => (residual_exact haar S L s t m M).symm

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.residual_not_slow
#print axioms Foundations.Substitutions.WilsonTick.residual_limit_iff
