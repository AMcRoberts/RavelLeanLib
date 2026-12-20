import Foundations.Substitutions.WilsonTick.RavelLiveFace

/-! # Uniform full-resolution signal and separation from ordered reads -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {s : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem dyadic_live_face (hg : g.IsSimple) (hs : 0 < s) :
    ∃ c > 0, ∀ᶠ M : ℕ in atTop, ∀ L : ℕ+,
    ∃ (x : Site (dyadicLen L M)) (d : Directions),
      (x = 0 ∨ (d.val.2 = timeAxis ∧ x = 0-eT (dyadicLen L M))) ∧
      ∀ S : ContactSplit (gaugeCore g),
        c ≤ dyadicZ g s M^2 * liveFaceRead (fineLaw haar L s M) 4 x d S := by
  obtain ⟨b,bp,lower⟩ := dyadic_lower haar hg hs
  refine ⟨b/12,by positivity,?_⟩
  have mesh := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have rise : Tendsto (levelCoupling s) atTop atTop :=
    (Real.tendsto_log_atTop.comp mesh).const_mul_atTop hs
  have small : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ratio : Tendsto (fun M => levelCoupling s M / (2:ℝ)^M) atTop (𝓝 0) := by
    simpa only [levelCoupling,mul_div_assoc,mul_zero,Function.comp_apply] using (small.comp mesh).const_mul s
  filter_upwards [lower,rise.eventually (liveFace_uniform haar hg),
    ratio.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (3:ℕ)]
    with M low h4 hratio deep L
  have le : 8 ≤ (2:ℕ)^M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) deep
  have len : (dyadicLen L M).val = 2 * (dyadicLen L (M-1)).val := by
    have e := dyadicLen_succ L (M-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ M)] at e
  have size : 2^M ≤ (dyadicLen L M).val := le_mul_of_one_le_right (Nat.zero_le _) L.pos
  have fit : levelCoupling s M ≤ ((dyadicLen L M).val:ℝ) :=
    ((div_le_one (by positivity : (0:ℝ)<2^M)).mp hratio.le).trans (by exact_mod_cast size)
  obtain ⟨x,d,hx,h⟩ := h4 _ _ len (by omega) fit
  refine ⟨x,d,hx,fun S => ?_⟩
  have a : sliceF (fineLaw haar L s M) 4 / 12 ≤ liveFaceRead (fineLaw haar L s M) 4 x d S := h S
  linarith [low L,mul_le_mul_of_nonneg_left a (sq_nonneg (dyadicZ g s M))]

/-- No bounded absolute weight of ordered base-face reads at fractionally
separated levels carries the full moving signal. Time indices and weights
are chosen after the fine face. The witness is independent of the split. -/
theorem face_separation (hg : g.IsSimple) (hs : 0 < s) :
    ∃ c > 0, ∀ L : ℕ+, (∀ j, 1 < (dyadicLen L j).val) →
    ∀ S : ContactSplit (gaugeCore g), ∀ δ B : ℝ, 0 < δ → 0 < B →
    ∀ᶠ M : ℕ in atTop, ∃ (x : Site (dyadicLen L M)) (d : Directions),
      (x = 0 ∨ (d.val.2 = timeAxis ∧ x = 0-eT (dyadicLen L M))) ∧
      ∀ (n : ℕ) (w : Fin n → ℝ) (t m : Fin n → ℕ),
        (∑ i, |w i|) ≤ B → (∀ i, (m i:ℝ) ≤ (1-δ)*M) →
        c ≤ dyadicZ g s M^2 * liveFaceRead (fineLaw haar L s M) 4 x d S -
          ∑ i, w i * carrierPair haar S L s (t i) (m i) M := by
  obtain ⟨a,ha,signal⟩ := dyadic_live_face haar hg hs
  refine ⟨a/2,half_pos ha,fun L len S δ B hd hb => ?_⟩
  let ε := (a/2)/B
  have he : 0 < ε := div_pos (half_pos ha) hb
  filter_upwards [signal,fractional_loss haar S hg hs len hd he] with M hit slow
  obtain ⟨x,d,loc,high⟩ := hit L
  refine ⟨x,d,loc,fun n w t m hw hm => ?_⟩
  have small : (∑ i, w i * carrierPair haar S L s (t i) (m i) M) ≤ a/2 := by
    calc
      _ ≤ ∑ i, |w i| * ε := by
        apply Finset.sum_le_sum
        intro i _
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (slow _ _ (hm i)).le (abs_nonneg _)
      _ = (∑ i, |w i|) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ B * ε := mul_le_mul_of_nonneg_right hw he.le
      _ = a/2 := mul_div_cancel₀ _ hb.ne'
  linarith [high S]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.dyadic_live_face
#print axioms Foundations.Substitutions.WilsonTick.face_separation
