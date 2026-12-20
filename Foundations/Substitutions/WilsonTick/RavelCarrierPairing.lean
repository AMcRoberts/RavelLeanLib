import Foundations.Substitutions.WilsonTick.RavelNativeSlowSpan

/-! # Fine trace paired with the complete continuous part of an ordered face -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {L l : ℕ+} {m M : ℕ} {s : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem symE_off_axis (x y : Site l) (hx : x 0 = 0) (hy : 0 < (y 0).val)
    (v : g.image) (U : Configuration g l) :
    symE x (editLink (axisLink y) v U) = symE x U := by
  have same (z : Site l) (hz : z 0 = 0) (d : Directions) :
      plaqEnergy z d (editLink (axisLink y) v U) = plaqEnergy z d U := by
    apply plaqEnergy_depends_on_links (z,d)
    intro e he
    apply Function.update_of_ne
    intro eq
    have mem : (z,d) ∈ incidentFaces (axisLink y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ he⟩
    have zero : y 0 = 0 := (incident_axis _ _ mem).trans hz
    simp [zero] at hy
  have ht : (x-eT l) 0 = 0 := by simp [eT,hx,timeAxis]
  simp only [symE,temporalE,spatialE,same _ hx,same _ ht]

theorem symE_bounded (x : Site l) (U : Configuration g l) : symE x U ≤ 24 := by
  have sp : spatialE x U ≤ 12 := by
    apply le_trans (b := ∑ _ : Directions, (2:ℝ))
    · apply Finset.sum_le_sum
      intro d _
      split_ifs <;> first | exact plaqEnergy_le_two _ _ _ | norm_num
    · rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide]
      norm_num
  have tm (z : Site l) : temporalE z U ≤ 12 := by
    apply le_trans (b := ∑ _ : Directions, (2:ℝ))
    · apply Finset.sum_le_sum
      intro d _
      split_ifs <;> first | exact plaqEnergy_le_two _ _ _ | norm_num
    · rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide]
      norm_num
  unfold symE
  linarith [tm x,tm (x-eT l)]

def dyadicZ (g : GaugeGroup) (s : ℝ) (M : ℕ) :=
  traceNormalization g s (2^M-2)

theorem dyadicZ_budget (hg : g.IsSimple) (hs : 0 < s) :
    ∀ᶠ M : ℕ in atTop, dyadicZ g s M ^ 2 ≤ ((2:ℝ)^M)^9 := by
  have t : Tendsto (fun M : ℕ => 2^M-2 : ℕ → ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually_ge_atTop
      (b+2)] with i hi
    omega
  filter_upwards [t.eventually (normalization_budget hg hs),eventually_ge_atTop (1:ℕ)] with M h hm
  have d : 2 ≤ (2:ℕ)^M := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have e : ((2^M-2:ℕ):ℝ)+2 = (2:ℝ)^M := by
    rw [Nat.cast_sub d,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel]
  change dyadicZ g s M ^ 2 ≤ (((2^M-2:ℕ):ℝ)+2)^9 at h
  rwa [e] at h

def fineTrace (g : GaugeGroup) (L : ℕ+) (s : ℝ) (haar : Measure g.image)
    (t : ℕ → ℕ) (M : ℕ) (U : Configuration g (dyadicLen L M)) :=
  (dyadicZ g s M)^2 * (symE (tsite (dyadicLen L M) (t M)) U - sliceMean (fineLaw haar L s M))

def nativeFineRead (hg : g.IsSimple) (hs : 0 < s) (L : ℕ+) (t : ℕ → ℕ) : FineRead haar L s where
  value := fineTrace g L s haar t
  cont _ := ((symE_continuous _).sub continuous_const).const_mul _
  fixed M x hx u U := by
    unfold fineTrace
    rw [symE_off_axis _ _ (by simp [tsite,timeAxis]) hx]
  budget := by
    refine ⟨(24:ℝ)^2,by positivity,?_⟩
    filter_upwards [dyadicZ_budget hg hs] with M b
    let μ := fineLaw haar L s M
    have mean : sliceMean μ ≤ 24 := by
      have q := integral_mono (μ := μ) (wilsonRealInt (symE_continuous 0))
        (integrable_const (24:ℝ)) (symE_bounded _)
      simpa [sliceMean] using q
    have mn : 0 ≤ sliceMean μ := integral_nonneg fun U => symE_nonnegative _ _
    have pt (U : Configuration g (dyadicLen L M)) :
        fineTrace g L s haar t M U ^ 2 ≤ ((2:ℝ)^M)^18 * 24^2 := by
      let x := tsite (dyadicLen L M) (t M)
      have h : |symE x U - sliceMean μ| ≤ 24 :=
        abs_le.mpr ⟨by linarith [symE_nonnegative x U],by linarith [symE_bounded x U]⟩
      rw [fineTrace,mul_pow,show (18:ℕ) = 9*2 by decide,pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) b 2) (sq_le_sq.mpr (by simpa using h))
        (sq_nonneg _) (by positivity)
    have q := integral_mono_of_nonneg (μ := μ) (Eventually.of_forall fun U =>
      sq_nonneg (fineTrace g L s haar t M U)) (integrable_const _) (Eventually.of_forall pt)
    simpa using q

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.nativeFineRead
