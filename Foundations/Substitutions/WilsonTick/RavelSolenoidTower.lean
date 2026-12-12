import Foundations.Substitutions.WilsonTick.RavelSolenoidOS
import Foundations.Substitutions.WilsonTick.RavelOSTower

/-!
# The dyadic-time tower of the Wilson continuum OS systems

Consecutive levels of the infinite-volume Wilson solenoid are linked by `zStepDown`: it pushes
`ρ (m+1)` to `ρ m`, commutes with the reflection, keeps positive-time locality, and two fine unit
steps are one coarse unit step. So (`RavelOSTower`) the OS spaces nest isometrically and the transfer
operators satisfy `T_{m+1}² = T_m` on the embedded vectors: a dyadic-time contraction semigroup.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology

noncomputable section

variable {g : GaugeGroup}

theorem zReflS_two (z : ZSite) : zReflS (2 • z) = 2 • zReflS z := by
  funext i
  by_cases hi : i = timeAxis
  · subst hi; simp [zReflS]
  · simp [zReflS, hi]

theorem zReflS_add_single (w : ZSite) {a : Axis} (ha : a ≠ timeAxis) :
    zReflS (w + Pi.single a 1) = zReflS w + Pi.single a 1 := by
  funext i
  by_cases hi : i = timeAxis
  · subst hi; simp [zReflS, Pi.single_apply, Ne.symm ha]
  · by_cases hia : i = a
    · subst hia; simp [zReflS, hi]
    · simp [zReflS, hi, Pi.single_apply, hia]

theorem zReflS_add_eT (w : ZSite) : zReflS (w + eTZ) = zReflS w - eTZ := by
  funext i
  by_cases hi : i = timeAxis
  · subst hi; simp [zReflS]; ring
  · simp [zReflS, hi, Pi.single_apply]

theorem zStepDown_zReflConf (V : ZConf g) : zStepDown (zReflConf V) = zReflConf (zStepDown V) := by
  funext ⟨z, a⟩
  by_cases ha : a = timeAxis
  · subst ha
    simp only [zStepDown, zReflConf, zReflLink, orientAxis, if_true]
    rw [show (Pi.single timeAxis 1 : ZSite) = eTZ from rfl, zReflS_add_eT, zReflS_two,
      smul_sub, two_smul, mul_inv_rev]
    congr 2 <;> abel_nf
  · simp only [zStepDown, zReflConf, zReflLink, orientAxis, ha, if_false]
    rw [zReflS_add_single _ ha, zReflS_two]

theorem zStepDown_shift_two (V : ZConf g) :
    zStepDown (zShift eTZ (zShift eTZ V)) = zShift eTZ (zStepDown V) := by
  funext ⟨z, a⟩
  simp only [zStepDown, zShift, smul_add, two_smul]
  congr 2 <;> abel_nf

theorem zLocal_comp_zStepDown {G : ZConf g → ℂ} (hG : ZLocal G) : ZLocal (G ∘ zStepDown) := by
  obtain ⟨S, hS, hGS⟩ := hG
  refine ⟨S.image (fun e => (2 • e.1, e.2)) ∪ S.image (fun e => (2 • e.1 + Pi.single e.2 1, e.2)),
    fun e he => ?_, fun V W hVW => ?_⟩
  · rcases Finset.mem_union.mp he with h | h
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h
      have := hS e' he'
      unfold zPos at this ⊢
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; omega
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h
      have := hS e' he'
      unfold zPos at this ⊢
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.single_apply,
        Pi.mul_apply, Pi.ofNat_apply]
      split_ifs <;> omega
  · simp only [Function.comp_apply]
    refine hGS _ _ fun e he => ?_
    simp only [zStepDown]
    rw [hVW _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
      hVW _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))]

/-- **Consecutive continuum levels are linked.** -/
def solenoidLink {L₀ : ℕ → ℕ+} {h₀ : ℕ → ℕ}
    (hL₀ : ∀ p, (L₀ p : ℕ) = 2 * h₀ p) (hgrow : Tendsto h₀ atTop atTop)
    (ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (L₀ p) m)))
    (hpos : ∀ p m (G : Configuration g (dyadicLen (L₀ p) m) → ℂ), Continuous G →
      PZLocal (dyadicHalf (h₀ p) m) G →
      0 ≤ (∫ U, G U * starRingEnd ℂ (G (reflConf U)) ∂(ν p m).toMeasure).re)
    (hrefl : ∀ p m, (ν p m).toMeasure.map reflConf = ν p m)
    (hshift : ∀ p m (y : Site (dyadicLen (L₀ p) m)), (ν p m).toMeasure.map (shiftConf (g := g) y) = ν p m)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {ρ : ℕ → ProbabilityMeasure (ZConf g)}
    (hlim : ∀ m, Tendsto (fun k => zMeasure ν (ψ k) m) atTop (𝓝 (ρ m)))
    (hρcons : ∀ m, (ρ (m + 1)).map zStepDown_continuous.measurable.aemeasurable = ρ m) (m : ℕ) :
    OSLink (infiniteOS hL₀ hgrow ν hpos hrefl hshift hψ hlim m)
      (infiniteOS hL₀ hgrow ν hpos hrefl hshift hψ hlim (m + 1)) where
  c := zStepDown
  c_cont := zStepDown_continuous
  push := by
    show (ρ (m + 1)).toMeasure.map zStepDown = (ρ m).toMeasure
    rw [← ProbabilityMeasure.toMeasure_map _ zStepDown_continuous.measurable.aemeasurable, hρcons]
  refl := zStepDown_zReflConf
  pos G hG := zLocal_comp_zStepDown hG
  step := zStepDown_shift_two

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.solenoidLink
