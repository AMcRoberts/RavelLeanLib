import Foundations.Substitutions.WilsonTick.RavelClockSeam

/-! # Temporal factors through the equal-time plane -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section

def HasClockFactor (t : WilsonFamily.SeparatedTest 2) : Prop :=
  ∃ f : PairTest, tsupport f ⊆ tsupport t ∧ ∀ x, t x = f x * openClock x

theorem apartTime.factor {t : WilsonFamily.SeparatedTest 2} (ht : apartTime t) :
    HasClockFactor t := by
  refine ⟨dividedTest t _ openClock_cont (openClock_ne ht),?_,?_⟩
  · apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    apply hx
    change t x / openClock x = 0
    rw [image_eq_zero_of_notMem_tsupport h,zero_div]
  · intro x
    change t x = t x / openClock x * openClock x
    by_cases h : x ∈ tsupport t
    · exact (div_mul_cancel₀ _ (openClock_ne ht x h)).symm
    · simp [image_eq_zero_of_notMem_tsupport h]

theorem clock_factor_eighth {t : WilsonFamily.SeparatedTest 2} (u : Points 2 → ℂ)
    (cu : Continuous u) (eq : ∀ x, t x = u x * (clockDistance x : ℂ)^8) :
    HasClockFactor t := by
  let w := fun x => max 2 (clockDistance x / traceRadius)
  have cw : Continuous w := continuous_const.max (clock_continuous.div_const _)
  have mul (x : Points 2) : (w x : ℂ)^8 * openClock x = (clockDistance x : ℂ)^8 := by
    have e : w x * min traceRadius (clockDistance x/2) = clockDistance x := by
      unfold w
      rcases le_total traceRadius (clockDistance x/2) with h|h
      · rw [min_eq_left h,max_eq_right ((le_div_iff₀ radius_pos).mpr (by linarith)),
          div_mul_cancel₀ _ radius_pos.ne']
      · rw [min_eq_right h,max_eq_left ((div_le_iff₀ radius_pos).mpr (by linarith))]
        ring
    rw [openClock,Complex.ofReal_pow,← mul_pow,← Complex.ofReal_mul,e]
  let F := fun x => u x * (w x : ℂ)^8
  have c : Continuous F := cu.mul ((Complex.continuous_ofReal.comp cw).pow _)
  have same (x : Points 2) : t x = F x * openClock x := by
    unfold F
    rw [mul_assoc,mul,eq]
  have sub : tsupport F ⊆ tsupport t := by
    have z : F =ᵐ[volume.restrict (tsupport t)ᶜ] fun _ => 0 := by
      filter_upwards [ae_restrict_of_ae openClock_nonzero_ae,
        ae_restrict_mem (isClosed_tsupport t).measurableSet.compl] with x hx h
      exact (mul_eq_zero.mp ((same x).symm.trans
        (image_eq_zero_of_notMem_tsupport h))).resolve_right hx
    have e := Measure.eqOn_open_of_ae_eq z (isClosed_tsupport t).isOpen_compl
      c.continuousOn continuousOn_const
    apply closure_minimal _ (isClosed_tsupport t)
    intro x hx
    by_contra h
    exact hx (e h)
  exact ⟨⟨⟨F,c⟩,t.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) sub⟩,sub,same⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clock_factor_eighth
