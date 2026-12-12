import Foundations.Substitutions.WilsonTick.FieldContinuumSpatialStationarity
import Foundations.Substitutions.WilsonTick.FieldContinuumActionCovariance

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

theorem pair_shift_eq_translation (v : Row a n) (x : WilsonSlicePair a n) :
    pairShift v x = pairTranslation v x := by
  refine Prod.ext ?_ ?_ <;> funext e
  · change x.1 (tileShift v e) = leafTranslation v x.1 e
    rw [leaf_translation_apply]; rfl
  · change x.2 (tileShift v e) = leafTranslation v x.2 e
    rw [leaf_translation_apply]; rfl

/-- Translating the cut does not change the expected complete contour
action on the original stationary Wilson law. Every interaction,
including every exterior face, is retained. -/
theorem wilson_contour_action_translation_mean {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) (N : ℕ)
    (R : Finset (PinnedLink N a n)) (term : ∀ e : Tile a n, (Fin.last N,e) ∉ R) :
    (∫ w, pinnedContourLogAction β w.1 w.2 (R.image (linkShift v)) ∂wilsonStationaryPairPathLaw β N) =
      ∫ w, pinnedContourLogAction β w.1 w.2 R ∂wilsonStationaryPairPathLaw β N := by
  let F := fun w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n) => pinnedContourLogAction β w.1 w.2 R
  have Fc : Continuous F := pinned_contour_joint_log_action_continuous hβ R
  have Fb : BM F := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image Fc.abs).bddAbove
    exact ⟨Fc.measurable,C,fun w => hC ⟨w,Set.mem_univ _,rfl⟩⟩
  have pointwise (w : WilsonSlicePair a n × (Fin N → WilsonSlicePair a n)) :
      pinnedContourLogAction β w.1 w.2 (R.image (linkShift v)) =
        F (pairTranslation v w.1, fun i => pairTranslation v (w.2 i)) := by
    rw [← pinned_contour_log_action_shift β v w.1 w.2 R term]
    simp only [F,pair_shift_eq_translation]
  simp_rw [pointwise]
  exact wilson_stationary_pair_path_translation hβ v N Fb

end

end Foundations.Substitutions.WilsonTick
