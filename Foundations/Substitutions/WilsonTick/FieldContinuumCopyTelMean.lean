import Foundations.Substitutions.WilsonTick.FieldContinuumFramedCovariance
import Foundations.Substitutions.WilsonTick.FieldContinuumReferenceRecut

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

theorem frame_shift_measurable (v : Row a n) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (frameShift v H U) := by
  have restrict : Measurable (fun y : ShellInteriorField (H.image (linkShift v)) =>
      (fun x : {x : WilsonFreeHistoryLink N a n // wilsonShellInterior H x} =>
        y ⟨freeShift v x.1,free_shift_interior v H x⟩)) :=
    measurable_pi_lambda _ fun x => measurable_pi_apply _
  have unshift : Measurable (threadUnshift (a := a) (n := n) v) :=
    measurable_pi_lambda _ fun r => measurable_pi_apply (r - v)
  exact unshift.comp (Um.comp restrict)

set_option maxHeartbeats 1600000 in
/-- `RecurrentLoops.copy_tel` in mean on the Wilson law. Copy `v` (the
window `B`) is read in the translated frame, as Pisot reads copy `v`
with the shifted potential. The expected actions of the two copies then
differ by at most the changed addresses between `B` and the translate of
`E`, each paying its incident interactions at full coupling. -/
theorem wilson_copy_tel_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) (N : ℕ)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (E B : Finset (PinnedLink N a n))
    (eTerm : ∀ e : Tile a n, (Fin.last N,e) ∉ E)
    (eH : Disjoint (E.image (linkShift v)) (H.image (linkShift v)))
    (bH : Disjoint B (H.image (linkShift v)))
    (e0 : ∀ e : Tile a n, (0,e) ∉ E.image (linkShift v)) (b0 : ∀ e : Tile a n, (0,e) ∉ B)
    (terminal : ∀ e : Tile a n, (Fin.last N,e) ∉ E.image (linkShift v) ∆ B) :
    |(∫ z, heldFramedMaskAction β (H.image (linkShift v)) (frameShift v H U) B z
        ∂wilsonStationaryPairPathLaw β N) -
      ∫ z, heldFramedMaskAction β H U E z ∂wilsonStationaryPairPathLaw β N| ≤
      24*β*((E.image (linkShift v) ∆ B).card:ℝ)*(pinnedIncidentCapacity a:ℝ) := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let H' := H.image (linkShift v)
  let U' := frameShift v H U
  let E' := E.image (linkShift v)
  have U'm : Measurable U' := frame_shift_measurable v H U Um
  rw [← wilson_held_framed_action_translation_mean hβ v N H U Um E eTerm]
  let C := 24*β*((E' ∆ B).card:ℝ)*(pinnedIncidentCapacity a:ℝ)
  have up (z : PairedHistory N a n) :
      heldFramedMaskAction β H' U' B z ≤ heldFramedMaskAction β H' U' E' z + C :=
    held_framed_signed_recut_le_changed_addresses hn hβ H' E' B U' eH bH e0 b0 terminal z
  have down (z : PairedHistory N a n) :
      heldFramedMaskAction β H' U' E' z ≤ heldFramedMaskAction β H' U' B z + C := by
    have h := held_framed_signed_recut_le_changed_addresses hn hβ H' B E' U' bH eH b0 e0
      (by rw [symmDiff_comm]; exact terminal) z
    rw [symmDiff_comm] at h
    exact h
  have bB := held_framed_mask_action_bm hβ H' U' U'm B
  have eB := held_framed_mask_action_bm hβ H' U' U'm E'
  rw [← integral_sub bB.int eB.int]
  refine (abs_integral_le_integral_abs).trans ?_
  have bound (z : PairedHistory N a n) :
      |heldFramedMaskAction β H' U' B z - heldFramedMaskAction β H' U' E' z| ≤ C :=
    abs_sub_le_iff.mpr ⟨by linarith [up z],by linarith [down z]⟩
  calc (∫ z, |heldFramedMaskAction β H' U' B z - heldFramedMaskAction β H' U' E' z| ∂μ)
      ≤ ∫ _ : PairedHistory N a n, C ∂μ :=
        integral_mono (bB.sub eB).int.abs (integrable_const C) bound
    _ = C := by simp

end

end Foundations.Substitutions.WilsonTick
