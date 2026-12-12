import Foundations.Substitutions.WilsonTick.FieldContinuumTranslationMean

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Translate a whole paired history, both sheets, every slice. -/
def historyShift (v : Row a n) (z : PairedHistory N a n) : PairedHistory N a n :=
  (pairShift v z.1,fun i => pairShift v (z.2 i))

def freeShift (v : Row a n) (x : WilsonFreeHistoryLink N a n) : WilsonFreeHistoryLink N a n :=
  (x.1,tileShift v x.2)

/-- The thread translated back: it reads the original thread at `r - v`. -/
def threadUnshift (v : Row a n) (u : Thread SUtwo a n) : Thread SUtwo a n := fun r => u (r - v)

theorem free_shift_interior (v : Row a n) (H : Finset (PinnedLink N a n))
    (x : {x : WilsonFreeHistoryLink N a n // wilsonShellInterior H x}) :
    wilsonShellInterior (H.image (linkShift v)) (freeShift v x.1) := by
  classical
  change ((x.1.1.succ,tileShift v x.1.2) : PinnedLink N a n) ∈ H.image (linkShift v)
  exact Finset.mem_image_of_mem (linkShift v) x.2

/-- The frame selector carried to the translated held set. -/
def frameShift (v : Row a n) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) :
    ShellInteriorField (H.image (linkShift v)) → Thread SUtwo a n :=
  fun y => threadUnshift v (U (fun x => y ⟨freeShift v x.1,free_shift_interior v H x⟩))

theorem interior_field_shift (v : Row a n) (H : Finset (PinnedLink N a n)) (z : PairedHistory N a n) :
    ((joinStationaryShell H).symm (historyShift v z)).1 =
      fun x => ((joinStationaryShell (H.image (linkShift v))).symm z).1
        ⟨freeShift v x.1,free_shift_interior v H x⟩ := rfl

theorem repaint_history_shift (v : Row a n) (u : Thread SUtwo a n) (z : PairedHistory N a n) :
    repaintPairedHistory u⁻¹ (historyShift v z) =
      historyShift v (repaintPairedHistory (threadUnshift v u)⁻¹ z) := by
  have leaf (X : Leaf SUtwo a n) :
      repaint a (fun e => X (tileShift v e)) u⁻¹ =
        fun e => repaint a X (threadUnshift v u)⁻¹ (tileShift v e) := by
    funext e
    simp only [repaint,threadUnshift,tileShift,Pi.inv_apply,← forward_shift,add_sub_cancel_right]
  refine Prod.ext ?_ ?_
  · refine Prod.ext rfl ?_
    exact leaf z.1.2
  · funext i
    refine Prod.ext rfl ?_
    exact leaf (z.2 i).2

/-- Translation covariance of the held-framed action, for any frame
selector: translating the history equals translating the cut, the held
set and the frame. -/
theorem held_framed_mask_action_shift (β : ℝ) (v : Row a n) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (E : Finset (PinnedLink N a n))
    (term : ∀ e : Tile a n, (Fin.last N,e) ∉ E) (z : PairedHistory N a n) :
    heldFramedMaskAction β H U E (historyShift v z) =
      heldFramedMaskAction β (H.image (linkShift v)) (frameShift v H U) (E.image (linkShift v)) z := by
  unfold heldFramedMaskAction
  dsimp only
  rw [interior_field_shift,repaint_history_shift]
  exact pinned_contour_log_action_shift β v _ _ E term


/-- The expected held-framed action is unchanged when the cut, the held
set and the frame are translated together, on the original stationary law. -/
theorem wilson_held_framed_action_translation_mean {β : ℝ} (hβ : 0 ≤ β) (v : Row a n) (N : ℕ)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (E : Finset (PinnedLink N a n)) (term : ∀ e : Tile a n, (Fin.last N,e) ∉ E) :
    (∫ z, heldFramedMaskAction β (H.image (linkShift v)) (frameShift v H U) (E.image (linkShift v)) z
        ∂wilsonStationaryPairPathLaw β N) =
      ∫ z, heldFramedMaskAction β H U E z ∂wilsonStationaryPairPathLaw β N := by
  have Fb := held_framed_mask_action_bm hβ H U Um E
  have pointwise (z : PairedHistory N a n) :
      heldFramedMaskAction β (H.image (linkShift v)) (frameShift v H U) (E.image (linkShift v)) z =
        heldFramedMaskAction β H U E (pairTranslation v z.1, fun i => pairTranslation v (z.2 i)) := by
    rw [← held_framed_mask_action_shift β v H U E term z]
    simp only [historyShift,pair_shift_eq_translation]
  simp_rw [pointwise]
  exact wilson_stationary_pair_path_translation hβ v N Fb

end

end Foundations.Substitutions.WilsonTick
