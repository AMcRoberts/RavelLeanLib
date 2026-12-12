import Foundations.Substitutions.WilsonTick.FieldContinuumTimeCovariance

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side}

/-- A cut of the length-`L` window placed at start time `S` and shifted
by the row vector `r`, with the held set and its frame carried along. -/
def placedCut (L S M : ℕ) (r : Row a n) (E : Finset (PinnedLink L a n)) : Finset (PinnedLink (L+S+M) a n) :=
  (E.image (timeLink L S M)).image (linkShift r)

def placedFrame (L S M : ℕ) (r : Row a n) (H : Finset (PinnedLink L a n))
    (U : ShellInteriorField H → Thread SUtwo a n) :
    ShellInteriorField (placedCut L S M r H) → Thread SUtwo a n :=
  frameShift r (H.image (timeLink L S M)) (frameTime L S M H U)

theorem frame_time_measurable (L S M : ℕ) (H : Finset (PinnedLink L a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (frameTime L S M H U) :=
  Um.comp (measurable_pi_lambda _ fun x => measurable_pi_apply _)

set_option maxHeartbeats 1600000 in
/-- Space-time stationarity of a placed held-framed cut: wherever the
window is placed in time and translated in space, the mean action is the
mean action of the bare cut on the length-`L` history. -/
theorem wilson_placed_action_mean {β : ℝ} (hβ : 0 ≤ β) (L S M : ℕ) (r : Row a n)
    (H : Finset (PinnedLink L a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (E : Finset (PinnedLink L a n)) (inner : ∀ x ∈ E, 0 < x.1.val ∧ x.1.val < L) :
    (∫ z, heldFramedMaskAction β (placedCut L S M r H) (placedFrame L S M r H U) (placedCut L S M r E) z
        ∂wilsonStationaryPairPathLaw β (L+S+M)) =
      ∫ z, heldFramedMaskAction β H U E z ∂wilsonStationaryPairPathLaw β L := by
  have term : ∀ e : Tile a n, (Fin.last (L+S+M),e) ∉ E.image (timeLink L S M) := by
    intro e h
    obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp h
    have := congrArg (fun z => z.1.val) hxe
    simp [timeLink,timeSlice] at this
    have := (inner x hx).2
    omega
  have sp := wilson_held_framed_action_translation_mean hβ r (L+S+M) (H.image (timeLink L S M))
    (frameTime L S M H U) (frame_time_measurable L S M H U Um) (E.image (timeLink L S M)) term
  exact sp.trans (wilson_held_framed_action_time_mean hβ L S M H U Um E inner)

set_option maxHeartbeats 1600000 in
/-- `RecurrentLoops.copy_tel` on the Wilson law, with arbitrary placements.
Copy `0` is the cut `E` placed at `(S₁,r₁)`; copy `v` is the cut `B`
placed at `(S₂,r₂)`, each read in its own carried frame, as Pisot reads
each copy with its own shifted potential. Their mean actions differ by
at most the changed addresses between the two cuts in window coordinates. -/
theorem wilson_copy_tel_placed_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ)
    (S₁ M₁ S₂ M₂ : ℕ) (r₁ r₂ : Row a n)
    (H : Finset (PinnedLink L a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (E B : Finset (PinnedLink L a n))
    (eIn : ∀ x ∈ E, 0 < x.1.val ∧ x.1.val < L) (bIn : ∀ x ∈ B, 0 < x.1.val ∧ x.1.val < L)
    (eH : Disjoint E H) (bH : Disjoint B H) :
    |(∫ z, heldFramedMaskAction β (placedCut L S₂ M₂ r₂ H) (placedFrame L S₂ M₂ r₂ H U)
          (placedCut L S₂ M₂ r₂ B) z ∂wilsonStationaryPairPathLaw β (L+S₂+M₂)) -
        ∫ z, heldFramedMaskAction β (placedCut L S₁ M₁ r₁ H) (placedFrame L S₁ M₁ r₁ H U)
          (placedCut L S₁ M₁ r₁ E) z ∂wilsonStationaryPairPathLaw β (L+S₁+M₁)| ≤
      24*β*((E ∆ B).card:ℝ)*(pinnedIncidentCapacity a:ℝ) := by
  rw [wilson_placed_action_mean hβ L S₂ M₂ r₂ H U Um B bIn,
    wilson_placed_action_mean hβ L S₁ M₁ r₁ H U Um E eIn]
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β L
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ L
  let C := 24*β*((E ∆ B).card:ℝ)*(pinnedIncidentCapacity a:ℝ)
  have e0 : ∀ e : Tile a n, ((0 : Fin (L+1)),e) ∉ E := fun e h => by have := (eIn _ h).1; simp at this
  have b0 : ∀ e : Tile a n, ((0 : Fin (L+1)),e) ∉ B := fun e h => by have := (bIn _ h).1; simp at this
  have terminal : ∀ e : Tile a n, (Fin.last L,e) ∉ E ∆ B := by
    intro e h
    rcases Finset.mem_symmDiff.mp h with ⟨h,_⟩|⟨h,_⟩
    · have := (eIn _ h).2; simp at this
    · have := (bIn _ h).2; simp at this
  have up (z : PairedHistory L a n) :
      heldFramedMaskAction β H U B z ≤ heldFramedMaskAction β H U E z + C :=
    held_framed_signed_recut_le_changed_addresses hn hβ H E B U eH bH e0 b0 terminal z
  have down (z : PairedHistory L a n) :
      heldFramedMaskAction β H U E z ≤ heldFramedMaskAction β H U B z + C := by
    have h := held_framed_signed_recut_le_changed_addresses hn hβ H B E U bH eH b0 e0
      (by rw [symmDiff_comm]; exact terminal) z
    rw [symmDiff_comm] at h
    exact h
  have bB := held_framed_mask_action_bm hβ H U Um B
  have eB := held_framed_mask_action_bm hβ H U Um E
  rw [← integral_sub bB.int eB.int]
  refine abs_integral_le_integral_abs.trans ?_
  calc (∫ z, |heldFramedMaskAction β H U B z - heldFramedMaskAction β H U E z| ∂μ)
      ≤ ∫ _ : PairedHistory L a n, C ∂μ :=
        integral_mono (bB.sub eB).int.abs (integrable_const C)
          (fun z => abs_sub_le_iff.mpr ⟨by linarith [up z],by linarith [down z]⟩)
    _ = C := by simp

end

end Foundations.Substitutions.WilsonTick
