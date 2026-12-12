import Foundations.Substitutions.WilsonTick.FieldContinuumRefinementCharge
import Foundations.Substitutions.WilsonTick.FieldContinuumPivotExchange
import Foundations.Substitutions.WilsonTick.FieldContinuumAnchorTransport

/-! Charge a rebuilt native cut only on its changed addresses.
Once the actual conditional centers have been aligned in the held
frame, the loss per edited address is bounded on the original
Wilson law at the undivided coupling scale. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- Common-mass loss for a group of changed links is at most the
sum of their single-link losses in the same held frame. This
uses one fine law for all edits, including overlapping staples. -/
theorem held_framed_mask_loss_le_sum_singletons {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E : Finset (PinnedLink N a n)) (dis : Disjoint E H)
    (free : ∀ e : Tile a n, (0,e) ∉ E) :
    1-heldFramedMaskCommon β H U E ≤
      ∑ v ∈ E, (1-heldFramedMaskCommon β H U {v}) := by
  classical
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  induction E using Finset.induction_on with
  | empty =>
    have zero (w : PairedHistory N a n) : heldFramedMaskAction β H U ∅ w = 0 := by
      simp [heldFramedMaskAction,pinnedContourLogAction,pinnedCutInteractions]
    simp [heldFramedMaskCommon,zero]
  | insert v E hv ih =>
    have oldDis := dis.mono_left (Finset.subset_insert v E)
    have oldFree (e : Tile a n) : (0,e) ∉ E := fun h => free e (Finset.mem_insert_of_mem h)
    have old := ih oldDis oldFree
    have only : E ∆ insert v E = {v} := by
      ext q
      by_cases eq : q = v
      · simp [eq,Finset.mem_symmDiff,hv]
      · simp [eq,Finset.mem_symmDiff]
    have change := held_framed_mask_common_change hβ H U Um E (insert v E) oldDis dis oldFree free
    rw [only] at change
    rw [Finset.sum_insert hv]
    linarith only [old,change]

/-- A changed native address with aligned conditional staple centers
pays only the small radial loss. The selected relative frame is
the frame of the actual mask. -/
theorem aligned_framed_pivot_common_loss
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (align : ∀ z : PairedHistory N a n,
      let u := U ((joinStationaryShell H).symm z).1
      let c := centeredPivotFrame j room e z
      (u e.1)⁻¹*c.2*u (forward a e.1 e.2) = c.1) :
    1-heldFramedMaskCommon β H U {((j.succ,e) : PinnedLink N a n)} ≤
      480*(2*max (2*Radial.K) 2+1)*wilsonVacuumLocalThermalConstant a/β := by
  let β0 := zero_le_one.trans hβ
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let A := heldFramedMaskAction β H U {(j.succ,e)}
  let P := centeredPivotAction β j room e
  have eq (z : PairedHistory N a n) : A z = P z := by
    let u := U ((joinStationaryShell H).symm z).1
    exact (framed_singleton_contour_eq_pivot_update hn β0 j room e u z).trans
      (history_pivot_action_eq_centered_of_aligned_staples hn β j room e z _ _ (align z))
  have Ab := held_framed_mask_action_bm β0 H U Um {(j.succ,e)}
  have cap : BM (fun z => min 1 (Real.exp (-A z))) := by
    refine ⟨measurable_const.min Ab.1.neg.exp,1,fun z => ?_⟩
    rw [abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))]
    exact min_le_left _ _
  have lossB : BM (fun z => 1-Real.exp (-|A z|)) := by
    refine ⟨measurable_const.sub Ab.1.abs.neg.exp,1,fun z => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))]
    exact sub_le_self _ (Real.exp_nonneg _)
  have pt (z : PairedHistory N a n) : 1-min 1 (Real.exp (-A z)) ≤ 1-Real.exp (-|A z|) :=
    sub_le_sub_left (le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
      (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))) _
  have compare := integral_mono (μ := μ) ((integrable_const (1:ℝ)).sub cap.int) lossB.int pt
  change (∫ z,1-min 1 (Real.exp (-A z)) ∂μ) ≤ _ at compare
  rw [integral_sub (integrable_const _) cap.int,integral_const,probReal_univ,one_smul] at compare
  have pay := centered_pivot_undivided_loss_le_inverse_beta hn hβ j room e (fun _ => 1)
    (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ _ _ => rfl)
  refine compare.trans ?_
  simp_rw [eq]
  simpa only [one_mul] using pay

/-- Applying the original paid match to a rebuilt mask at the
undivided scale. Every address in the symmetric difference must
be an actual buffered pivot with its conditional centers aligned
by the retained frame. -/
theorem held_framed_rebuild_loss_of_aligned_pivots
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E F : Finset (PinnedLink N a n))
    (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (pivots : ∀ v ∈ E ∆ F, ∃ (j : Fin N) (e : Tile a n) (room : j.val+1 < N),
      v = (j.succ,e) ∧ ∀ z : PairedHistory N a n,
        let u := U ((joinStationaryShell H).symm z).1
        let c := centeredPivotFrame j room e z
        (u e.1)⁻¹*c.2*u (forward a e.1 e.2) = c.1) :
    heldFramedMaskCommon β H U E-heldFramedMaskCommon β H U F ≤
      ((E ∆ F).card:ℝ)*
        (480*(2*max (2*Radial.K) 2+1)*wilsonVacuumLocalThermalConstant a/β) := by
  let h0 := zero_le_one.trans hβ
  let Δ := E ∆ F
  have dis : Disjoint Δ H :=
    (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have dFree (e : Tile a n) : (0,e) ∉ Δ := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun t => ef e t.1) (fun t => ff e t.1)
  refine (held_framed_mask_common_change h0 H U Um E F eH fH ef ff).trans
    ((held_framed_mask_loss_le_sum_singletons h0 H U Um Δ dis dFree).trans ?_)
  let C := 480*(2*max (2*Radial.K) 2+1)*wilsonVacuumLocalThermalConstant a/β
  exact (Finset.sum_le_sum (g := fun _ => C) (fun v hv => by
    obtain ⟨j,e,room,rfl,align⟩ := pivots v hv
    exact aligned_framed_pivot_common_loss hn hβ H U Um j room e align)).trans_eq (by
      rw [Finset.sum_const,nsmul_eq_mul])

/-- Literal agreement of the three ordered reads on every incident
plaquette gives a common conditional staple. The compared link
itself is a free variable. -/
theorem singleton_contour_zero_of_matched_plaquette_reads
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n) (z : PairedHistory N a n)
    (read : let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
      let X := firstHistoryMiddleWindow j room z
      let Y := firstHistoryMiddleWindow j room (swapPairedHistory z)
      ∀ f ∈ Orient.through l, ∀ s ∈ ({1,2,3} : Finset (Fin 4)),
        X (stapleRead l f s) = Y (stapleRead l f s)) :
    pinnedContourLogAction β z.1 z.2 {(j.succ,e)} = 0 := by
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room z
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory z)
  have zero : stapleReadBudget 1 X Y l = 0 := by
    unfold stapleReadBudget
    apply Finset.sum_eq_zero
    intro f hf
    apply Finset.sum_eq_zero
    intro s hs
    rw [Orient.dlink_shared X Y _ (read f hf s hs)]
    simp
  have ctrl := staple_read_budget_controls_score 1 X Y l
  rw [zero,mul_zero,one_pow,one_mul] at ctrl
  have eq := le_antisymm ctrl (sq_nonneg _)
  exact singleton_contour_zero_of_shared_staple hn hβ j room e z
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp eq))).symm

/-- Changing the ownership of any family of addresses carrying a
complete common staple preserves the original common mass. The
agreement is tested only on the literal other-link occurrences
of the plaquettes, in the fixed retained frame. -/
theorem held_framed_rebuild_common_of_matched_plaquette_reads
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E F : Finset (PinnedLink N a n))
    (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (matchAt : ∀ v ∈ E ∆ F, ∃ (j : Fin N) (e : Tile a n) (room : j.val+1 < N),
      v = (j.succ,e) ∧ ∀ z : PairedHistory N a n,
        let u := U ((joinStationaryShell H).symm z).1
        let p := repaintPairedHistory u⁻¹ z
        let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
        let X := firstHistoryMiddleWindow j room p
        let Y := firstHistoryMiddleWindow j room (swapPairedHistory p)
        ∀ f ∈ Orient.through l, ∀ s ∈ ({1,2,3} : Finset (Fin 4)),
          X (stapleRead l f s) = Y (stapleRead l f s)) :
    heldFramedMaskCommon β H U E = heldFramedMaskCommon β H U F := by
  let Δ := E ∆ F
  let _ : IsProbabilityMeasure (wilsonStationaryPairPathLaw (a := a) (n := n) β N) :=
    wilson_stationary_pair_path_probability hβ N
  have dis : Disjoint Δ H :=
    (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have free (e : Tile a n) : (0,e) ∉ Δ := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun t => ef e t.1) (fun t => ff e t.1)
  have mean : (∑ v ∈ Δ, (1-heldFramedMaskCommon β H U {v})) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨j,e,room,rfl,read⟩ := matchAt v hv
    have q (z : PairedHistory N a n) : heldFramedMaskAction β H U {(j.succ,e)} z = 0 :=
      singleton_contour_zero_of_matched_plaquette_reads hn hβ j room e
        (repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z) (read z)
    simp [heldFramedMaskCommon,q]
  have loss := (held_framed_mask_loss_le_sum_singletons hβ H U Um Δ dis free).trans_eq mean
  have a := (held_framed_mask_common_change hβ H U Um E F eH fH ef ff).trans loss
  have b := held_framed_mask_common_change hβ H U Um F E fH eH ff ef
  rw [symmDiff_comm F E] at b
  have b' := b.trans loss
  linarith only [a,b']


/-- Construct the aligning frame from recorded staple centers on
a forest. The raw loss bound applies to the actual native pivots
on those parent edges, even when the rebuilt mask touches more
than one branch. -/
theorem held_framed_rebuild_loss_of_staple_forest
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H S : Finset (PinnedLink N a n)) (A : HeldShellForest S)
    (centers : ShellInteriorField H → ShellInteriorField S) (cm : Measurable centers)
    (E F : Finset (PinnedLink N a n))
    (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (pivots : ∀ v ∈ E ∆ F, ∃ (x : Row a n) (hx : A.depth x ≠ 0)
      (room : (A.link x).1.val+1 < N), v = ((A.link x).1.succ,(A.link x).2) ∧
        ∀ z : PairedHistory N a n, (centers ((joinStationaryShell H).symm z).1) ⟨A.link x,A.held x hx⟩ =
          centeredPivotFrame (A.link x).1 room (A.link x).2 z) :
    let U := A.frame ∘ centers
    heldFramedMaskCommon β H U E-heldFramedMaskCommon β H U F ≤
      ((E ∆ F).card:ℝ)*
        (480*(2*max (2*Radial.K) 2+1)*wilsonVacuumLocalThermalConstant a/β) := by
  intro U
  apply held_framed_rebuild_loss_of_aligned_pivots hn hβ H U
    (A.continuous_frame.measurable.comp cm) E F eH fH ef ff
  intro v hv
  obtain ⟨x,hx,room,rfl,read⟩ := pivots v hv
  refine ⟨(A.link x).1,(A.link x).2,room,rfl,fun z => ?_⟩
  let c := centers ((joinStationaryShell H).symm z).1
  let v : {v // wilsonShellInterior S v} := ⟨A.link x,A.held x hx⟩
  have step := (held_forest_aligned_link_iff_based A c v).mpr (by
    rw [show A.basedLink c v = 1 from A.based_link_parent c x hx]
    rfl)
  rw [show c v = centeredPivotFrame (A.link x).1 room (A.link x).2 z from read z] at step
  exact step


/-- Fully shared plaquette neighborhoods are pruned before counting
the radial payments. The remaining set can be smaller than the
geometric symmetric difference of the two cuts. -/
theorem held_framed_rebuild_loss_on_exceptional_addresses
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E F J : Finset (PinnedLink N a n))
    (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (covered : ∀ v ∈ E ∆ F, v ∉ J → ∀ z, heldFramedMaskAction β H U {v} z = 0)
    (pivots : ∀ v ∈ E ∆ F, v ∈ J → ∃ (j : Fin N) (e : Tile a n) (room : j.val+1 < N),
      v = (j.succ,e) ∧ ∀ z : PairedHistory N a n,
        let u := U ((joinStationaryShell H).symm z).1
        let c := centeredPivotFrame j room e z
        (u e.1)⁻¹*c.2*u (forward a e.1 e.2) = c.1) :
    heldFramedMaskCommon β H U E-heldFramedMaskCommon β H U F ≤
      (((E ∆ F) ∩ J).card:ℝ)*
        (480*(2*max (2*Radial.K) 2+1)*wilsonVacuumLocalThermalConstant a/β) := by
  let h0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure (wilsonStationaryPairPathLaw (a := a) (n := n) β N) :=
    wilson_stationary_pair_path_probability h0 N
  let Δ := E ∆ F
  let C := 480*(2*max (2*Radial.K) 2+1)*wilsonVacuumLocalThermalConstant a/β
  have dis : Disjoint Δ H :=
    (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have free (e : Tile a n) : (0,e) ∉ Δ := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun t => ef e t.1) (fun t => ff e t.1)
  refine (held_framed_mask_common_change h0 H U Um E F eH fH ef ff).trans
    ((held_framed_mask_loss_le_sum_singletons h0 H U Um Δ dis free).trans ?_)
  classical
  have cap (v : PinnedLink N a n) (hv : v ∈ Δ) :
      1-heldFramedMaskCommon β H U {v} ≤ if v ∈ J then C else 0 := by
    by_cases h : v ∈ J
    · obtain ⟨j,e,room,rfl,align⟩ := pivots v hv h
      rw [if_pos h]
      exact aligned_framed_pivot_common_loss hn hβ H U Um j room e align
    · unfold heldFramedMaskCommon
      simp only [covered v hv h,neg_zero,Real.exp_zero,min_self,integral_const,probReal_univ,one_smul,
        sub_self,if_neg h,le_refl]
  refine (Finset.sum_le_sum cap).trans_eq ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  congr 2

end

end Foundations.Substitutions.WilsonTick
