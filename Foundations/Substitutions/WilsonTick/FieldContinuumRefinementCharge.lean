import Foundations.Substitutions.WilsonTick.FieldContinuumCommonContinuation
import Mathlib.Data.Finset.SymmDiff

/-! Compare two cuts on the same fine history, in the same frame
selected by their shared held records. The exact common mass lost
by moving a cut is bounded by the original Wilson cost of the
addresses whose ownership changed. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

private theorem framed_history_repaint_injective (u : Thread SUtwo a n) :
    Function.Injective (repaintPairedHistory (N := N) u) := by
  have id (z : PairedHistory N a n) : repaintPairedHistory u⁻¹ (repaintPairedHistory u z) = z := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simp [repaintPairedHistory,pinnedStripRepaintPair,repaint_split,repaint_one]
    · funext j
      apply Prod.ext
      · rfl
      · simp [repaintPairedHistory,pinnedStripRepaint,pinnedStripRepaintPair,repaint_split,repaint_one]
  exact (show Function.LeftInverse (repaintPairedHistory u⁻¹) (repaintPairedHistory u) from id).injective

private theorem pinned_mask_symmDiff (E F : Finset (PinnedLink N a n))
    (q : Fin N → WilsonSlicePair a n) :
    exchangePinnedHistory E (exchangePinnedHistory F q) = exchangePinnedHistory (E ∆ F) q := by
  funext j
  apply Prod.ext <;> funext e <;>
    by_cases hE : (j.succ,e) ∈ E <;> by_cases hF : (j.succ,e) ∈ F <;>
      simp [exchangePinnedHistory,Replica.exch,Finset.mem_symmDiff,hE,hF]

/-- Two cuts in the same held frame compose by symmetric difference
of their physical addresses. -/
theorem exchange_held_framed_links_symmDiff
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (E F : Finset (PinnedLink N a n)) (eH : Disjoint E H) (fH : Disjoint F H)
    (z : PairedHistory N a n) :
    exchangeHeldFramedLinks H U E (exchangeHeldFramedLinks H U F z) =
      exchangeHeldFramedLinks H U (E ∆ F) z := by
  let u := U ((joinStationaryShell H).symm z).1
  let y := exchangeHeldFramedLinks H U F z
  let q := repaintPairedHistory u⁻¹ z
  have efH : Disjoint (E ∆ F) H := (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left
    Finset.symmDiff_subset_union
  apply framed_history_repaint_injective u⁻¹
  have left := exchange_held_framed_links_in_frame H U E eH y
  dsimp only at left
  have align : U ((joinStationaryShell H).symm y).1 = u :=
    exchange_held_framed_links_frame H U F z
  rw [align] at left
  change repaintPairedHistory u⁻¹ (exchangeHeldFramedLinks H U E y) =
    ((repaintPairedHistory u⁻¹ y).1,exchangePinnedHistory E (repaintPairedHistory u⁻¹ y).2) at left
  have right := exchange_held_framed_links_in_frame H U (E ∆ F) efH z
  have mid : repaintPairedHistory u⁻¹ y = (q.1,exchangePinnedHistory F q.2) :=
    exchange_held_framed_links_in_frame H U F fH z
  rw [left,mid]
  rw [right]
  exact Prod.ext rfl (pinned_mask_symmDiff E F q.2)

private theorem exchange_held_framed_links_empty
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (z : PairedHistory N a n) : exchangeHeldFramedLinks H U ∅ z = z := by
  let u := U ((joinStationaryShell H).symm z).1
  apply framed_history_repaint_injective u⁻¹
  have h := exchange_held_framed_links_in_frame H U ∅ (by simp) z
  dsimp only at h
  rw [h]
  apply Prod.ext
  · rfl
  · funext j
    apply Prod.ext <;> funext e <;> simp [u,exchangePinnedHistory,Replica.exch]

theorem exchange_held_framed_links_involutive
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (E : Finset (PinnedLink N a n)) (safe : Disjoint E H) :
    Function.Involutive (exchangeHeldFramedLinks H U E) := by
  intro z
  rw [exchange_held_framed_links_symmDiff H U E E safe safe,symmDiff_self]
  exact exchange_held_framed_links_empty H U z

/-- The free mask is measured on the original Wilson history,
after putting the two sheets in their common held frame. -/
def heldFramedMaskAction (β : ℝ) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (E : Finset (PinnedLink N a n))
    (z : PairedHistory N a n) : ℝ :=
  let w := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
  pinnedContourLogAction β w.1 w.2 E

theorem held_framed_mask_action_bm {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E : Finset (PinnedLink N a n)) :
    BM (heldFramedMaskAction β H U E) :=
  bm_of_selected_shell_frame H U Um _ (pinned_contour_joint_log_action_continuous hβ E)

theorem held_framed_mask_density {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (E : Finset (PinnedLink N a n)) (dis : Disjoint E H)
    (free : ∀ e : Tile a n, (0,e) ∉ E) (z : PairedHistory N a n) :
    let t := exchangeHeldFramedLinks H U E z
    wilsonHistoryDensity (wilsonDirectPairRow β) t.1 t.2 =
      Real.exp (-heldFramedMaskAction β H U E z) * wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2 := by
  intro t
  let u := U ((joinStationaryShell H).symm z).1
  let q := repaintPairedHistory u⁻¹ z
  have aligned : repaintPairedHistory u⁻¹ t = (q.1,exchangePinnedHistory E q.2) :=
    exchange_held_framed_links_in_frame H U E dis z
  have nonparent : Disjoint E (pinnedDisagreement N q.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ he hj
    have eq : j = 0 := ((Finset.mem_filter.mp hj).2).1
    exact free e (eq ▸ he)
  let K := wilsonDirectPairRow (a := a) (n := n) β
  calc
    _ = wilsonHistoryDensity K (repaintPairedHistory u⁻¹ t).1 (repaintPairedHistory u⁻¹ t).2 :=
      (pinned_strip_repaint_density hβ u⁻¹ t.1 t.2).symm
    _ = wilsonHistoryDensity K q.1 (exchangePinnedHistory E q.2) := by rw [aligned]
    _ = Real.exp (-pinnedContourLogAction β q.1 q.2 E)*wilsonHistoryDensity K q.1 q.2 :=
      pinned_contour_log_density hβ q.1 q.2 E nonparent
    _ = _ := by
      have eq : wilsonHistoryDensity K q.1 q.2 = wilsonHistoryDensity K z.1 z.2 :=
        pinned_strip_repaint_density hβ u⁻¹ z.1 z.2
      rw [eq]
      rfl

/-- Initial and rebuilt masks that differ only on already matched
links have the same physical edit. Matched links can be retained
in the frame even when omitted from the action. -/
theorem held_framed_mask_eq_of_matched_change
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (E F : Finset (PinnedLink N a n)) (eH : Disjoint E H) (fH : Disjoint F H)
    (z : PairedHistory N a n)
    (matched : ∀ v ∈ E ∆ F,
      let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2) :
    exchangeHeldFramedLinks H U E z = exchangeHeldFramedLinks H U F z := by
  let u := U ((joinStationaryShell H).symm z).1
  let q := repaintPairedHistory u⁻¹ z
  apply framed_history_repaint_injective u⁻¹
  rw [exchange_held_framed_links_in_frame H U E eH z, exchange_held_framed_links_in_frame H U F fH z]
  apply Prod.ext
  · rfl
  · change exchangePinnedHistory E q.2 = exchangePinnedHistory F q.2
    funext j
    apply Prod.ext <;> funext e
    all_goals
      by_cases he : (j.succ,e) ∈ E <;> by_cases hf : (j.succ,e) ∈ F
      · simp [exchangePinnedHistory,Replica.exch,he,hf]
      · have hm := matched (j.succ,e) (Finset.mem_symmDiff.mpr (.inl ⟨he,hf⟩))
        change (q.2 j).1 e = (q.2 j).2 e at hm
        simp [exchangePinnedHistory,Replica.exch,he,hf,hm]
      · have hm := matched (j.succ,e) (Finset.mem_symmDiff.mpr (.inr ⟨hf,he⟩))
        change (q.2 j).1 e = (q.2 j).2 e at hm
        simp [exchangePinnedHistory,Replica.exch,he,hf,hm]
      · simp [exchangePinnedHistory,Replica.exch,he,hf]


/-- The common mass of a free-mask edit of an actual stationary
history, computed with the undivided action. -/
def heldFramedMaskCommon (β : ℝ) (H : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (E : Finset (PinnedLink N a n)) : ℝ :=
  ∫ z, min 1 (Real.exp (-heldFramedMaskAction β H U E z)) ∂wilsonStationaryPairPathLaw β N

private theorem held_mask_acceptance_bm {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E : Finset (PinnedLink N a n)) :
    BM (fun z => min 1 (Real.exp (-heldFramedMaskAction β H U E z))) := by
  have a := held_framed_mask_action_bm hβ H U Um E
  refine ⟨measurable_const.min a.1.neg.exp,1,fun z => ?_⟩
  rw [abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))]
  exact min_le_left _ _

private theorem native_integral_eq_reference {β : ℝ} (hβ : 0 ≤ β)
    {f : PairedHistory N a n → ℝ} (fb : BM f) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
    (∫ z,f z ∂wilsonStationaryPairPathLaw β N) =
      ∫ z,wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2*f z ∂base := by
  intro ν ρ base
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  have db := history_density_joint_bm (wilsonDirectPairRow (a := a) (n := n) β)
    (direct_pair_row_bm hβ) N
  rw [wilson_stationary_pair_path_integral hβ fb]
  exact (integral_prod _ ((db.mul fb).int (μ := base))).symm

/-- Rebuilding a mask can lose at most the mass lost by exchanging
the changed addresses alone. The unchanged part is carried into
the new common mass without being charged a second time. -/
theorem held_framed_mask_common_change {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E F : Finset (PinnedLink N a n))
    (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F) :
    heldFramedMaskCommon β H U E - heldFramedMaskCommon β H U F ≤
      1-heldFramedMaskCommon β H U (E ∆ F) := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let d (z : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
  let T G := exchangeHeldFramedLinks H U G
  let Δ := E ∆ F
  have dh : Disjoint Δ H := (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have df (e : Tile a n) : (0,e) ∉ Δ := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun t => ef e t.1) (fun t => ff e t.1)
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have d0 (z) : 0 ≤ d z := direct_path_nonneg hβ z.1 z.2
  have preserve (G) : MeasurePreserving (T G) base base :=
    exchange_held_framed_links_preserving hβ H U Um G
  have dm (G) : BM (fun z => d (T G z)) := Replica.bm_comp db (preserve G).measurable
  have cn (G) : BM (fun z => min (d z) (d (T G z))) := by
    obtain ⟨L,hL⟩ := db.2
    refine ⟨db.1.min (dm G).1,L,fun z => ?_⟩
    rw [abs_of_nonneg (le_min (d0 _) (d0 _))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hL z))
  have pay (G) (gH : Disjoint G H) (gf : ∀ e : Tile a n, (0,e) ∉ G) :
      heldFramedMaskCommon β H U G = ∫ z,min (d z) (d (T G z)) ∂base := by
    unfold heldFramedMaskCommon
    rw [native_integral_eq_reference hβ (held_mask_acceptance_bm hβ H U Um G)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change d z*min 1 (Real.exp (-heldFramedMaskAction β H U G z)) = min (d z) (d (T G z))
    have eq : d (T G z) = Real.exp (-heldFramedMaskAction β H U G z)*d z :=
      held_framed_mask_density hβ H U G gH gf z
    rw [eq,mul_min_of_nonneg _ _ (d0 z),mul_one,mul_comm (d z)]
  have dn : (∫ z,d z ∂base) = 1 := by
    have e := native_integral_eq_reference (a := a) (n := n) (N := N) hβ
      (show BM (fun _ : PairedHistory N a n => (1:ℝ)) from BM.const 1)
    change (∫ _ : PairedHistory N a n,(1:ℝ) ∂μ) = (∫ z,d z*1 ∂base) at e
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using e.symm
  have dnE : (∫ z,d (T E z) ∂base) = 1 := by
    rw [← integral_map (preserve E).measurable.aemeasurable db.1.aestronglyMeasurable,
      (preserve E).map_eq,dn]
  have comp (z : PairedHistory N a n) : T Δ (T E z) = T F z := by
    change exchangeHeldFramedLinks H U Δ (exchangeHeldFramedLinks H U E z) = _
    rw [exchange_held_framed_links_symmDiff H U Δ E dh eH]
    simp only [Δ,T,symmDiff_symmDiff_self']
  have crossB : BM (fun z => min (d (T E z)) (d (T F z))) := by
    have e := Replica.bm_comp (cn Δ) (preserve E).measurable
    simpa only [Function.comp_def,comp] using e
  have cross : (∫ z,min (d (T E z)) (d (T F z)) ∂base) =
      heldFramedMaskCommon β H U Δ := by
    simp_rw [← comp]
    rw [← integral_map (preserve E).measurable.aemeasurable (cn Δ).1.aestronglyMeasurable,
      (preserve E).map_eq,← pay Δ dh df]
  have point (z) :
      min (d z) (d (T E z)) ≤ min (d z) (d (T F z))+
        (d (T E z)-min (d (T E z)) (d (T F z))) := by
    rcases le_total (d (T E z)) (d (T F z)) with e|e
    · rw [min_eq_left e,sub_self,add_zero]
      exact min_le_min_left _ e
    · rw [min_eq_right e]
      rcases le_total (d z) (d (T F z)) with le|le
      · rw [min_eq_left le,min_eq_left (le.trans e)]
        linarith only [e]
      · rw [min_eq_right le]
        linarith only [min_le_right (d z) (d (T E z))]
  have step := integral_mono (μ := base) (cn E).int ((cn F).int.add ((dm E).int.sub crossB.int)) point
  change _ ≤ ∫ z,min (d z) (d (T F z))+(d (T E z)-min (d (T E z)) (d (T F z))) ∂base at step
  rw [integral_add (f := fun z => min (d z) (d (T F z)))
    (g := fun z => d (T E z)-min (d (T E z)) (d (T F z)))
    (cn F).int ((dm E).int.sub crossB.int),
    integral_sub (f := fun z => d (T E z)) (g := fun z => min (d (T E z)) (d (T F z)))
    (dm E).int crossB.int,dnE,cross,← pay E eH ef,← pay F fH ff] at step
  linarith only [step]

/-- An undivided mean bill on the changed mask bounds the amount
of common mass newly lost. Each unchanged paid branch is preserved. -/
theorem held_framed_mask_common_change_le_mean {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E F : Finset (PinnedLink N a n))
    (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F) :
    heldFramedMaskCommon β H U E - heldFramedMaskCommon β H U F ≤
      ∫ z,|heldFramedMaskAction β H U (E ∆ F) z| ∂wilsonStationaryPairPathLaw β N := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let A := heldFramedMaskAction β H U (E ∆ F)
  have ai := (held_framed_mask_action_bm hβ H U Um (E ∆ F)).int (μ := μ)
  have pi := (held_mask_acceptance_bm hβ H U Um (E ∆ F)).int (μ := μ)
  have point (z : PairedHistory N a n) : 1-min 1 (Real.exp (-A z)) ≤ |A z| := by
    have tan : 1-|A z| ≤ Real.exp (-|A z|) := by
      simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-|A z|)
    have exp : Real.exp (-|A z|) ≤ min 1 (Real.exp (-A z)) :=
      le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
        (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _)))
    linarith only [tan.trans exp]
  have e := integral_mono ((integrable_const (μ := μ) (1:ℝ)).sub pi) ai.abs point
  change (∫ z,1-min 1 (Real.exp (-A z)) ∂μ) ≤ _ at e
  rw [integral_sub (integrable_const _) pi,integral_const,probReal_univ,one_smul] at e
  exact (held_framed_mask_common_change hβ H U Um E F eH fH ef ff).trans e


private def reindexHeldFrame {H R : Finset (PinnedLink N a n)} (sub : H ⊆ R)
    (U : ShellInteriorField H → Thread SUtwo a n) (x : ShellInteriorField R) :
    Thread SUtwo a n :=
  U (fun v => x ⟨v.1,sub v.2⟩)

private theorem reindex_held_frame_measurable {H R : Finset (PinnedLink N a n)} (sub : H ⊆ R)
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (reindexHeldFrame sub U) :=
  Um.comp (measurable_pi_lambda _ fun v : {v // wilsonShellInterior H v} =>
    measurable_pi_apply (⟨v.1,sub v.2⟩ : {v // wilsonShellInterior R v}))

private theorem reindex_held_frame_eq {H R : Finset (PinnedLink N a n)} (sub : H ⊆ R)
    (U : ShellInteriorField H → Thread SUtwo a n) (z : PairedHistory N a n) :
    reindexHeldFrame sub U ((joinStationaryShell R).symm z).1 =
      U ((joinStationaryShell H).symm z).1 := by
  unfold reindexHeldFrame
  congr 1

/-- The signed action of a free edit is the selected-shell action
after adjoining the exactly matched addresses needed to choose
its frame. No plaquette bill is incurred by adjoining those addresses. -/
theorem held_framed_mask_eq_adjoin_matched {β : ℝ} (hβ : 0 ≤ β)
    (H E : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (free : ∀ e : Tile a n, (0,e) ∉ H ∪ E)
    (z : PairedHistory N a n)
    (matched : ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2) :
    heldFramedMaskAction β H U E z =
      selectedShellLogAction β (H ∪ E) (reindexHeldFrame Finset.subset_union_left U) z := by
  let u := U ((joinStationaryShell H).symm z).1
  let q := repaintPairedHistory u⁻¹ z
  have eq : exchangePinnedHistory E q.2 = exchangePinnedHistory (H ∪ E) q.2 := by
    funext j
    apply Prod.ext <;> funext e
    all_goals
      by_cases he : (j.succ,e) ∈ E
      · simp [exchangePinnedHistory,Replica.exch,he]
      · by_cases hh : (j.succ,e) ∈ H
        · have hm := matched (j.succ,e) hh
          change (q.2 j).1 e = (q.2 j).2 e at hm
          simp [exchangePinnedHistory,Replica.exch,he,hh,hm]
        · simp [exchangePinnedHistory,Replica.exch,he,hh]
  let bad := pinnedDisagreement N q.1
  have nr : Disjoint (H ∪ E) bad := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ he hj
    have eq : j = 0 := ((Finset.mem_filter.mp hj).2).1
    exact free e (eq ▸ he)
  have l₀ := pinned_contour_log_density hβ q.1 q.2 E (nr.mono_left Finset.subset_union_right)
  have l₁ := pinned_contour_log_density hβ q.1 q.2 (H ∪ E) nr
  rw [eq,l₁] at l₀
  have same := neg_injective (Real.exp_injective (mul_right_cancel₀
    (pinned_direct_history_density_pos hβ q.1 q.2).ne' l₀.symm))
  unfold heldFramedMaskAction selectedShellLogAction
  rw [reindex_held_frame_eq]
  exact same

/-- Rebuilt masks are compared on one native path law with the same
held forest. Existing forest paths pay zero. The only addresses
charged are the nonforest occurrences whose ownership changes. -/
theorem forest_rebuilt_cut_common_change {β : ℝ} (hβ : 1 ≤ β) (hn : 2 ≤ n.val)
    {R : Finset (PinnedLink N a n)} (A : HeldShellForest R)
    (E F : Finset (PinnedLink N a n))
    (eH : Disjoint E A.frameSupport) (fH : Disjoint F A.frameSupport)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (buf : ∀ e : Tile a n, (Fin.last N,e) ∉ A.frameSupport ∪ (E ∆ F))
    (C : ℝ) (C0 : 0 ≤ C) :
    let H := A.frameSupport
    let U := A.onFrameSupport.frame
    let S := H ∪ (E ∆ F)
    let V := reindexHeldFrame (R := S) Finset.subset_union_left U
    (∀ v ∈ E ∆ F, β * (∫ z, (selectedHeldChord S V v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C) →
    heldFramedMaskCommon β H U E - heldFramedMaskCommon β H U F ≤
      ((E ∆ F).card:ℝ)*(pinnedIncidentCapacity a:ℝ)*
        (32*C+8*wilsonVacuumLocalThermalConstant a) := by
  intro H U S V th
  let β0 := zero_le_one.trans hβ
  have Um : Measurable U := A.onFrameSupport.continuous_frame.measurable
  have Vmeas : Measurable V := reindex_held_frame_measurable _ U Um
  have ptr : Disjoint (E ∆ F) H :=
    (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have set : S \ H = E ∆ F := by
    ext v
    have h := fun hr : v ∈ E ∆ F => (Finset.disjoint_left.mp ptr hr : v ∉ H)
    simp only [S,Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun t => t.1.resolve_left t.2,fun t => ⟨Or.inr t,h t⟩⟩
  have noParent (e : Tile a n) : (0,e) ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with hh|he
    · exact A.frameSupport_no_parent e hh
    · exact (Finset.mem_symmDiff.mp he).elim (fun t => ef e t.1) (fun t => ff e t.1)
  have agrees (v : PinnedLink N a n) (hv : v ∈ H) (z : PairedHistory N a n) :
      selectedHeldChord S V v z = 0 := by
    unfold selectedHeldChord
    rw [if_pos (Finset.mem_union_left _ hv)]
    have eq : V ((joinStationaryShell S).symm z).1 = U ((joinStationaryShell H).symm z).1 :=
      reindex_held_frame_eq _ U z
    rw [eq]
    have h := A.frameSupport_agrees z v hv
    dsimp only at h
    unfold pinnedExchangeChord
    rw [h,sub_self,norm_zero]
  have cut := selected_held_cut_action_le_sparse_thermal hn hβ S H buf V Vmeas agrees C C0
    (by rwa [set])
  have eq (z : PairedHistory N a n) :
      heldFramedMaskAction β H U (E ∆ F) z = selectedShellLogAction β S V z :=
    held_framed_mask_eq_adjoin_matched β0 H (E ∆ F) U noParent z
      (fun v hv => A.frameSupport_agrees z v hv)
  rw [set] at cut
  have bd := held_framed_mask_common_change_le_mean β0 H U Um E F eH fH ef ff
  simp_rw [eq] at bd
  exact bd.trans cut


open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem refinedSharedBlock_read
    (P D tail : List Axis) (x : Cover) (j : Fin D.length) :
    exchangeOccurrence x (P++D++tail) (P.length+j.val) =
      (D[j],x+ab P+cut D j.val) := by
  have loc : P.length + j.val < (P++D).length := by
    simp [List.length_append,j.isLt]
  have ptake :
      (P++D++tail).take (P.length+j.val) = P ++ D.take j.val := by
    rw [List.take_append_of_le_length loc.le,List.take_append,
      List.take_of_length_le (by omega : P.length ≤ P.length+j.val),Nat.add_sub_cancel_left]
  have idx : P.length+j.val < (P++D++tail).length := by
    simp only [List.length_append] at loc ⊢
    omega
  have label : (P++D++tail)[P.length+j.val]'idx = D[j] := by
    rw [List.getElem_append_left loc,List.getElem_append_right (Nat.le_add_right P.length j.val)]
    simp only [Nat.add_sub_cancel_left]
    rfl
  unfold exchangeOccurrence
  rw [List.getD,List.getElem?_eq_getElem idx,Option.getD_some,label,cut,ptake,ab_append]
  simp only [cut,add_assoc]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.LevelBalance in
/-- A common Pisot occurrence supplies an entire common ordered
native return block at every later refinement. Both reads use the
same address, the same letter, and the same global fine index. -/
theorem pisot_shared_occurrence_refines_exactly (sigma : PisotSpec.Subst 4)
    (b : Cover) (u v : List Axis) (i k : ℕ)
    (iu : i < u.length) (iv : i < v.length)
    (matchAt : exchangeOccurrence b u i = exchangeOccurrence b v i) :
    let U := u.flatMap (sigma.iter k)
    let V := v.flatMap (sigma.iter k)
    let P := ((u.take i).flatMap (sigma.iter k)).length
    let Q := ((v.take i).flatMap (sigma.iter k)).length
    let c := (sigma.mat^k).mulVec b
    P = Q ∧ ∀ j < (sigma.iter k u[i]).length,
      exchangeOccurrence c U (P+j) = exchangeOccurrence c V (P+j) := by
  intro U V P Q c
  let A := (u.take i).flatMap (sigma.iter k)
  let B := (v.take i).flatMap (sigma.iter k)
  let W := sigma.iter k u[i]
  have label : u[i] = v[i] := by
    simpa only [exchangeOccurrence,List.getD,List.getElem?_eq_getElem iu,List.getElem?_eq_getElem iv,
      Option.getD_some] using congrArg Prod.fst matchAt
  have cuts : cut u i = cut v i := add_left_cancel (congrArg Prod.snd matchAt)
  have counts : ab A = ab B := by
    unfold A B
    rw [ab_flatMap_iter,ab_flatMap_iter]
    exact congrArg _ cuts
  have len : A.length = B.length := by
    have a := total_cut A A.length le_rfl
    have d := total_cut B B.length le_rfl
    simp only [cut,List.take_length] at a d
    rw [counts] at a
    exact Int.ofNat.inj (a.symm.trans d)
  have wordU : U = A++W++(u.drop (i+1)).flatMap (sigma.iter k) := by
    have split : u = u.take i ++ u[i] :: u.drop (i+1) := by
      rw [← List.drop_eq_getElem_cons iu,List.take_append_drop]
    change u.flatMap (sigma.iter k) = _
    conv_lhs => rw [split]
    simp only [A,W,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have wordV : V = B++W++(v.drop (i+1)).flatMap (sigma.iter k) := by
    have split : v = v.take i ++ v[i] :: v.drop (i+1) := by
      rw [← List.drop_eq_getElem_cons iv,List.take_append_drop]
    change v.flatMap (sigma.iter k) = _
    conv_lhs => rw [split]
    simp only [B,W,label,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  refine ⟨len,fun j hj => ?_⟩
  change exchangeOccurrence c U (A.length+j) = exchangeOccurrence c V (A.length+j)
  rw [wordU,wordV,refinedSharedBlock_read A W _ c ⟨j,hj⟩]
  conv_rhs => rw [len]
  rw [refinedSharedBlock_read B W _ c ⟨j,hj⟩,counts]


/-- A nonwrapping positive spatial rail supplies its own matched
forest. The records keep their original fine slice addresses.
Forward-only spatial moves make the row path the natural ordering. -/
theorem held_forest_of_ordered_rail_indexed {R : Finset (PinnedLink N a n)}
    {L : ℕ} (row : Fin (L+1) ↪ Row a n)
    (addr : Fin L → WilsonFreeHistoryLink N a n)
    (source : ∀ j, (addr j).2.1 = row j.castSucc)
    (target : ∀ j, forward a (addr j).2.1 (addr j).2.2 = row j.succ)
    (inside : ∀ j, wilsonShellInterior R (addr j))
    (empty : Nonempty (WilsonFreeHistoryLink N a n)) :
    ∃ A : HeldShellForest R,
      A.frameSupport = Finset.univ.image (fun j : Fin L => ((addr j).1.succ,(addr j).2)) ∧
      A.depth (row 0) = 0 ∧
      (∀ j : Fin L, A.depth (row j.succ) = j.val+1 ∧
        A.parent (row j.succ) = row j.castSucc ∧
        A.link (row j.succ) = addr j ∧ A.forwardRead (row j.succ) = true) := by
  classical
  let isChild (x : Row a n) := ∃ j : Fin L, row j.succ = x
  let index (x : Row a n) (h : isChild x) := h.choose
  let default := Classical.choice empty
  let depth (x : Row a n) : ℕ := if h : isChild x then (index x h).val+1 else 0
  let parent (x : Row a n) := if h : isChild x then row (index x h).castSucc else x
  let link (x : Row a n) := if h : isChild x then addr (index x h) else default
  have which (j : Fin L) (h : isChild (row j.succ)) : index (row j.succ) h = j :=
    Fin.succ_injective _ (row.injective h.choose_spec)
  have dep (j : Fin L) : depth (row j.succ) = j.val+1 := by
    have h : isChild (row j.succ) := ⟨j,rfl⟩
    simp only [depth,dif_pos h,which j h]
  have root : depth (row 0) = 0 := by
    have h : ¬isChild (row 0) := fun ⟨j,h⟩ => Fin.succ_ne_zero _ (row.injective h)
    exact dif_neg h
  have prev (j : Fin L) : depth (row j.castSucc) = j.val := by
    rcases Nat.eq_zero_or_pos j.val with z | z
    · have eq : j.castSucc = 0 := Fin.ext z
      rw [eq,root,z]
    · let t : Fin L := ⟨j.val-1,by have := j.isLt; omega⟩
      have eq : j.castSucc = t.succ := Fin.ext (by
        change j.val = j.val-1+1
        omega)
      rw [eq,dep]
      change j.val-1+1 = j.val
      omega
  let A : HeldShellForest R :=
    { depth := depth
      parent := parent
      link := link
      forwardRead := fun _ => true
      held := fun x hx => by
        by_cases h : isChild x
        · rw [show link x = addr (index x h) from dif_pos h]
          exact inside (index x h)
        · exact (hx (dif_neg h)).elim
      parent_lt := fun x hx => by
        by_cases h : isChild x
        · simp only [parent,dif_pos h,prev,depth]
          exact Nat.lt_succ_self _
        · exact (hx (dif_neg h)).elim
      endpoints := fun x hx => by
        by_cases h : isChild x
        · change parent x = (link x).2.1 ∧ x = forward a (link x).2.1 (link x).2.2
          rw [show parent x = row (index x h).castSucc from dif_pos h,
            show link x = addr (index x h) from dif_pos h,target]
          exact ⟨(source (index x h)).symm,h.choose_spec.symm⟩
        · exact (hx (dif_neg h)).elim }
  have next (j : Fin L) : A.parent (row j.succ) = row j.castSucc ∧ A.link (row j.succ) = addr j := by
    have h : isChild (row j.succ) := ⟨j,rfl⟩
    simp only [A,parent,link,dif_pos h,which j h,and_self]
  refine ⟨A,?_,root,fun j => ⟨dep j,(next j).1,(next j).2,rfl⟩⟩
  ext e
  constructor
  · intro he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have nonzero := (Finset.mem_filter.mp hx).2
    by_cases h : isChild x
    · exact Finset.mem_image.mpr ⟨index x h,Finset.mem_univ _,by simp [A,link,h]⟩
    · exact (nonzero (dif_neg h)).elim
  · intro he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    have h : isChild (row j.succ) := ⟨j,rfl⟩
    exact Finset.mem_image.mpr ⟨row j.succ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change depth (row j.succ) ≠ 0
      rw [dep]
      exact Nat.succ_ne_zero _⟩,by simp only [A,link,dif_pos h,which j h]⟩


theorem held_forest_of_ordered_rail {R : Finset (PinnedLink N a n)}
    {L : ℕ} (row : Fin (L+1) ↪ Row a n)
    (addr : Fin L → WilsonFreeHistoryLink N a n)
    (source : ∀ j, (addr j).2.1 = row j.castSucc)
    (target : ∀ j, forward a (addr j).2.1 (addr j).2.2 = row j.succ)
    (inside : ∀ j, wilsonShellInterior R (addr j))
    (empty : Nonempty (WilsonFreeHistoryLink N a n)) :
    ∃ A : HeldShellForest R,
      A.frameSupport = Finset.univ.image (fun j : Fin L => ((addr j).1.succ,(addr j).2)) := by
  obtain ⟨F,eq,_,_⟩ := held_forest_of_ordered_rail_indexed row addr source target inside empty
  exact ⟨F,eq⟩


/-- Compare the common masses of the two actual selected shells.
Both may carry the entire reference rail. It cancels exactly,
and only the new short closed comparisons enter the budget. -/
theorem forest_rebuilt_native_common_change {β : ℝ} (hβ : 1 ≤ β) (hn : 2 ≤ n.val)
    {R : Finset (PinnedLink N a n)} (A : HeldShellForest R)
    (E F : Finset (PinnedLink N a n))
    (eH : Disjoint E A.frameSupport) (fH : Disjoint F A.frameSupport)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (buf : ∀ e : Tile a n, (Fin.last N,e) ∉ A.frameSupport ∪ (E ∆ F))
    (C : ℝ) (C0 : 0 ≤ C) :
    let H := A.frameSupport
    let U := A.onFrameSupport.frame
    let S := H ∪ (E ∆ F)
    let V := reindexHeldFrame (R := S) Finset.subset_union_left U
    (∀ v ∈ E ∆ F, β*(∫ z, (selectedHeldChord S V v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C) →
    let m (G : Finset (PinnedLink N a n)) :=
      ∫ z,nativeShellAcceptance β (H ∪ G) (reindexHeldFrame Finset.subset_union_left U) z
        ∂wilsonStationaryPairPathLaw β N
    m E - m F ≤ ((E ∆ F).card:ℝ)*(pinnedIncidentCapacity a:ℝ)*
      (32*C+8*wilsonVacuumLocalThermalConstant a) := by
  intro H U S V th m
  have common (G : Finset (PinnedLink N a n)) (g0 : ∀ e : Tile a n, (0,e) ∉ G) :
      heldFramedMaskCommon β H U G = m G := by
    unfold heldFramedMaskCommon m nativeShellAcceptance
    have noParent (e : Tile a n) : (0,e) ∉ H ∪ G := by
      intro he
      exact (Finset.mem_union.mp he).elim (A.frameSupport_no_parent e) (g0 e)
    simp_rw [held_framed_mask_eq_adjoin_matched (zero_le_one.trans hβ) H G U noParent _
      (fun v hv => A.frameSupport_agrees _ v hv)]
  rw [← common E ef,← common F ff]
  exact forest_rebuilt_cut_common_change hβ hn A E F eH fH ef ff buf C C0 th


private theorem flatMap_index_parent {X Y : Type*} (g : X → List Y) (u : List X) (j : ℕ)
    (hj : j < (u.flatMap g).length) :
    ∃ i, ∃ hi : i < u.length, ∃ r < (g u[i]).length,
      j = ((u.take i).flatMap g).length+r := by
  induction u generalizing j with
  | nil => simp at hj
  | cons a u ih =>
    by_cases h : j < (g a).length
    · exact ⟨0,by simp,j,h,by simp⟩
    · have tail : j-(g a).length < (u.flatMap g).length := by
        simp only [List.flatMap_cons,List.length_append] at hj
        omega
      obtain ⟨i,hi,r,hr,eq⟩ := ih _ tail
      refine ⟨i+1,Nat.succ_lt_succ hi,r,hr,?_⟩
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append]
      omega

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- Every new mismatched occurrence has an actual mismatched
parent. The common descendants are removed before charging the
rebuild, with their literal global indices preserved. -/
theorem pisot_unmatched_fine_occurrence_has_unmatched_parent
    (sigma : PisotSpec.Subst 4) (b : Cover) (u v : List Axis) (same : u.length = v.length)
    (k j : ℕ) (hj : j < (u.flatMap (sigma.iter k)).length)
    (diff : exchangeOccurrence ((sigma.mat^k).mulVec b) (u.flatMap (sigma.iter k)) j ≠
      exchangeOccurrence ((sigma.mat^k).mulVec b) (v.flatMap (sigma.iter k)) j) :
    ∃ i, ∃ hi : i < u.length, ∃ r < (sigma.iter k u[i]).length,
      j = ((u.take i).flatMap (sigma.iter k)).length+r ∧
      exchangeOccurrence b u i ≠ exchangeOccurrence b v i := by
  obtain ⟨i,hi,r,hr,eq⟩ := flatMap_index_parent (sigma.iter k) u j hj
  refine ⟨i,hi,r,hr,eq,fun common => ?_⟩
  apply diff
  rw [eq]
  exact (pisot_shared_occurrence_refines_exactly sigma b u v i k hi (same ▸ hi) common).2 r hr


private theorem density_odds_discrepancy (d x y : ℝ) (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    d * abs (abs ((d-x)/(d+x)) - abs ((d-y)/(d+y))) ≤ 2*|x-y| := by
  have px := add_pos_of_pos_of_nonneg hd hx
  have py := add_pos_of_pos_of_nonneg hd hy
  have a : (d-x)/(d+x)-(d-y)/(d+y) = (2*d*(y-x))/((d+x)*(d+y)) := by
    field_simp [px.ne',py.ne']
    ring
  refine (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hd.le).trans ?_
  rw [a,abs_div,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hd.le),
    abs_of_pos (mul_pos px py),abs_sub_comm y x,← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos px py)).mpr
  have h := mul_le_mul (show d ≤ d+x by linarith only [hx])
    (show d ≤ d+y by linarith only [hy]) hd.le px.le
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 2*|x-y| by positivity)]

private theorem density_abs_sub_eq_two_losses (d q : ℝ) :
    |d-q| = (d-min d q)+(q-min d q) := by
  rcases le_total d q with h|h
  · rw [min_eq_left h,sub_self,zero_add,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,sub_self,add_zero,abs_of_nonneg (sub_nonneg.mpr h)]

/-- Compare the native odds of two masks against a weight that
records the already settled data. The difference is paid by the
physical edit of their changed addresses on the original law.
The likelihoods here use the entire undivided actions. -/
theorem held_framed_mask_odds_change_le_retained_loss {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (E F : Finset (PinnedLink N a n))
    (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z)
    (holdE : ∀ z, W (exchangeHeldFramedLinks H U E z) = W z)
    (holdF : ∀ z, W (exchangeHeldFramedLinks H U F z) = W z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    (∫ z, W z*abs (abs (contourOdds (A E z))-abs (contourOdds (A F z))) ∂μ) ≤
      4*(∫ z,W z*(1-min 1 (Real.exp (-A (E ∆ F) z))) ∂μ) := by
  intro μ A
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let d (z : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
  let T G := exchangeHeldFramedLinks H U G
  let Δ := E ∆ F
  have dpos (z) : 0 < d z := pinned_direct_history_density_pos hβ z.1 z.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have preserve (G) : MeasurePreserving (T G) base base :=
    exchange_held_framed_links_preserving hβ H U Um G
  have onD : Disjoint Δ H := (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have freeD (e : Tile a n) : (0,e) ∉ Δ := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun t => ef e t.1) (fun t => ff e t.1)
  have composition (z) : T Δ (T E z) = T F z := by
    change exchangeHeldFramedLinks H U Δ (exchangeHeldFramedLinks H U E z) = _
    rw [exchange_held_framed_links_symmDiff H U Δ E onD eH]
    simp only [Δ,T,symmDiff_symmDiff_self']
  have comp' (z) : T E (T F z) = T Δ z := exchange_held_framed_links_symmDiff H U E F eH fH z
  have hd (z) : W (T Δ z) = W z := by rw [← comp',holdE,holdF]
  have rev (z) : T Δ (T Δ z) = z := exchange_held_framed_links_involutive H U Δ onD z
  have dtB (G) : BM (fun z => d (T G z)) := Replica.bm_comp db (preserve G).measurable
  have ratio (G) (gH : Disjoint G H) (free : ∀ e : Tile a n, (0,e) ∉ G) (z) :
      contourOdds (A G z) = (d z-d (T G z))/(d z+d (T G z)) := by
    have eq : Real.exp (-A G z) = d (T G z)/d z := (eq_div_iff (dpos z).ne').mpr
      (held_framed_mask_density hβ H U G gH free z).symm
    rw [contourOdds,eq]
    field_simp [(dpos z).ne',show d z+d (T G z) ≠ 0 from (add_pos (dpos z) (dpos _)).ne']
  let q G (z : PairedHistory N a n) := |contourOdds (A G z)|
  have qB (G) : BM (q G) := by
    have a := held_framed_mask_action_bm hβ H U Um G
    refine ⟨(continuous_contourOdds.measurable.comp a.1).abs,1,fun z => ?_⟩
    change abs (abs (contourOdds (A G z))) ≤ 1
    rw [abs_abs]
    exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have diffB : BM (fun z => |q E z-q F z|) := by
    have b := (qB E).sub (qB F)
    obtain ⟨Q,hQ⟩ := b.2
    exact ⟨b.1.abs,Q,by simpa only [abs_abs] using hQ⟩
  have point (z : PairedHistory N a n) :
      d z*(W z*|q E z-q F z|) ≤ 2*(W z*|d (T E z)-d (T F z)|) := by
    have h := density_odds_discrepancy (d z) (d (T E z)) (d (T F z))
      (dpos z) (dpos _).le (dpos _).le
    unfold q
    rw [ratio E eH ef z,ratio F fH ff z]
    linarith only [mul_le_mul_of_nonneg_left h (w0 z)]
  have altB (G J) : BM (fun z => W z*|d (T G z)-d (T J z)|) := by
    have t := (dtB G).sub (dtB J)
    obtain ⟨C,hC⟩ := t.2
    have t' : BM (fun z => |d (T G z)-d (T J z)|) := ⟨t.1.abs,C,by simpa only [abs_abs] using hC⟩
    exact wb.mul t'
  let g (z : PairedHistory N a n) := W z*|d z-d (T Δ z)|
  have gb : BM g := by
    have t := db.sub (dtB Δ)
    obtain ⟨C,hC⟩ := t.2
    have h : BM (fun z => |d z-d (T Δ z)|) := ⟨t.1.abs,C,by simpa only [abs_abs] using hC⟩
    exact wb.mul h
  have rectification : (∫ z,W z*|d (T E z)-d (T F z)| ∂base) = ∫ z,g z ∂base := by
    have h (z) : W z*|d (T E z)-d (T F z)| = g (T E z) := by
      unfold g
      rw [holdE,composition]
    simp_rw [h]
    rw [← integral_map (preserve E).measurable.aemeasurable gb.1.aestronglyMeasurable,
      (preserve E).map_eq]
  let loss (z : PairedHistory N a n) := W z*(d z-min (d z) (d (T Δ z)))
  have lb : BM loss := by
    have minB : BM (fun z => min (d z) (d (T Δ z))) := by
      obtain ⟨C,hC⟩ := db.2
      refine ⟨db.1.min (dtB Δ).1,C,fun z => ?_⟩
      rw [abs_of_nonneg (le_min (dpos _).le (dpos _).le)]
      exact (min_le_left _ _).trans ((le_abs_self _).trans (hC z))
    exact wb.mul (db.sub minB)
  have dsplit (z) : g z = loss z+loss (T Δ z) := by
    change W z*|d z-d (T Δ z)| =
      W z*(d z-min (d z) (d (T Δ z)))+W (T Δ z)*(d (T Δ z)-min (d (T Δ z)) (d (T Δ (T Δ z))))
    rw [density_abs_sub_eq_two_losses,hd,rev,min_comm (d (T Δ z)),mul_add]
  have sum : (∫ z,g z ∂base) = 2*(∫ z,loss z ∂base) := by
    simp_rw [dsplit]
    rw [integral_add (f := loss) (g := fun z => loss (T Δ z)) lb.int
      (Replica.bm_comp lb (preserve Δ).measurable).int,
      ← integral_map (preserve Δ).measurable.aemeasurable lb.1.aestronglyMeasurable,
      (preserve Δ).map_eq,two_mul]
  have defB : BM (fun z => 1-min 1 (Real.exp (-A Δ z))) :=
    (BM.const 1).sub (held_mask_acceptance_bm hβ H U Um Δ)
  have lt (z : PairedHistory N a n) : loss z = d z*(W z*(1-min 1 (Real.exp (-A Δ z)))) := by
    have eq : d (T Δ z) = Real.exp (-A Δ z)*d z :=
      held_framed_mask_density hβ H U Δ onD freeD z
    unfold loss
    have m : min (d z) ((Real.exp (-A Δ z))*d z) = d z*min 1 (Real.exp (-A Δ z)) := by
      rw [mul_min_of_nonneg _ _ (dpos z).le,mul_one,mul_comm (d z)]
    rw [eq,m]
    ring
  have left := integral_mono (μ := base) ((db.mul (wb.mul diffB)).int)
    ((altB E F).int.const_mul 2) point
  change _ ≤ ∫ z,2*(W z*|d (T E z)-d (T F z)|) ∂base at left
  rw [integral_const_mul,rectification,sum,← native_integral_eq_reference hβ (wb.mul diffB)] at left
  have right : (∫ z,loss z ∂base) =
      ∫ z,W z*(1-min 1 (Real.exp (-A Δ z))) ∂μ := by
    simp_rw [lt]
    exact (native_integral_eq_reference hβ (wb.mul defB)).symm
  exact left.trans_eq (by rw [right]; ring)

end
end Foundations.Substitutions.WilsonTick
