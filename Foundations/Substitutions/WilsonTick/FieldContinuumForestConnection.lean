import Foundations.Substitutions.WilsonTick.FieldContinuumRecutReadout

/-! Match actual Wilson tree links before forming the active graph.
The relative frame can be read at the terminal cores because an
exchange fixes every recorded link that sets that frame. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- Place the two replicas in the common frame determined by the
actual parent occurrences of a recorded forest. -/
def HeldShellForest.frameHistories {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (w : PairedHistory N a n) : PairedHistory N a n :=
  repaintPairedHistory (F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm w).1)⁻¹ w

theorem HeldShellForest.measurable_frame_histories {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) : Measurable F.frameHistories := by
  let H := F.frameSupport
  let U := F.onFrameSupport.frame
  have fm := ((F.onFrameSupport.continuous_frame.measurable.comp (joinStationaryShell H).symm.measurable.fst)).inv
  have pm : Measurable (fun w : PairedHistory N a n =>
      pinnedStripRepaintPair (U ((joinStationaryShell H).symm w).1)⁻¹ w.1) :=
    pinned_strip_repaint_pair_continuous.measurable.comp (fm.prodMk measurable_fst)
  have qm : Measurable (fun w : PairedHistory N a n =>
      pinnedStripRepaint (U ((joinStationaryShell H).symm w).1)⁻¹ w.2) := by
    apply measurable_pi_lambda
    intro j
    exact pinned_strip_repaint_pair_continuous.measurable.comp
      (fm.prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact pm.prodMk qm

/-- In the native axial field a charge with a common forest root
is exactly the two-sheet chord of a closed, time-labelled return. -/
theorem HeldShellForest.off_tree_chord_eq_native_cycle {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (noWrapTime : N < n.val) (w : PairedHistory N a n)
    (v : {l // wilsonShellInterior B l})
    (roots : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2)) :
    let start := plane a 0 (F.rootVertex v.1.2.1)
    let path := F.nativeCycle v.1
    let z := F.frameHistories w
    let read := travel (HeldShellForest.nativeHistoryLinks w.1 w.2) start path
    stop start path = start ∧
      pinnedExchangeChord z.1 z.2 (v.1.1.succ,v.1.2) = ‖(Orient.lift read.1 : ℍ[ℝ])-Orient.lift read.2‖ := by
  intro start path z read
  obtain ⟨closed,eq⟩ := F.native_cycle_reads_based_link w.1 w.2 noWrapTime v roots
  change stop start path = start at closed
  refine ⟨closed,?_⟩
  have coord : ((joinStationaryShell B).symm w).1 =
      fun u : {l // wilsonShellInterior B l} => pinnedHistoryLink w.1 w.2 (u.1.1.succ,u.1.2) :=
    funext (shell_coordinate_read B w)
  have chord := F.frame_support_chord_eq_based w v
  rw [coord] at chord
  change read = _ at eq
  rw [← eq] at chord
  exact chord

/-- The active connection weight after deleting the agreed tree
occurrences from every native interaction. -/
def HeldShellForest.connectionOffTree {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (β : ℝ) (L D : Finset (PinnedLink N a n))
    (w : PairedHistory N a n) : ℝ :=
  let z := F.frameHistories w
  wilsonPinnedConnectionOffMatches β F.frameSupport L D z.1 z.2

private theorem HeldShellForest.bm_connection_off_tree {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) {β : ℝ} (hβ : 0 ≤ β) (L D : Finset (PinnedLink N a n)) :
    BM (F.connectionOffTree β L D) := by
  let C (z : PairedHistory N a n) :=
    wilsonPinnedConnectionOffMatches β F.frameSupport L D z.1 z.2
  have cm : Measurable C := (continuous_wilson_pinned_connection_off_matches hβ F.frameSupport L D).measurable
  have cap (z : PairedHistory N a n) : |C z| ≤ (1:ℝ) := by
    obtain ⟨lo,hi⟩ := wilson_pinned_connection_off_matches_bounds hβ F.frameSupport L D z.1 z.2
    change |wilsonPinnedConnectionOffMatches β F.frameSupport L D z.1 z.2| ≤ _
    rw [abs_of_nonneg lo]
    exact hi
  have cb : BM C := And.intro cm (Exists.intro (1:ℝ) cap)
  have composed := Replica.bm_comp cb F.measurable_frame_histories
  unfold HeldShellForest.connectionOffTree
  exact composed

private theorem undo_pinned_history_repaint (u : Thread SUtwo a n) (w : PairedHistory N a n) :
    repaintPairedHistory u (repaintPairedHistory u⁻¹ w) = w := by
  refine Prod.ext ?_ ?_
  · apply Prod.ext
    · rfl
    · change repaint a (repaint a w.1.2 u⁻¹) u = w.1.2
      simp [repaint_split]
  · funext j
    apply Prod.ext
    · rfl
    · change repaint a (repaint a (w.2 j).2 u⁻¹) u = (w.2 j).2
      simp [repaint_split]

/-- Tree addresses can be given either replica color after framing.
In particular the terminal core may be exchanged in its entirety
even though the physical records selecting the frame stay fixed. -/
theorem HeldShellForest.exchange_gives_full_color {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (E C : Finset (PinnedLink N a n))
    (free : Disjoint E F.frameSupport) (tree : C ⊆ F.frameSupport)
    (w : PairedHistory N a n) :
    let u := F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm w).1
    exchangeHeldFramedLinks F.frameSupport F.onFrameSupport.frame E w =
      (w.1,exchangeParentFramedHistory u (E ∪ C) w.2) := by
  classical
  intro u
  let z := F.frameHistories w
  have id := exchange_held_framed_links_in_frame F.frameSupport F.onFrameSupport.frame E free w
  change repaintPairedHistory u⁻¹ (exchangeHeldFramedLinks F.frameSupport F.onFrameSupport.frame E w) =
    (z.1,exchangePinnedHistory E z.2) at id
  have same : exchangePinnedHistory (E ∪ C) z.2 = exchangePinnedHistory E z.2 := by
    funext j
    apply Prod.ext <;> funext e
    all_goals
      by_cases he : (j.succ,e) ∈ E
      · simp [exchangePinnedHistory,Replica.exch,he]
      · by_cases hc : (j.succ,e) ∈ C
        · have hm := F.frameSupport_agrees w (j.succ,e) (tree hc)
          have equal : (z.2 j).1 e = (z.2 j).2 e := hm
          simp [exchangePinnedHistory,Replica.exch,he,hc,equal]
        · simp [exchangePinnedHistory,Replica.exch,he,hc]
  have restore := congrArg (repaintPairedHistory u) id
  rw [undo_pinned_history_repaint,← same] at restore
  refine restore.trans ?_
  apply Prod.ext
  · have pEq : (repaintPairedHistory u (repaintPairedHistory u⁻¹ w)).1 = w.1 :=
      congrArg (fun z : PairedHistory N a n => z.1) (undo_pinned_history_repaint u w)
    exact pEq
  · rfl

set_option maxHeartbeats 1100000 in
/-- The same stationary covariance can be integrated with only the
active graph off the matched tree, after choosing the frame using the
tree itself. All native Wilson factors remain in the measure. -/
theorem wilson_stationary_forest_connection_identity {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B) (L D : Finset (PinnedLink N a n))
    (parent : ∀ e : Tile a n, (0,e) ∈ L) (held : F.frameSupport ⊆ L)
    (G : PairedHistory N a n → ℝ) (Gb : BM G)
    (odd : ∀ E, Disjoint E L → D ⊆ E → ∀ w,
      G (exchangeHeldFramedLinks F.frameSupport F.onFrameSupport.frame E w) = -G w) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ w,G w ∂μ) = ∫ w,F.connectionOffTree β L D w*G w ∂μ := by
  intro μ
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ := (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let ref := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let _ : IsProbabilityMeasure ref := Measure.prod.instIsProbabilityMeasure (ρ.prod ρ)
    (Measure.pi fun _ : Fin N => ν.prod ν)
  let C := F.connectionOffTree β L D
  let d (w : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) w.1 w.2
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) N
  have cb : BM C := F.bm_connection_off_tree hβ L D
  have stationary (J : PairedHistory N a n → ℝ) (Jb : BM J) :
      (∫ w,J w ∂μ) = ∫ w,d w*J w ∂ref := by
    rw [wilson_stationary_pair_path_integral hβ Jb]
    exact (integral_prod _ ((db.mul Jb).int (μ := ref))).symm
  let T E := exchangeHeldFramedLinks F.frameSupport F.onFrameSupport.frame E
  have raw := wilson_pinned_connection_off_matches_integral hβ ref F.frameHistories F.measurable_frame_histories
    F.frameSupport L D (fun w v hv => F.frameSupport_agrees w v hv)
    (fun w v hv => by
      have h := (Finset.mem_filter.mp hv).2.1
      rcases v with ⟨s,e⟩
      change s = 0 at h
      subst s
      exact parent e)
    T (fun E _ => exchange_held_framed_links_preserving hβ F.frameSupport F.onFrameSupport.frame
      F.onFrameSupport.continuous_frame.measurable E)
    (fun E he w => by
      unfold HeldShellForest.frameHistories
      rw [show F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm (T E w)).1 =
        F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm w).1 from
        exchange_held_framed_links_frame F.frameSupport F.onFrameSupport.frame E w]
      exact exchange_held_framed_links_in_frame _ _ _ (he.mono_right held) w)
    G Gb odd
  have d_eq (w : PairedHistory N a n) : d (F.frameHistories w) = d w :=
    pinned_strip_repaint_density hβ (F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm w).1)⁻¹ w.1 w.2
  change (∫ w,d (F.frameHistories w)*G w ∂ref) = ∫ w,d (F.frameHistories w)*(C w*G w) ∂ref at raw
  simp_rw [d_eq] at raw
  exact (stationary G Gb).trans (raw.trans (stationary (fun w => C w*G w) (cb.mul Gb)).symm)

private theorem forest_recorded_core_member (sigma : PisotSpec.Subst 4) (m : ℕ)
    (t : Cover) (b : Row a n) (nf : Side) (Nf : ℕ) (s : Fin (N+1))
    (S : Finset (Tile a n)) (e : Tile a n) (he : e ∈ S) (l : Edge (Site nf))
    (hl : l ∈ returnReadLinks (refinedWilsonCoreRoute sigma m t b nf (s,e)).1
      (refinedWilsonCoreRoute sigma m t b nf (s,e)).2)
    (space : l.2 ≠ a) (time : (l.1 a).val < Nf+1) :
    wilsonFineHistoryAddress l space time ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf s S := by
  refine Finset.mem_biUnion.mpr ⟨e,he,?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,space,time,rfl⟩

set_option maxHeartbeats 1000000 in
/-- The actual physical covariance can use a relative forest frame
from the terminal core. Only connections through links still
unmatched in that frame carry the signed readout. -/
theorem refined_wilson_covariance_le_connection_off_terminal_tree {β Df Dg : ℝ} (hβ : 0 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n) (direction : Flat a)
    (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (s u : Fin (N+1))
    (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (parents : ∀ e : Tile a nf, (0,e) ∉ refinedWilsonSliceCoreSupport sigma m t b nf Nf u D)
    (sep : Disjoint (refinedWilsonSliceCoreSupport sigma m t b nf Nf s S)
      (refinedWilsonSliceCoreSupport sigma m t b nf Nf u D))
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g) (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor) :
    let L := (pinnedSliceContour (0 : Fin (Nf+1)) Finset.univ ∪
      refinedWilsonSliceCoreSupport sigma m t b nf Nf s S) ∪ K.frameSupport
    let E := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D \ K.frameSupport
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(∫ w,K.connectionOffTree β L E w ∂wilsonStationaryPairPathLaw β Nf) := by
  classical
  intro L E
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ Nf
  let H := K.frameSupport
  let U := K.onFrameSupport.frame
  let B := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
  let C := K.connectionOffTree β L E
  let F := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
  have cb : BM C := K.bm_connection_off_tree hβ L E
  have Fbm : BM F := refined_wilson_pair_readout_bm sigma m t b s u f g fb gb
  have common (e : Tile a nf) : (0,e) ∈ L := Finset.mem_union_left _
    (Finset.mem_union_left _ ((mem_pinned_slice_contour _ _ _ _).mpr ⟨rfl,Finset.mem_univ e⟩))
  have held : H ⊆ L := Finset.subset_union_right
  have odd (R : Finset (PinnedLink Nf a nf)) (left : Disjoint R L) (right : E ⊆ R)
      (w : PairedHistory Nf a nf) : F (exchangeHeldFramedLinks H U R w) = -F w := by
    let all := R ∪ (B ∩ H)
    let frame := U ((joinStationaryShell H).symm w).1
    have shape : exchangeHeldFramedLinks H U R w = (w.1,exchangeParentFramedHistory frame all w.2) :=
      K.exchange_gives_full_color R (B ∩ H) (left.mono_right held) Finset.inter_subset_right w
    rw [shape]
    have parent (e : Tile a nf) : (0,e) ∉ all := by
      intro he
      rcases Finset.mem_union.mp he with h|h
      · exact (Finset.disjoint_left.mp left) h (common e)
      · exact parents e (Finset.mem_inter.mp h).1
    apply refined_wilson_pair_readout_odd_under_parent_frame sigma m t b direction hn
      w.1 w.2 all parent frame s u S D srcChart endChart _ _ f g fLocal gLocal fInv gInv
    · intro e he core l hl space
      let time := recordSrc e he l hl
      let v := wilsonFineHistoryAddress l space time
      have source := forest_recorded_core_member sigma m t b nf Nf s S e he l hl space time
      have home : v ∈ L := Finset.mem_union_left _ (Finset.mem_union_right _ source)
      have kept : v ∈ Finset.univ \ all := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hm => ?_⟩
        rcases Finset.mem_union.mp hm with h|h
        · exact Finset.disjoint_left.mp left h home
        · exact Finset.disjoint_left.mp sep source (Finset.mem_inter.mp h).1
      exact ⟨time,⟨fun _ => rfl,fun _ => kept⟩⟩
    · intro e he core l hl space
      let time := recordEnd e he l hl
      let v := wilsonFineHistoryAddress l space time
      have terminal := forest_recorded_core_member sigma m t b nf Nf u D e he l hl space time
      have gone : v ∈ all := by
        by_cases h : v ∈ H
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨terminal,h⟩)
        · exact Finset.mem_union_left _ (right (Finset.mem_sdiff.mpr ⟨terminal,h⟩))
      exact ⟨time,⟨fun h => ((Finset.mem_sdiff.mp h).2 gone).elim,fun h => Bool.noConfusion h⟩⟩
  have eq := wilson_stationary_forest_connection_identity hβ K L E common held F Fbm odd
  have cov := refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb
  change (∫ w,F w ∂μ) = _ at cov
  change (∫ w,F w ∂μ) = ∫ w,C w*F w ∂μ at eq
  have estimate : |∫ w,C w*F w ∂μ| ≤ (Df*Dg)*(∫ w,C w ∂μ) := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((cb.mul Fbm).int.abs)
      (cb.int.const_mul (Df*Dg)) (fun w => ?_))
    have h0 : 0 ≤ C w := (wilson_pinned_connection_off_matches_bounds hβ H L E _ _).1
    have cap : |F w| ≤ Df*Dg := by
      dsimp only [F,refinedWilsonPairReadout]
      rw [abs_mul]
      exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0
    rw [abs_mul,abs_of_nonneg h0,mul_comm (Df*Dg)]
    exact mul_le_mul_of_nonneg_left cap h0
  rw [← eq,cov,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at estimate
  linarith only [estimate]

/-- Charge each terminal collar only for the crossings with an
unmatched address on each side in the terminal forest frame. -/
def HeldShellForest.terminalContourScore {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (β : ℝ) (M : ℕ) (w : PairedHistory N a n) : ℝ :=
  let z := F.frameHistories w
  pinnedOffMatchesContourScore β z.1 z.2 F.frameSupport (Finset.range M) (pinnedContourLayers (E \ F.frameSupport))

theorem HeldShellForest.bm_exp_terminal_contour_score {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) :
    BM (fun w => Real.exp (-F.terminalContourScore E β M w)) := by
  have con : Continuous (fun w : PairedHistory N a n =>
      pinnedOffMatchesContourScore β w.1 w.2 F.frameSupport (Finset.range M) (pinnedContourLayers (E \ F.frameSupport))) :=
    continuous_pinned_off_matches_contour_score hβ _ _ _
  have meas := con.measurable.comp F.measurable_frame_histories
  unfold Function.comp at meas
  have sm : Measurable (F.terminalContourScore E β M) := by
    unfold HeldShellForest.terminalContourScore
    exact meas
  refine ⟨sm.neg.exp,1,fun w => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (pinned_off_matches_contour_score_nonneg hβ _ _ _ _ _))


/-- Pair expense on one native collar off the terminal tree. -/
def HeldShellForest.terminalPairExpense {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) (β : ℝ) (j : ℕ) (w : PairedHistory N a n) : ℝ :=
  let z := F.frameHistories w
  ∑ i ∈ pinnedCutInteractionsOffMatches F.frameSupport (pinnedContourLayers (E \ F.frameSupport) j),
    pinnedOffMatchesPairCharge β z.1 z.2 F.frameSupport i

/-- A lower bound on the actual common weight in terms of native
products of two off-tree link discrepancies. -/
theorem HeldShellForest.terminal_score_ge_pair_expense {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) {β : ℝ} (hβ : 0 ≤ β) (M : ℕ)
    (noVac : ∀ j < M, (Sum.inl () : PinnedInteraction N a n) ∉
      pinnedCutInteractionsOffMatches F.frameSupport (pinnedContourLayers (E \ F.frameSupport) j))
    (w : PairedHistory N a n) :
    (∑ j ∈ Finset.range M,Real.exp (-F.terminalPairExpense E β j w)) ≤ F.terminalContourScore E β M w :=
  pinned_off_matches_contour_score_ge_pair_charges hβ (F.frameHistories w).1 (F.frameHistories w).2
    F.frameSupport (fun v hv => F.frameSupport_agrees w v hv) (Finset.range M)
    (pinnedContourLayers (E \ F.frameSupport)) (fun j hj => noVac j (Finset.mem_range.mp hj))

/-- The mean off-tree pair expense gives a quantitative lower bound
on the accumulated common weight, for the original sampled history. -/
theorem HeldShellForest.terminal_score_ge_exp_mean_pair_expense {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (E : Finset (PinnedLink N a n)) {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) (M0 : 0 < M)
    (noVac : ∀ j < M, (Sum.inl () : PinnedInteraction N a n) ∉
      pinnedCutInteractionsOffMatches F.frameSupport (pinnedContourLayers (E \ F.frameSupport) j))
    (w : PairedHistory N a n) :
    let mean := (∑ j ∈ Finset.range M,F.terminalPairExpense E β j w)/(M:ℝ)
    (M:ℝ)*Real.exp (-mean) ≤ F.terminalContourScore E β M w := by
  intro mean
  let x j := F.terminalPairExpense E β j w
  have m0 : 0 < (M:ℝ) := by exact_mod_cast M0
  have pt (j : ℕ) : Real.exp (-mean)*(1+mean-x j) ≤ Real.exp (-x j) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (mean-x j)) (Real.exp_pos (-mean)).le
    rw [← Real.exp_add,show -mean+(mean-x j) = -x j by ring] at h
    simpa only [show mean-x j+1 = 1+mean-x j by ring] using h
  have sum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range M) => pt j)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at sum
  have total : mean*(M:ℝ) = ∑ j ∈ Finset.range M,x j :=
    div_mul_cancel₀ _ m0.ne'
  rw [← total,show (M:ℝ)*(1+mean)-mean*(M:ℝ) = M by ring,mul_comm] at sum
  exact sum.trans (F.terminal_score_ge_pair_expense E hβ M noVac w)

private theorem pinned_contour_layers_base_subset
    {A B : Finset (PinnedLink N a n)} (sub : A ⊆ B) (j : ℕ) :
    pinnedContourLayers A j ⊆ pinnedContourLayers B j := by
  classical
  induction j with
  | zero => exact sub
  | succ j ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact Finset.mem_union_left _ (ih h)
    · obtain ⟨_,i,hi,x,hx,has⟩ := Finset.mem_filter.mp h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,x,hx,ih has⟩)


/-- The entire native collar stays inside the enlarged spatial box.
This also applies to interactions reached away from the chart. -/
theorem pinned_contour_layers_spatial_box
    (E : Finset (PinnedLink N a n)) (b : Row a n) (radius endTime : ℕ)
    (seed : ∀ v ∈ E, WilsonRowBox b radius v.2.1)
    (time : ∀ v ∈ E, v.1.val ≤ endTime) (j : ℕ) (room : endTime+j ≤ N) :
    ∀ v ∈ pinnedContourLayers E j, WilsonRowBox b (radius+j) v.2.1 := by
  classical
  have mono {r s : ℕ} {x : Row a n} (le : r ≤ s)
      (h : WilsonRowBox b r x) : WilsonRowBox b s x := by
    obtain ⟨z,hz,eq⟩ := h
    exact ⟨z,fun i => (hz i).trans (by exact_mod_cast le),eq⟩
  induction j with
  | zero =>
    intro v hv
    simpa only [Nat.add_zero] using seed v hv
  | succ j ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with old|fresh
    · exact mono (by omega) (ih (by omega) v old)
    · obtain ⟨_,i,hv',u,hu',hu⟩ := Finset.mem_filter.mp fresh
      have ordinary : i ≠ .inl () := by
        intro eq
        subst i
        obtain ⟨e,_,he⟩ := Finset.mem_image.mp hu'
        have atEnd : u.1 = Fin.last N := (congrArg Prod.fst he).symm
        obtain ⟨w,hw,huTime,_⟩ := pinned_contour_layers_time_witness E j u hu
        rw [atEnd,Fin.val_last] at huTime
        have := time w hw
        omega
      obtain ⟨d,cap,eq⟩ := pinned_local_interaction_row_displacement ordinary hu' hv'
      exact wilson_row_box_local_step (ih (by omega) u hu) d cap eq

/-- The lower corner of a faithful integer box keeps every positive
edge based in the box away from the torus seam. -/
theorem wilson_row_box_nonwrapping_of_width (b : Row a n) (r : ℕ)
    (thin : 2*r+1 < n.val) {x : Row a n} (box : WilsonRowBox b r x) (i : Flat a) :
    (x i-(b i-(r : Per n))).val+1 < n.val := by
  obtain ⟨z,cap,h⟩ := box
  let p := (z i+(r:ℤ)).toNat
  have h₁ : 0 ≤ z i+(r:ℤ) := by linarith only [(abs_le.mp (cap i)).1]
  have h₂ : p ≤ 2*r := by
    have hi := (abs_le.mp (cap i)).2
    omega
  have zp : (p:ℤ) = z i+(r:ℤ) := Int.toNat_of_nonneg h₁
  have cast : x i-(b i-(r : Per n)) = (p : Per n) := by
    rw [h]
    have val := congrArg (fun u : ℤ => (u : Per n)) zp
    simp only [Int.cast_natCast,Int.cast_add,Pi.add_apply] at val ⊢
    rw [val]
    abel
  rw [cast,ZMod.val_natCast_of_lt (by omega : p < n.val)]
  omega

set_option maxHeartbeats 1200000 in
/-- The terminal comparison is paid by successive disjoint
collars of the recorded terminal core, after deleting its exact
forest matches. The forest and all its addresses are chosen before
drawing the histories. The frame is then read on those addresses. -/
theorem pisot_refined_wilson_covariance_le_terminal_forest_score
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell)
    (b : Row a n) (hn : 2 ≤ n.val) (direction : Flat a)
    (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df) (Dg0 : 0 ≤ Dg)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    ∃ speed offset : ℝ, 0 < speed ∧ 0 ≤ offset ∧ ∀ u : Fin (N+1), ∃ K, ∀ m ≥ K,
      ∀ M : ℕ, (M:ℝ) < ((u.val:ℝ)*speed-offset)*lambda^m →
      ∃ (t : Cover) (limit : ℕ), ∀ (nf : Side) (Nf : ℕ), limit < nf.val → limit ≤ Nf →
        let E := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
        ∃ (K : HeldShellForest (pinnedContourLayers E M)) (origin : Row a nf),
          (∀ v ∈ E, v.1.val+M ≤ Nf) ∧
          (∀ v ∈ pinnedContourLayers E M, ∀ i : Flat a,
            (v.2.1 i-origin i).val+1 < nf.val) ∧
          (∀ k < M, ∀ i ∈ pinnedCutInteractionsOffMatches K.frameSupport
              (pinnedContourLayers (E \ K.frameSupport) k),
            ∀ v ∈ pinnedInteractionSupport i,
              v ∈ pinnedContourLayers E M ∧ v.1 ≠ 0 ∧
                K.rootVertex v.2.1 = K.rootVertex (forward a v.2.1 v.2.2)) ∧
          (∀ k < M, (Sum.inl () : PinnedInteraction Nf a nf) ∉
            pinnedCutInteractionsOffMatches K.frameSupport
              (pinnedContourLayers (E \ K.frameSupport) k)) ∧
          ∀ {β : ℝ}, 0 ≤ β →
            |refinedWilsonCovariance β sigma m t b nf Nf 0 u f g| ≤
              (Df*Dg)/2*(∫ w,Real.exp (-K.terminalContourScore E β M w)
                ∂wilsonStationaryPairPathLaw β Nf) := by
  classical
  obtain ⟨speed,offset,speed0,offset0,gap⟩ :=
    pisot_refined_wilson_core_time_gap_at_scale (N := N) sigma pisot irreducible lengths b S D
  refine ⟨speed,offset,speed0,offset0,fun u => ?_⟩
  obtain ⟨K,separate⟩ := gap u
  refine ⟨K,fun m hm M hM => ?_⟩
  obtain ⟨t,B,placed⟩ := separate m hm M hM
  let V : Finset (PinnedLink N a n) := S.image (fun e => (0,e)) ∪ D.image (fun e => (u,e))
  let chart := pisotRefinedCoverEdges sigma m (wilsonRefinedChartEdges b V)
  let width := chart.sup (fun x => (Finset.univ : Finset (Flat a)).sup (fun d => ((t+x.1) d.val).natAbs))
  refine ⟨t,max (B+M+1) (2*(width+M)+1),fun nf Nf hn' hN => ?_⟩
  intro E
  have room := (le_max_left (B+M+1) (2*(width+M)+1)).trans hN
  have thin := (le_max_right (B+M+1) (2*(width+M)+1)).trans_lt hn'
  obtain ⟨recorded,_,recordSrc,recordEnd,gapTime⟩ := placed nf B (by omega) le_rfl
  let S₀ := refinedWilsonSliceCoreSupport (N := N) sigma m t b nf Nf 0 S
  let A := pinnedSliceContour (0 : Fin (Nf+1)) (Finset.univ : Finset (Tile a nf)) ∪ S₀
  have window (v : PinnedLink Nf a nf) (hv : v ∈ E) : M < v.1.val ∧ v.1.val < B := by
    obtain ⟨e,he,hcore⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨l,hl,sl,time,rfl⟩ := (Finset.mem_filter.mp hcore).2
    obtain ⟨x,_,hx,eq⟩ := refined_wilson_core_read_cover sigma m t b nf
      (S.image (fun e => (0,e)) ∪ D.image (fun e => (u,e))) (u,e)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)) l hl
    change M < (l.1 a).val ∧ (l.1 a).val < B
    rw [eq]
    exact recorded x hx
  have seedBox (v : PinnedLink Nf a nf) (hv : v ∈ E) :
      WilsonRowBox (0 : Row a nf) width v.2.1 := by
    obtain ⟨e,he,hcore⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨l,hl,sl,time,rfl⟩ := (Finset.mem_filter.mp hcore).2
    obtain ⟨x,_,hx,eq⟩ := refined_wilson_core_read_cover sigma m t b nf
      V (u,e) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)) l hl
    refine ⟨fun i => (t+x.1) i.val,fun i => ?_,?_⟩
    · have cap := (Finset.le_sup (f := fun d : Flat a => ((t+x.1) d.val).natAbs)
        (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun x : Edge Cover =>
          (Finset.univ : Finset (Flat a)).sup (fun d => ((t+x.1) d.val).natAbs)) hx)
      have capInt : (((t+x.1) i.val).natAbs:ℤ) ≤ (width:ℤ) := by exact_mod_cast cap
      simpa only [Int.natCast_natAbs] using capInt
    · funext i
      change l.1 i.val = 0+(((t+x.1) i.val : ℤ) : Per nf)
      rw [eq]
      simp [exchangeTorusSite]
  let origin : Row a nf := fun _ => 0-((width+M : ℕ) : Per nf)
  have nowrap (v : PinnedLink Nf a nf) (hv : v ∈ pinnedContourLayers E M) (i : Flat a) :
      (v.2.1 i-origin i).val+1 < nf.val :=
    wilson_row_box_nonwrapping_of_width 0 (width+M) thin
      (pinned_contour_layers_spatial_box E 0 width B seedBox
        (fun x hx => (window x hx).2.le) M (by omega) v hv) i
  have newTime (l : PinnedLink Nf a nf) (hl : l ∈ A)
      (r : PinnedLink Nf a nf) (hr : r ∈ E) : l.1.val+M < r.1.val := by
    rcases Finset.mem_union.mp hl with h|h
    · have h₀ := ((mem_pinned_slice_contour _ _ _ _).mp h).1
      simpa only [h₀,Fin.val_zero,zero_add] using (window r hr).1
    · obtain ⟨e,he,hle⟩ := Finset.mem_biUnion.mp h
      obtain ⟨f,hf,hrf⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨x,hx,sx,tx,rfl⟩ := (Finset.mem_filter.mp hle).2
      obtain ⟨y,hy,sy,ty,rfl⟩ := (Finset.mem_filter.mp hrf).2
      exact gapTime e he f hf x hx y hy
  have sep : Disjoint S₀ E := by
    refine Finset.disjoint_left.mpr fun v hv he => ?_
    have gap := newTime v (Finset.mem_union_right _ hv) v he
    omega
  have parents (e : Tile a nf) : (0,e) ∉ E := by
    intro h
    have early := (window (0,e) h).1
    exact Nat.not_lt_zero _ early
  let anchor := pinnedContourLayers E M
  obtain ⟨K,_,roots,_⟩ := held_shell_forest_on_with_depth_bound anchor anchor (fun _ h => h) (by omega)
  let H := K.frameSupport
  let D₀ := E \ H
  have charged (k : ℕ) (hk : k < M) (i : PinnedInteraction Nf a nf)
      (hi : i ∈ pinnedCutInteractionsOffMatches H (pinnedContourLayers D₀ k))
      (v : PinnedLink Nf a nf) (hv : v ∈ pinnedInteractionSupport i) :
      v ∈ anchor ∧ v.1 ≠ 0 ∧ K.rootVertex v.2.1 = K.rootVertex (forward a v.2.1 v.2.2) := by
    obtain ⟨_,⟨x,hx,inLayer⟩,_⟩ := Finset.mem_filter.mp hi
    have atDepth : v ∈ pinnedContourLayers E (k+1) := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hv,x,(Finset.mem_sdiff.mp hx).1,
        pinned_contour_layers_base_subset Finset.sdiff_subset k inLayer⟩)
    have inside : v ∈ anchor := pinned_contour_layers_mono E hk atDepth
    refine ⟨inside,?_⟩
    rcases v with ⟨s,e⟩
    rcases Fin.eq_zero_or_eq_succ s with h|⟨j,h⟩
    · subst s
      obtain ⟨z,hz,_,early⟩ := pinned_contour_layers_time_witness E M (0,e) inside
      have h := (window z hz).1
      simp only [Fin.val_zero,zero_add] at early
      omega
    · subst s
      exact ⟨Fin.succ_ne_zero _,roots (j,e) inside⟩
  have noVac (k : ℕ) (hk : k < M) :
      (Sum.inl () : PinnedInteraction Nf a nf) ∉ pinnedCutInteractionsOffMatches H (pinnedContourLayers D₀ k) := by
    intro h
    apply pinned_vacuum_off_contour (pinnedContourLayers D₀ k) (Or.inr (fun e he => ?_))
      (pinned_cut_off_matches_subset _ _ h)
    obtain ⟨v,hv,upper, _⟩ := pinned_contour_layers_time_witness D₀ k (Fin.last Nf,e) he
    simp only [Fin.val_last] at upper
    have bound := (window v (Finset.mem_sdiff.mp hv).1).2
    omega
  have late (v : PinnedLink Nf a nf) (hv : v ∈ E) : v.1.val+M ≤ Nf := by
    have hi := (window v hv).2
    omega
  refine ⟨K,origin,late,nowrap,charged,noVac,fun {β} hβ => ?_⟩
  let L := A ∪ H
  let R (k : ℕ) := Finset.univ \ (pinnedContourLayers D₀ k \ H)
  have left (k : ℕ) (hk : k ∈ Finset.range M) : L ⊆ R k := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => ?_⟩
    obtain ⟨inside,off⟩ := Finset.mem_sdiff.mp hh
    obtain ⟨x,hx,_,time⟩ := pinned_contour_layers_time_witness D₀ k v inside
    have diff := newTime v ((Finset.mem_union.mp hv).resolve_right off) x (Finset.mem_sdiff.mp hx).1
    have hk' := Finset.mem_range.mp hk
    omega
  have right (k : ℕ) (_ : k ∈ Finset.range M) : Disjoint D₀ (R k) := by
    refine Finset.disjoint_left.mpr fun v hv hry => ?_
    exact (Finset.mem_sdiff.mp hry).2
      (Finset.mem_sdiff.mpr ⟨pinned_contour_layers_mono D₀ (Nat.zero_le k) hv,(Finset.mem_sdiff.mp hv).2⟩)
  have cutEq (k : ℕ) : pinnedCutInteractionsOffMatches H (R k) =
      pinnedCutInteractionsOffMatches H (pinnedContourLayers D₀ k) :=
    pinned_cut_off_matches_complement _ _
  have apart (j : ℕ) (_ : j ∈ Finset.range M) (k : ℕ) (_ : k ∈ Finset.range M) (ne : j ≠ k) :
      Disjoint (pinnedCutInteractionsOffMatches H (R j)) (pinnedCutInteractionsOffMatches H (R k)) := by
    rw [cutEq,cutEq]
    exact (pinned_contour_layers_disjoint_cuts D₀ ne).mono
      (pinned_cut_off_matches_subset _ _) (pinned_cut_off_matches_subset _ _)
  have cov := refined_wilson_covariance_le_connection_off_terminal_tree hβ sigma m t b direction nf Nf hn
    (0 : Fin (N+1)) u S D srcChart endChart
    (fun e he l hl => ((recordSrc e he l hl).2.trans_le (by omega : B ≤ Nf)).trans (Nat.lt_succ_self _))
    (fun e he l hl => ((recordEnd e he l hl).trans_le (by omega : B ≤ Nf)).trans (Nat.lt_succ_self _))
    parents sep f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv K
  let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ Nf
  have pt (w : PairedHistory Nf a nf) :
      K.connectionOffTree β L D₀ w ≤ Real.exp (-K.terminalContourScore E β M w) := by
    have h := wilson_pinned_connection_off_matches_exp_contour_score hβ
      (K.frameHistories w).1 (K.frameHistories w).2 H L D₀ (Finset.range M) R left right apart
    simpa only [HeldShellForest.connectionOffTree,HeldShellForest.terminalContourScore,
      pinnedOffMatchesContourScore,cutEq] using h
  have weighted := integral_mono (μ := μ) (K.bm_connection_off_tree hβ L D₀).int
    (K.bm_exp_terminal_contour_score E hβ M).int pt
  exact cov.trans (mul_le_mul_of_nonneg_left weighted (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))

end
end Foundations.Substitutions.WilsonTick
