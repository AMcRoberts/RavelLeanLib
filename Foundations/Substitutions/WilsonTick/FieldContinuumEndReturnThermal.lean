import Foundations.Substitutions.WilsonTick.FieldContinuumEndFrames

/-! The native end forests are read at an anchor in their own collar.
The resulting receipt bound uses time differences within one collar. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators ENNReal Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ} {R : Finset (PinnedLink N a n)}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

/-- The held side of an end meets only its one-step time neighbourhood. -/
theorem stencil_end_held_time (S : Finset (Tile a n)) (s w : ℕ)
    {v : PinnedLink N a n}
    (hv : v ∈ pinnedHeldCollar (pinnedStencilStrip S s (s+w))ᶜ) :
    s ≤ v.1.val ∧ v.1.val ≤ s+w+1 := by
  classical
  obtain ⟨hit,_⟩ := Finset.mem_inter.mp hv
  obtain ⟨i,hi,hs⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨b,hb,hoff⟩ := (Finset.mem_filter.mp hi).2.2
  have h : b ∈ pinnedStencilStrip S s (s+w) := by simpa only [Finset.mem_compl,not_not] using hoff
  rcases b with ⟨j,e⟩
  have ⟨⟨lo,hi⟩,_⟩ := mem_pinned_stencil_strip.mp h
  have l := interaction_times_close i hb hs
  have r := interaction_times_close i hs hb
  change j.val ≤ v.1.val+1 at l
  change v.1.val ≤ j.val+1 at r
  omega

private theorem temporal_receipt_len (s : Fin (N+1)) (v : PinnedLink N a n) :
    (heldTemporalReceipts s v).length = s.val-v.1.val+(v.1.val-s.val) := by
  simp [heldTemporalReceipts]

private theorem HeldShellForest.path_receipt_len_le (F : HeldShellForest R)
    (s : Fin (N+1)) (w : ℕ)
    (span : ∀ x, F.depth x ≠ 0 → (heldTemporalReceipts s ((F.link x).1.succ,(F.link x).2)).length ≤ w)
    (x : Row a n) :
    (F.pathReceipts s x).length ≤ F.depth x*w := by
  induction h : F.depth x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hx : F.depth x = 0
    · simp [HeldShellForest.pathReceipts,hx]
    · rw [HeldShellForest.pathReceipts,dif_neg hx,List.length_append]
      have hprev := ih _ (h ▸ F.parent_lt x hx) _ rfl
      exact (add_le_add hprev (span x hx)).trans
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (h ▸ Nat.succ_le_of_lt (F.parent_lt x hx)))

private theorem HeldShellForest.spatial_cycle_len_le (F : HeldShellForest R)
    (v : WilsonFreeHistoryLink N a n) (K : ℕ) (dep : ∀ x, F.depth x ≤ K) :
    (F.spatialCycle v).length ≤ 2*K+1 := by
  have left := (F.spatial_path_length_le_depth v.2.1).trans (dep _)
  have right := (F.spatial_path_length_le_depth (forward a v.2.1 v.2.2)).trans (dep _)
  simp only [HeldShellForest.spatialCycle,List.length_append,List.length_singleton]
  have len : (reverse (F.spatialPath (forward a v.2.1 v.2.2))).length =
      (F.spatialPath (forward a v.2.1 v.2.2)).length := by simp [reverse]
  omega

/-- Each held return uses the same bounded window for all its
parent reads, including the final off-tree occurrence. -/
theorem stencil_end_member_receipt_len_le
    (S : Finset (Tile a n)) {s w : ℕ} (buffer : s+w < N) (K : ℕ)
    (F : HeldShellForest ((pinnedStencilStrip S s (s+w)) :
      Finset (PinnedLink N a n))ᶜ)
    (dep : ∀ x, F.depth x ≤ K)
    (parents : ∀ x, F.depth x ≠ 0 →
      ((F.link x).1.succ,(F.link x).2) ∈ pinnedHeldCollar ((pinnedStencilStrip S s (s+w))ᶜ))
    (v : {v // wilsonShellInterior ((pinnedStencilStrip S s (s+w))ᶜ) v})
    (member : (v.1.1.succ,v.1.2) ∈ pinnedHeldCollar ((pinnedStencilStrip S s (s+w))ᶜ))
    (root : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2)) :
    (F.memberReceipts ⟨s,by omega⟩ v.1).length ≤ (2*K+1)^2+(2*K+1)*(w+1) := by
  let j : Fin (N+1) := ⟨s,by omega⟩
  have len (u : PinnedLink N a n) (hu : u ∈ pinnedHeldCollar ((pinnedStencilStrip S s (s+w))ᶜ)) :
      (heldTemporalReceipts j u).length ≤ w+1 := by
    obtain ⟨lo,hi⟩ := stencil_end_held_time S s w hu
    rw [temporal_receipt_len]
    change s-u.1.val+(u.1.val-s) ≤ _
    omega
  have path (x : Row a n) : (F.pathReceipts j x).length ≤ K*(w+1) :=
    (F.path_receipt_len_le j (w+1) (fun y hy => len _ (parents y hy)) x).trans
      (Nat.mul_le_mul_right _ (dep x))
  have spatial : (F.spatialReceipts j v.1).length ≤ (2*K+1)^2 := by
    have h := (F.spatial_cycle_filling_bound (1,1) 0 v root).1
    rw [show (F.spatialReceipts j v.1).length = (F.spatialFillingCells v.1).length by
      simp [HeldShellForest.spatialReceipts]]
    exact h.trans (Nat.pow_le_pow_left (F.spatial_cycle_len_le v.1 K dep) 2)
  have temporal : (F.memberTemporalReceipts j v.1).length ≤ (2*K+1)*(w+1) := by
    unfold HeldShellForest.memberTemporalReceipts
    simp only [List.length_append]
    have l := path v.1.2.1
    have r := path (forward a v.1.2.1 v.1.2.2)
    have e := len _ member
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  exact (List.length_append.trans_le (Nat.add_le_add spatial temporal))

private theorem receipt_list_thermal_mean (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (L : List (HeldReturnReceipt N a n))
    (buffer : ∀ x ∈ L, ∀ t f, x = some (.inl (t,f)) → t.val < N) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    Integrable (fun z : PairedHistory N a n => (L.map (heldReturnReceiptPrice z.1 z.2)).sum) μ ∧
      β*(∫ z : PairedHistory N a n, (L.map (heldReturnReceiptPrice z.1 z.2)).sum ∂μ) ≤
        8*wilsonVacuumLocalThermalConstant a*(L.length:ℝ) := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  induction L with
  | nil => simp
  | cons r L ih =>
    obtain ⟨i,q⟩ := ih (fun x hx => buffer x (List.mem_cons_of_mem _ hx))
    have rI := (held_return_receipt_price_bm r).int (μ := μ)
    have hr := held_return_receipt_thermal_mean hn hβ r (buffer r (by simp))
    change β*(∫ z : PairedHistory N a n, heldReturnReceiptPrice z.1 z.2 r ∂μ) ≤ _ at hr
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    refine ⟨rI.add i,?_⟩
    rw [integral_add rI i,mul_add]
    linarith only [hr,q]

set_option maxHeartbeats 750000 in
/-- The actual off-tree read is thermally bounded by its local
receipts. The bound is independent of the position of the end, the
length of the common strip and the coupling parameter. -/
theorem stencil_end_based_return_thermal
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (buffer : s+w < N) (K : ℕ) (short : 2*K+1 < n.val)
    (F : HeldShellForest ((pinnedStencilStrip S s (s+w)) :
      Finset (PinnedLink N a n))ᶜ) (dep : ∀ x, F.depth x ≤ K)
    (parents : ∀ x, F.depth x ≠ 0 →
      ((F.link x).1.succ,(F.link x).2) ∈ pinnedHeldCollar ((pinnedStencilStrip S s (s+w))ᶜ))
    (v : {v // wilsonShellInterior ((pinnedStencilStrip S s (s+w))ᶜ) v})
    (member : (v.1.1.succ,v.1.2) ∈ pinnedHeldCollar ((pinnedStencilStrip S s (s+w))ᶜ))
    (root : F.rootVertex v.1.2.1 = F.rootVertex (forward a v.1.2.1 v.1.2.2)) :
    let C : ℕ := (2*K+1)^2+(2*K+1)*(w+1)
    β*(∫ z,heldBasedChordSq F v z ∂wilsonStationaryPairPathLaw β N) ≤
      32*(C:ℝ)^2*wilsonVacuumLocalThermalConstant a := by
  intro C
  let j : Fin (N+1) := ⟨s,by omega⟩
  let L := F.memberReceipts j v.1
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  have len : L.length ≤ C := stencil_end_member_receipt_len_le S buffer K F dep parents v member root
  have normal : signedReturnNormalWord (F.spatialCycle v.1) = [] := by
    apply signed_return_normal_word_empty_of_zero_displacement
    apply short_closed_return_zero_displacement (plane a 0 (F.rootVertex v.1.2.1))
    · exact (F.spatial_cycle_reads_based_link (1,1) 0 v root).1
    · exact (F.spatial_cycle_len_le v.1 K dep).trans_lt short
  have model (z : PairedHistory N a n) :
      heldBasedChordSq F v z ≤ 4*(L.length:ℝ)*(L.map (heldReturnReceiptPrice z.1 z.2)).sum := by
    have b := F.based_return_excess_sq_le_receipts z.1 z.2 j v root
    dsimp only at b
    rw [normal] at b
    simp only [travel,returnChord,sub_self,norm_zero,sub_zero,max_eq_right (norm_nonneg _)] at b
    unfold heldBasedChordSq
    let R : Finset (PinnedLink N a n) := (pinnedStencilStrip S s (s+w))ᶜ
    have reads : ((joinStationaryShell R).symm z).1 =
        (fun l : {l // wilsonShellInterior R l} => pinnedHistoryLink z.1 z.2 (l.1.1.succ,l.1.2)) :=
      funext (shell_coordinate_read R z)
    change ((returnChord _ _)^2 : ℝ) ≤ _
    change (returnChord (F.basedLink ((joinStationaryShell R).symm z).1 v).1
      (F.basedLink ((joinStationaryShell R).symm z).1 v).2)^2 ≤ _
    rw [reads]
    exact b
  have recorded (r : HeldReturnReceipt N a n) (hr : r ∈ L)
      (t : Fin (N+1)) (f : SmallFace a n) (eq : r = some (.inl (t,f))) :
      t.val < N := by
    rw [eq] at hr
    have here := held_member_spatial_receipt_time F j v.1 t f hr
    rw [here]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) buffer
  obtain ⟨int,therm⟩ := receipt_list_thermal_mean hn hβ L recorded
  have h := integral_mono_of_nonneg (μ := μ) (Eventually.of_forall (fun z => by
    unfold heldBasedChordSq
    positivity)) (int.const_mul (4*(L.length:ℝ))) (Eventually.of_forall model)
  simp only [integral_const_mul] at h
  have cap := mul_le_mul_of_nonneg_left h (zero_le_one.trans hβ)
  have heat := mul_le_mul_of_nonneg_left therm (show 0 ≤ 4*(L.length:ℝ) by positivity)
  have C0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  calc
    _ ≤ 32*(L.length:ℝ)^2*wilsonVacuumLocalThermalConstant a := by linarith only [cap,heat]
    _ ≤ _ := by
      gcongr

private def interactionSlots : PinnedInteraction N a n → List (PinnedLink N a n)
  | .inl _ => []
  | .inr (j,.inl e) => [(j.castSucc,e),(j.succ,e)]
  | .inr (j,.inr (.inl f)) => List.ofFn fun k => (j.castSucc,smallFaceMember f k)
  | .inr (j,.inr (.inr f)) => List.ofFn fun k => (j.succ,smallFaceMember f k)

private theorem interaction_slot_support (i : PinnedInteraction N a n) {v : PinnedLink N a n}
    (hv : v ∈ interactionSlots i) : v ∈ pinnedInteractionSupport i := by
  classical
  rcases i with _|⟨j,e|f|f⟩
  · simp [interactionSlots] at hv
  · simpa [interactionSlots,pinnedInteractionSupport] using hv
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hv
    apply Finset.mem_image.mpr
    refine ⟨_,?_,rfl⟩
    change smallFaceMember f k ∈
      ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),
        (forward a f.1 f.2.val.2,f.2.val.1),(f.1,f.2.val.2)} : Finset (Tile a n))
    fin_cases k <;> simp [smallFaceMember]
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hv
    apply Finset.mem_image.mpr
    refine ⟨_,?_,rfl⟩
    change smallFaceMember f k ∈
      ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),
        (forward a f.1 f.2.val.2,f.2.val.1),(f.1,f.2.val.2)} : Finset (Tile a n))
    fin_cases k <;> simp [smallFaceMember]

private theorem interaction_slots_len (i : PinnedInteraction N a n) :
    (interactionSlots i).length ≤ 4 := by
  rcases i with _|⟨j,e|f|f⟩ <;> simp [interactionSlots]

private theorem interaction_member_sum_slots (i : PinnedInteraction N a n) (c : PinnedLink N a n → ℝ) :
    pinnedInteractionMemberSum c i = ((interactionSlots i).map c).sum := by
  rcases i with _|⟨j,e|f|f⟩ <;>
    simp [pinnedInteractionMemberSum,interactionSlots,Fin.sum_univ_four,add_assoc]

private theorem sum_sq_le_length (L : List ℝ) :
    L.sum^2 ≤ (L.length:ℝ)*(L.map (fun x => x^2)).sum := by
  have indexed (f : ℝ → ℝ) : (∑ j : Fin L.length,f L[j]) = (L.map f).sum := by
    rw [← List.sum_ofFn]
    congr
    exact List.ofFn_getElem_eq_map L f
  have b := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin L.length => L[j])
  change (∑ j : Fin L.length, (id : ℝ → ℝ) L[j])^2 ≤ _ at b
  rw [indexed id,indexed (fun x => x^2),Finset.card_univ,Fintype.card_fin,List.map_id] at b
  exact b

/-- Chord at a native address after the static frame selected from
the held history has been applied. -/
def selectedHeldChord (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (v : PinnedLink N a n)
    (z : PairedHistory N a n) : ℝ :=
  let q := repaintPairedHistory (U ((joinStationaryShell R).symm z).1)⁻¹ z
  if v ∈ R then pinnedExchangeChord q.1 q.2 v else 0

/-- The chord of a changed address in a frame selected from the
fixed records of the sweep. -/
def framedMaskChord (T R : Finset (PinnedLink N a n))
    (U : ShellInteriorField T → Thread SUtwo a n) (v : PinnedLink N a n)
    (z : PairedHistory N a n) : ℝ :=
  let q := repaintPairedHistory (U ((joinStationaryShell T).symm z).1)⁻¹ z
  if v ∈ R then pinnedExchangeChord q.1 q.2 v else 0

theorem framed_mask_chord_sq_bm (T R : Finset (PinnedLink N a n))
    (U : ShellInteriorField T → Thread SUtwo a n) (Um : Measurable U)
    (v : PinnedLink N a n) : BM (fun z => (framedMaskChord T R U v z)^2) := by
  apply bm_of_selected_shell_frame T U Um
    (fun z => (if v ∈ R then pinnedExchangeChord z.1 z.2 v else 0)^2)
  by_cases h : v ∈ R
  · simp only [if_pos h]
    apply Continuous.pow _ 2
    let lift (u : SUtwo.El) := (Orient.lift u : ℍ[ℝ])
    have lc : Continuous lift := continuous_subtype_val.comp Orient.lift_cont
    have node (j : Fin (N+1)) : Continuous (fun z : PairedHistory N a n =>
        Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j) := by
      induction j using Fin.cases with
      | zero => exact continuous_fst
      | succ j => exact (continuous_apply j).comp continuous_snd
    unfold pinnedExchangeChord pinnedHistoryLink
    exact ((lc.comp ((continuous_apply v.2).comp (node v.1).snd)).sub
      (lc.comp ((continuous_apply v.2).comp (node v.1).fst))).norm
  · simp only [if_neg h]
    exact continuous_const

theorem selected_held_chord_sq_bm (R : Finset (PinnedLink N a n))
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (v : PinnedLink N a n) : BM (fun z => (selectedHeldChord R U v z)^2) :=
  framed_mask_chord_sq_bm R R U Um v

private abbrev heldSlotChord (F : HeldShellForest R) := selectedHeldChord R F.frame

private theorem held_slot_chord_sq_bm (F : HeldShellForest R) (v : PinnedLink N a n) :
    BM (fun z : PairedHistory N a n => (heldSlotChord F v z)^2) :=
  selected_held_chord_sq_bm R F.frame F.continuous_frame.measurable v

private theorem held_slot_chord_eq_based (F : HeldShellForest R)
    (v : {v // wilsonShellInterior R v}) (z : PairedHistory N a n) :
    (heldSlotChord F (v.1.1.succ,v.1.2) z)^2 = heldBasedChordSq F v z := by
  let x := ((joinStationaryShell R).symm z).1
  let y := ((joinStationaryShell R).symm z).2
  have e := held_shell_framed_occurrence_chord R F x y v
  dsimp only at e
  rw [show joinStationaryShell R (x,y) = z from (joinStationaryShell R).apply_symm_apply z] at e
  unfold heldSlotChord selectedHeldChord
  rw [if_pos v.2,e]
  rfl

private def interactionThermalReceipt : PinnedInteraction N a n → HeldReturnReceipt N a n
  | .inl _ => none
  | .inr (j,.inl e) => some (.inr (j,e))
  | .inr (j,.inr (.inl f)) => some (.inl (j.castSucc,f))
  | .inr (j,.inr (.inr f)) => some (.inl (j.succ,f))

private theorem interaction_price_eq_thermal_receipt (z : PairedHistory N a n)
    (i : PinnedInteraction N a n) :
    pinnedPairPlaquettePrice z.1 z.2 i = heldReturnReceiptPrice z.1 z.2 (interactionThermalReceipt i) := by
  rcases i with _|⟨j,e|f|f⟩
  · simp [pinnedPairPlaquettePrice,interactionThermalReceipt,heldReturnReceiptPrice,heldReturnReceiptPrices]
  all_goals rfl

theorem pinned_pair_plaquette_price_bm (i : PinnedInteraction N a n) :
    BM (fun z : PairedHistory N a n => pinnedPairPlaquettePrice z.1 z.2 i) := by
  simpa only [interaction_price_eq_thermal_receipt] using
    (held_return_receipt_price_bm (interactionThermalReceipt i))

private theorem stencil_end_no_vacuum (S : Finset (Tile a n)) {s w : ℕ} (buffer : s+w < N) :
    (.inl () : PinnedInteraction N a n) ∉
      pinnedCutInteractions ((pinnedStencilStrip S s (s+w))ᶜ) := by
  apply pinned_vacuum_off_contour
  left
  intro e
  apply Finset.mem_compl.mpr
  intro h
  have t := (mem_pinned_stencil_strip.mp h).1.2
  exact (not_le_of_gt buffer) t

private theorem stencil_end_fast_thermal (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (buffer : s+w < N) (i : PinnedInteraction N a n)
    (hi : i ∈ pinnedCutInteractions ((pinnedStencilStrip S s (s+w))ᶜ)) :
    β*(∫ z : PairedHistory N a n, pinnedPairPlaquettePrice z.1 z.2 i
      ∂wilsonStationaryPairPathLaw β N) ≤ 8*wilsonVacuumLocalThermalConstant a := by
  classical
  simp_rw [interaction_price_eq_thermal_receipt]
  apply held_return_receipt_thermal_mean hn hβ
  intro t f he
  rcases i with _|⟨j,e|g|g⟩
  · simp [interactionThermalReceipt] at he
  · simp [interactionThermalReceipt] at he
  · have h : j.castSucc = t := congrArg Prod.fst (Sum.inl.inj (Option.some.inj he))
    exact h ▸ j.isLt
  · have h : j.succ = t := congrArg Prod.fst (Sum.inl.inj (Option.some.inj he))
    obtain ⟨v,hv,off⟩ := (Finset.mem_filter.mp hi).2.2
    have on : v ∈ pinnedStencilStrip S s (s+w) := by simpa only [Finset.mem_compl,not_not] using off
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact h ▸ lt_of_le_of_lt (mem_pinned_stencil_strip.mp on).1.2 buffer

set_option maxHeartbeats 1200000 in
/-- Substitute the local return estimate into the actual native end
bill. The slow part uses only the held cycles on that end. The fast
part uses the thermal mean of the straddling plaquettes. -/
theorem stencil_end_native_bill_le
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (K : ℕ) (short : 2*K+1 < n.val)
    (F : HeldShellForest ((pinnedStencilStrip S s (s+w)) :
      Finset (PinnedLink N a n))ᶜ)
    (dep : ∀ x, F.depth x ≤ K)
    (parents : ∀ x, F.depth x ≠ 0 →
      ((F.link x).1.succ,(F.link x).2) ∈ pinnedHeldCollar ((pinnedStencilStrip S s (s+w))ᶜ))
    (roots : ∀ v : WilsonFreeHistoryLink N a n,
      (v.1.succ,v.2) ∈ pinnedHeldCollar ((pinnedStencilStrip S s (s+w))ᶜ) →
      F.rootVertex v.2.1 = F.rootVertex (forward a v.2.1 v.2.2)) :
    let R := (pinnedStencilStrip S s (s+w) : Finset (PinnedLink N a n))ᶜ
    let C : ℕ := (2*K+1)^2+(2*K+1)*(w+1)
    let fast := 8*wilsonVacuumLocalThermalConstant a
    let slow := 16*(32*(C:ℝ)^2*wilsonVacuumLocalThermalConstant a)
    nativeHeldCutActionBill β (wilsonStationaryPairPathLaw β N) R F (fun _ => 1) ≤
      ((pinnedCutInteractions R).card:ℝ)*(slow+2*Real.sqrt (slow*fast)) := by
  intro R C fast slow
  classical
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have c0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  let Q := 32*(C:ℝ)^2*wilsonVacuumLocalThermalConstant a
  have Q0 : 0 ≤ Q := by dsimp [Q]; positivity
  have slot (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R)
      (v : PinnedLink N a n) (hv : v ∈ interactionSlots i) :
      β*(∫ z,(heldSlotChord F v z)^2 ∂μ) ≤ Q := by
    by_cases held : v ∈ R
    · have member : v ∈ pinnedHeldCollar R :=
        Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i,hi,interaction_slot_support i hv⟩,held⟩
      rcases v with ⟨t,e⟩
      induction t using Fin.cases with
      | zero =>
        exact False.elim ((Nat.not_lt_zero _) (padded.trans_le
          (stencil_end_held_time S s w member).1))
      | succ j =>
        let v : {v // wilsonShellInterior R v} := ⟨(j,e),held⟩
        change β*(∫ z,(heldSlotChord F (v.1.1.succ,v.1.2) z)^2 ∂μ) ≤ Q
        simp_rw [held_slot_chord_eq_based F v]
        exact stencil_end_based_return_thermal hn hβ S buffer K short F dep parents v member
          (roots v.1 member)
    · have zero (z) : heldSlotChord F v z = 0 := if_neg held
      simp_rw [zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),integral_zero,mul_zero]
      exact Q0
  have list (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R)
      (L : List (PinnedLink N a n)) (sub : ∀ v ∈ L, v ∈ interactionSlots i) :
      Integrable (fun z : PairedHistory N a n => (L.map (fun v => (heldSlotChord F v z)^2)).sum) μ ∧
      β*(∫ z : PairedHistory N a n, (L.map (fun v => (heldSlotChord F v z)^2)).sum ∂μ) ≤
        (L.length:ℝ)*Q := by
    induction L with
    | nil => simp
    | cons v L ih =>
      obtain ⟨int,b⟩ := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
      have th := slot i hi v (sub v (by simp))
      have iv := (held_slot_chord_sq_bm F v).int (μ := μ)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      refine ⟨iv.add int,?_⟩
      rw [integral_add iv int,mul_add]
      linarith only [b,th]
  have dCap (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R) :
      β*(∫ z,(nativeHeldCutChord R F i z)^2 ∂μ) ≤ slow := by
    let L := interactionSlots i
    let G (z : PairedHistory N a n) := (L.map (fun v => (heldSlotChord F v z)^2)).sum
    obtain ⟨ig,hg⟩ := list i hi L (fun _ h => h)
    have pt (z : PairedHistory N a n) : (nativeHeldCutChord R F i z)^2 ≤ 4*G z := by
      unfold nativeHeldCutChord
      rw [interaction_member_sum_slots]
      change ((L.map (fun v => heldSlotChord F v z)).sum)^2 ≤ _
      have h := sum_sq_le_length (L.map (fun v => heldSlotChord F v z))
      simp only [List.length_map,List.map_map,Function.comp_def] at h
      have g0 : 0 ≤ G z := by
        unfold G
        apply List.sum_nonneg
        intro v hv
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
        exact sq_nonneg _
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast interaction_slots_len i) g0)
    have cmp := integral_mono_of_nonneg (μ := μ)
      (Eventually.of_forall fun z => sq_nonneg (nativeHeldCutChord R F i z)) (ig.const_mul 4)
      (Eventually.of_forall pt)
    rw [integral_const_mul] at cmp
    have l : (L.length:ℝ) ≤ 4 := by exact_mod_cast interaction_slots_len i
    change β*(∫ z,G z ∂μ) ≤ (L.length:ℝ)*Q at hg
    have paid := mul_le_mul_of_nonneg_left cmp β0
    have h := hg.trans (mul_le_mul_of_nonneg_right l Q0)
    change _ ≤ 16*Q
    linarith only [paid,h]
  have W0 (i : PinnedInteraction N a n) : 0 ≤ pinnedInteractionWeight β i :=
    pinned_interaction_weight_nonneg β0 i
  have W1 (i : PinnedInteraction N a n) : pinnedInteractionWeight β i ≤ β := by
    rcases i with _|⟨j,e|f|f⟩ <;> simp [pinnedInteractionWeight,β0]
  unfold nativeHeldCutActionBill
  calc
    _ ≤ ∑ _ ∈ pinnedCutInteractions R, (slow+2*Real.sqrt (slow*fast)) := by
      apply Finset.sum_le_sum
      intro i hi
      have nv : i ≠ .inl () := fun eq => stencil_end_no_vacuum S buffer (eq ▸ hi)
      rw [if_neg nv]
      simp only [one_mul]
      let h := pinnedInteractionWeight β i*(∫ z,(nativeHeldCutChord R F i z)^2 ∂μ)
      let p := pinnedInteractionWeight β i*(∫ z,pinnedPairPlaquettePrice z.1 z.2 i ∂μ)
      have d0 : 0 ≤ ∫ z,(nativeHeldCutChord R F i z)^2 ∂μ :=
        integral_nonneg fun _ => sq_nonneg _
      have p0 : 0 ≤ ∫ z,pinnedPairPlaquettePrice z.1 z.2 i ∂μ := by
        simp_rw [interaction_price_eq_thermal_receipt]
        exact integral_nonneg fun z => held_return_receipt_price_nonneg z.1 z.2 _
      have hcap : h ≤ slow := (mul_le_mul_of_nonneg_right (W1 i) d0).trans (dCap i hi)
      have pcap : p ≤ fast := (mul_le_mul_of_nonneg_right (W1 i) p0).trans
        (stencil_end_fast_thermal hn hβ S buffer i hi)
      have prod : h*p ≤ slow*fast := mul_le_mul hcap pcap (mul_nonneg (W0 i) p0)
        (mul_nonneg (by norm_num) Q0 : 0 ≤ 16*Q)
      exact add_le_add hcap (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt prod) two_pos.le)
    _ = _ := by simp [nsmul_eq_mul,mul_add]

private abbrev InteractionTag (a : Axis) := Unit ⊕ (Bool × Flat a)

private def interactionAddress : PinnedInteraction N a n → Option (PinnedLink N a n × InteractionTag a)
  | .inl _ => none
  | .inr (j,.inl e) => some ((j.castSucc,e),.inl ())
  | .inr (j,.inr (.inl f)) => some ((j.castSucc,(f.1,f.2.val.1)),.inr (false,f.2.val.2))
  | .inr (j,.inr (.inr f)) => some ((j.succ,(f.1,f.2.val.1)),.inr (true,f.2.val.2))

private theorem interaction_address_injective :
    Function.Injective (interactionAddress (N := N) (a := a) (n := n)) := by
  intro i j eq
  rcases i with h|⟨p,e|f|f⟩ <;> rcases j with k|⟨q,d|g|g⟩ <;>
    simp [interactionAddress] at eq ⊢
  all_goals
    first
    | exact Subsingleton.elim _ _
    | exact eq
    | obtain ⟨⟨time,base,first⟩,last⟩ := eq
      exact ⟨time,Prod.ext base (Subtype.ext (Prod.ext first last))⟩

private theorem interaction_address_in_support (i : PinnedInteraction N a n)
    (nonvac : i ≠ .inl ()) :
    ∃ u ∈ pinnedInteractionSupport i, ∃ k, interactionAddress i = some (u,k) := by
  rcases i with h|⟨j,e|f|f⟩
  · cases h; exact (nonvac rfl).elim
  · exact ⟨(j.castSucc,e),by simp [pinnedInteractionSupport],_,rfl⟩
  · refine ⟨(j.castSucc,smallFaceMember f 0),interaction_slot_support _ ?_,_,rfl⟩
    apply List.mem_ofFn.mpr
    exact ⟨0,rfl⟩
  · refine ⟨(j.succ,smallFaceMember f 0),interaction_slot_support _ ?_,_,rfl⟩
    apply List.mem_ofFn.mpr
    exact ⟨0,rfl⟩

private def stencilHalo (S : Finset (Tile a n)) : Finset (Tile a n) :=
  Finset.image (fun u : (Tile a n × (Flat a → Fin 3)) × Flat a =>
    (u.1.1.1 + (fun i => ((((u.1.2 i).val : ℤ)-1 : ℤ) : Per n)),u.2))
    ((S ×ˢ (Finset.univ : Finset (Flat a → Fin 3))) ×ˢ Finset.univ)

private theorem stencil_halo_mem (S : Finset (Tile a n)) {u v : Tile a n} (hu : u ∈ S)
    (near : ∃ d : Flat a → ℤ, (∀ i, |d i| ≤ 1) ∧ v.1 = u.1 + fun i => (d i : Per n)) :
    v ∈ stencilHalo S := by
  obtain ⟨d,hd,eq⟩ := near
  let code (i : Flat a) : Fin 3 := ⟨(d i+1).toNat,by
    have h := abs_le.mp (hd i)
    omega⟩
  have recover (i : Flat a) : ((code i).val : ℤ)-1 = d i := by
    dsimp [code]
    have h := abs_le.mp (hd i)
    omega
  unfold stencilHalo
  apply Finset.mem_image.mpr
  refine ⟨((u,code),v.2),Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩,Finset.mem_univ _⟩,?_⟩
  exact Prod.ext (by simp only [recover,eq]) rfl

/-- One-layer enlargement of the physical stencil. The cap uses its
source size and collar width, irrespective of position or cutoff. -/
def stencilEndCapacity (a : Axis) (stencilSize width : ℕ) : ℕ :=
  (width+2)*(stencilSize*Fintype.card (Flat a → Fin 3)*Fintype.card (Flat a))

private def stencilEndWindow (S : Finset (Tile a n)) (s w : ℕ) : Finset (PinnedLink N a n) :=
  (Finset.univ.filter (fun t : Fin (N+1) => s ≤ t.val ∧ t.val ≤ s+w+1)) ×ˢ stencilHalo S

private theorem stencil_end_window_card (S : Finset (Tile a n)) (s w : ℕ) :
    (stencilEndWindow (N := N) S s w).card ≤ stencilEndCapacity a S.card w := by
  let times := Finset.univ.filter (fun t : Fin (N+1) => s ≤ t.val ∧ t.val ≤ s+w+1)
  have tc : times.card ≤ w+2 := by
    have le : times.card ≤ (Finset.Icc s (s+w+1)).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun t ht => Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h => Fin.ext h)
    simpa only [Nat.card_Icc,show s+w+1+1-s = w+2 by omega] using le
  have sc : (stencilHalo S).card ≤ S.card*Fintype.card (Flat a → Fin 3)*Fintype.card (Flat a) :=
    (Finset.card_image_le).trans_eq (by simp [Finset.card_product])
  change (times ×ˢ stencilHalo S).card ≤ _
  rw [Finset.card_product]
  exact Nat.mul_le_mul tc sc

private theorem stencil_end_interaction_support_in_window
    (S : Finset (Tile a n)) {s w : ℕ} (buffer : s+w < N)
    (i : PinnedInteraction N a n)
    (hi : i ∈ pinnedCutInteractions (pinnedStencilStrip S s (s+w))ᶜ) :
    ∀ v ∈ pinnedInteractionSupport i, v ∈ stencilEndWindow S s w := by
  classical
  intro v hv
  have nv : i ≠ .inl () := fun eq => stencil_end_no_vacuum S buffer (eq ▸ hi)
  obtain ⟨u,hu,off⟩ := (Finset.mem_filter.mp hi).2.2
  have on : u ∈ pinnedStencilStrip S s (s+w) := by
    simpa only [Finset.mem_compl,not_not] using off
  rcases u with ⟨time,e⟩
  obtain ⟨⟨lo,hi⟩,mem⟩ := mem_pinned_stencil_strip.mp on
  have h₁ := interaction_times_close i hu hv
  have h₂ := interaction_times_close i hv hu
  change time.val ≤ v.1.val+1 at h₁
  change v.1.val ≤ time.val+1 at h₂
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,
    stencil_halo_mem S mem (pinned_local_interaction_row_displacement nv hu hv)⟩

/-- The native end is uniformly finite for a fixed stencil width.
All held members and all straddling interactions have original
addresses in a one-step enlargement of that stencil. -/
theorem stencil_end_geometry_caps
    (S : Finset (Tile a n)) {s w : ℕ} (buffer : s+w < N) :
    let R : Finset (PinnedLink N a n) := (pinnedStencilStrip S s (s+w))ᶜ
    let K := stencilEndCapacity a S.card w
    (pinnedHeldCollar R).card ≤ K ∧
    (pinnedCutInteractions R).card ≤ K*Fintype.card (InteractionTag a) := by
  intro R K
  classical
  let W := stencilEndWindow (N := N) S s w
  have Wcap : W.card ≤ K := stencil_end_window_card S s w
  have sub : pinnedHeldCollar R ⊆ W := by
    intro v hv
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).1
    exact stencil_end_interaction_support_in_window S buffer i hi v hm
  refine ⟨(Finset.card_le_card sub).trans Wcap,?_⟩
  let D := W ×ˢ (Finset.univ : Finset (InteractionTag a))
  have into (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R) :
      interactionAddress i ∈ D.image some := by
    have nv : i ≠ .inl () := fun eq => stencil_end_no_vacuum S buffer (eq ▸ hi)
    obtain ⟨v,hv,k,eq⟩ := interaction_address_in_support i nv
    exact Finset.mem_image.mpr ⟨(v,k),Finset.mem_product.mpr
      ⟨stencil_end_interaction_support_in_window S buffer i hi v hv,Finset.mem_univ _⟩,eq.symm⟩
  have a := Finset.card_le_card_of_injOn interactionAddress into interaction_address_injective.injOn
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_product,Finset.card_univ] at a
  exact a.trans (Nat.mul_le_mul_right _ Wcap)

/-- The thermal end cost depends only on the stencil size, the width
of the collar and the local plaquette constants. -/
def stencilEndThermalBound (a : Axis) (stencilSize width : ℕ) : ℝ :=
  let K := stencilEndCapacity a stencilSize width
  let C : ℕ := (2*K+1)^2+(2*K+1)*(width+1)
  let fast := 8*wilsonVacuumLocalThermalConstant a
  let slow := 16*(32*(C:ℝ)^2*wilsonVacuumLocalThermalConstant a)
  ((K*Fintype.card (InteractionTag a):ℕ):ℝ)*(slow+2*Real.sqrt (slow*fast))

set_option maxHeartbeats 1150000 in
/-- Pick both end forests from local held data and pay their native
bills with the same constant. The construction is independent of
the readout in the common interior. -/
theorem stencil_end_thermal_forests
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (padded : 0 < s) (gap : s+w+2 ≤ t)
    (buffer : t+w < N) (short : 2*stencilEndCapacity a S.card w+1 < n.val) :
    let L : Finset (PinnedLink N a n) := pinnedStencilStrip S s (s+w)
    let R : Finset (PinnedLink N a n) := pinnedStencilStrip S t (t+w)
    let μ := wilsonStationaryPairPathLaw β N
    ∃ (FL : HeldShellForest Lᶜ) (FR : HeldShellForest Rᶜ),
      Disjoint FL.frameSupport (L ∪ R) ∧ Disjoint FR.frameSupport (L ∪ R) ∧
        nativeHeldCutActionBill β μ Lᶜ FL (fun _ => 1) ≤ stencilEndThermalBound a S.card w ∧
        nativeHeldCutActionBill β μ Rᶜ FR (fun _ => 1) ≤ stencilEndThermalBound a S.card w := by
  intro L R μ
  classical
  let K := stencilEndCapacity a S.card w
  have lowBuffer : s+w < N := by omega
  obtain ⟨kl,cl⟩ := stencil_end_geometry_caps S lowBuffer
  obtain ⟨kr,cr⟩ := stencil_end_geometry_caps S buffer
  have hN : 0 < N := by omega
  obtain ⟨FL,parentsL,rootsL,depL⟩ := held_shell_forest_exists_with_depth_bound Lᶜ hN
  obtain ⟨FR,parentsR,rootsR,depR⟩ := held_shell_forest_exists_with_depth_bound Rᶜ hN
  have tree {H : Finset (PinnedLink N a n)} (G : HeldShellForest H)
      (parents : ∀ x, G.depth x ≠ 0 → ((G.link x).1.succ,(G.link x).2) ∈ pinnedHeldCollar H) :
      G.frameSupport ⊆ pinnedHeldCollar H := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact parents x (Finset.mem_filter.mp hx).2
  have dl : Disjoint FL.frameSupport (L ∪ R) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ hv hc
    have tj := stencil_end_held_time S s w (tree FL parentsL hv)
    rcases Finset.mem_union.mp hc with h|h
    · exact Finset.mem_compl.mp (FL.frameSupport_subset hv) h
    · have ht := (mem_pinned_stencil_strip.mp h).1.1
      exact (Nat.not_lt_of_ge (tj.2.trans (by omega : s+w+1 ≤ t))) ht
  have dr : Disjoint FR.frameSupport (L ∪ R) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ hv hc
    have ts := stencil_end_held_time S t w (tree FR parentsR hv)
    rcases Finset.mem_union.mp hc with h|h
    · have ht := (mem_pinned_stencil_strip.mp h).1.2
      have q : t ≤ s+w := ts.1.trans ht
      omega
    · exact Finset.mem_compl.mp (FR.frameSupport_subset hv) h
  have lpay := stencil_end_native_bill_le hn hβ S padded lowBuffer K short FL
    (fun x => (depL x).trans kl) parentsL rootsL
  have rpay := stencil_end_native_bill_le hn hβ S (by omega : 0 < t) buffer K short FR
    (fun x => (depR x).trans kr) parentsR rootsR
  let h := 16*(32*(((2*K+1)^2+(2*K+1)*(w+1):ℕ):ℝ)^2*wilsonVacuumLocalThermalConstant a)
  let p := 8*wilsonVacuumLocalThermalConstant a
  have c0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have hp : 0 ≤ h+2*Real.sqrt (h*p) := by
    have h0 : 0 ≤ h := by dsimp [h]; positivity
    exact add_nonneg h0 (by positivity)
  have lbudget : nativeHeldCutActionBill β μ Lᶜ FL (fun _ => 1) ≤
      stencilEndThermalBound a S.card w := by
    change _ ≤ ((pinnedCutInteractions Lᶜ).card:ℝ)*(h+2*Real.sqrt (h*p)) at lpay
    exact lpay.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cl) hp)
  have rbudget : nativeHeldCutActionBill β μ Rᶜ FR (fun _ => 1) ≤
      stencilEndThermalBound a S.card w := by
    change _ ≤ ((pinnedCutInteractions Rᶜ).card:ℝ)*(h+2*Real.sqrt (h*p)) at rpay
    exact rpay.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cr) hp)
  exact ⟨FL,FR,dl,dr,lbudget,rbudget⟩

set_option maxHeartbeats 1150000 in
/-- On the original Wilson histories both ends can be charged using
one thermal bound chosen before the length of the strip or its
position. The nonwinding condition depends only on the stencil. -/
theorem wilson_stationary_anchored_stencil_thermal
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (padded : 0 < s) (gap : s+w+2 ≤ t)
    (buffer : t+w < N) (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (anchorLeft : s < anchor.succ.val) (anchorRight : anchor.succ.val ≤ s+w)
    (J : Finset (Fin N)) (interior : ∀ j ∈ J, s+w < j.succ.val ∧ j.succ.val ≤ t)
    {f : Leaf SUtwo a n → ℝ} (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gaugeInv : ∀ (v : Thread SUtwo a n) X, f (repaint a X v) = f X) :
    let F := fun z : PairedHistory N a n =>
      (f (z.2 anchor).1-f (z.2 anchor).2)*(∑ j ∈ J, (f (z.2 j).1-f (z.2 j).2))
    let μ := wilsonStationaryPairPathLaw β N
    (∫ z,F z ∂μ)^2 ≤ (2*stencilEndThermalBound a S.card w)*(∫ z,(F z)^2 ∂μ) := by
  intro F μ
  obtain ⟨FL,FR,dl,dr,lbudget,rbudget⟩ := stencil_end_thermal_forests hn hβ S padded gap buffer short
  have compare := wilson_stationary_two_end_forest_bill (zero_le_one.trans hβ) S gap anchor
    anchorLeft anchorRight J interior fb localRead gaugeInv FL FR dl dr
  apply compare.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun z => sq_nonneg (F z)))
  linarith only [lbudget,rbudget]

set_option maxHeartbeats 700000 in
private theorem common_measure_from_abs_action {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {A : X → ℝ} (Ab : BM A)
    {C : ℝ} (bound : (∫ z,|A z| ∂μ) ≤ C) :
    ∃ ν : Measure X, ν ≤ μ ∧ ν ≤ μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-A z))) ∧
      Real.exp (-C) ≤ ν.real Set.univ := by
  let p (z : X) := min 1 (Real.exp (-A z))
  let ν := μ.withDensity (fun z => ENNReal.ofReal (p z))
  have p0 (z : X) : 0 ≤ p z := le_min zero_le_one (Real.exp_nonneg _)
  have pb : BM p := ⟨measurable_const.min Ab.1.neg.exp,1,fun z => by
    rw [abs_of_nonneg (p0 z)]
    exact min_le_left _ _⟩
  refine ⟨ν, ?_, ?_,?_⟩
  · have h : ν ≤ μ.withDensity (1 : X → ℝ≥0∞) := by
      apply withDensity_mono
      refine Eventually.of_forall (fun z => ?_)
      change ENNReal.ofReal (p z) ≤ 1
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    simpa only [withDensity_one] using h
  · exact withDensity_mono (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have mass : ν.real Set.univ = ∫ z,p z ∂μ := by
    unfold ν Measure.real
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← integral_toReal pb.1.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (p0 _)]
  rw [mass]
  let a := fun z => |A z|
  have ab : BM a := by
    obtain ⟨D,cap⟩ := Ab.2
    exact ⟨Ab.1.abs,D,fun z => by simpa only [a,abs_abs] using cap z⟩
  have pt (z : X) : Real.exp (-C)*(1+C-a z) ≤ p z := by
    have step := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (C-a z)) (Real.exp_nonneg (-C))
    rw [← Real.exp_add,show -C+(C-a z) = -a z by ring,
      show C-a z+1 = 1+C-a z by ring] at step
    refine step.trans (le_min ?_ ?_)
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    · exact Real.exp_le_exp.mpr (neg_le_neg (le_abs_self _))
  have cmp := integral_mono (μ := μ)
    (((BM.const (1+C)).sub ab).int.const_mul (Real.exp (-C))) pb.int pt
  rw [integral_const_mul,integral_sub (integrable_const _) ab.int] at cmp
  simp only [integral_const,probReal_univ,one_smul] at cmp
  exact (le_mul_of_one_le_right (Real.exp_nonneg (-C))
    (by change _ ≤ 1+C-∫ z,|A z| ∂μ; linarith only [bound])).trans cmp

set_option maxHeartbeats 1150000 in
/-- The physical end forests bound the mean absolute log likelihood
of the complete exchange. The cost depends only on the two local ends. -/
theorem wilson_stencil_ends_action_mean
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (padded : 0 < s) (gap : s+w+2 ≤ t)
    (buffer : t+w < N) (short : 2*stencilEndCapacity a S.card w+1 < n.val) :
    let L : Finset (PinnedLink N a n) := pinnedStencilStrip S s (s+w)
    let R : Finset (PinnedLink N a n) := pinnedStencilStrip S t (t+w)
    let E := L ∪ R
    let μ := wilsonStationaryPairPathLaw β N
    ∃ (FL : HeldShellForest Lᶜ) (FR : HeldShellForest Rᶜ)
      (dL : Disjoint FL.frameSupport E) (dR : Disjoint FR.frameSupport E),
      let U (y : EndFrameExterior E) :=
        twoEndFrames (N := N) (s+w+1) (endForestFrame FL dL y) (endForestFrame FR dR y)
      Measurable U ∧ (∀ e : Tile a n, (0,e) ∉ E) ∧
        (∫ z, |framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z| ∂μ) ≤
          2*stencilEndThermalBound a S.card w := by
  intro L R E μ
  obtain ⟨FL,FR,dl,dr,lpay,rpay⟩ := stencil_end_thermal_forests hn hβ S padded gap buffer short
  refine ⟨FL,FR,dl,dr,?_⟩
  intro U
  let β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have Um : Measurable U := by
    apply measurable_pi_lambda
    intro j
    change Measurable (fun y => if j.val ≤ s+w+1 then endForestFrame FL dl y else endForestFrame FR dr y)
    split_ifs
    · exact end_forest_frame_measurable FL dl
    · exact end_forest_frame_measurable FR dr
  have safe : ∀ e : Tile a n, (0,e) ∉ E := by
    intro e he
    rcases Finset.mem_union.mp he with hl|hr
    · exact Nat.not_lt_zero _ (mem_pinned_stencil_strip.mp hl).1.1
    · exact Nat.not_lt_zero _ (mem_pinned_stencil_strip.mp hr).1.1
  let A (z : PairedHistory N a n) := framedEndLogAction β E (U ((joinStationaryShell E).symm z).2) z
  let AL := selectedShellLogAction β Lᶜ FL.frame
  let AR := selectedShellLogAction β Rᶜ FR.frame
  have sum (z : PairedHistory N a n) : A z = AL z+AR z := by
    have split := two_framed_end_actions_split β0 S gap
      (endForestFrame FL dl ((joinStationaryShell E).symm z).2)
      (endForestFrame FR dr ((joinStationaryShell E).symm z).2) z
    change A z = _ at split
    rw [split]
    unfold AL AR selectedShellLogAction
    rw [end_forest_frame_eq_native,end_forest_frame_eq_native,
      pinned_contour_action_complement β L,pinned_contour_action_complement β R]
    rfl
  have absB {g : PairedHistory N a n → ℝ} (gb : BM g) : BM (fun z => |g z|) := by
    obtain ⟨K,cap⟩ := gb.2
    exact ⟨gb.1.abs,K,fun z => by simpa only [abs_abs] using cap z⟩
  have Ab := selected_framed_end_action_bm β0 E safe U Um
  have lb := absB (selected_shell_log_action_bm β0 Lᶜ FL.frame FL.continuous_frame.measurable)
  have rb := absB (selected_shell_log_action_bm β0 Rᶜ FR.frame FR.continuous_frame.measurable)
  have cmp := integral_mono (μ := μ) (absB Ab).int (lb.int.add rb.int) fun z =>
    (congrArg abs (sum z)).le.trans (abs_add_le (AL z) (AR z))
  simp only [Pi.add_apply] at cmp
  rw [integral_add lb.int rb.int] at cmp
  have lp := native_held_cut_action_mean β0 μ Lᶜ FL (fun _ => 1) (BM.const 1) (fun _ => zero_le_one)
  have rp := native_held_cut_action_mean β0 μ Rᶜ FR (fun _ => 1) (BM.const 1) (fun _ => zero_le_one)
  simp only [one_mul] at lp rp
  have paid : (∫ z,|A z| ∂μ) ≤ 2*stencilEndThermalBound a S.card w := by
    have h := cmp.trans (add_le_add (lp.trans lpay) (rp.trans rpay))
    linarith only [h]
  exact ⟨Um,safe,paid⟩

set_option maxHeartbeats 1150000 in
/-- Local return estimates give strictly positive common mass of
the original and the two-end exchange laws, uniform in the strip
length, position and coupling for a fixed nonwinding stencil. -/
theorem wilson_stencil_ends_common_mass
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s t w : ℕ} (padded : 0 < s) (gap : s+w+2 ≤ t)
    (buffer : t+w < N) (short : 2*stencilEndCapacity a S.card w+1 < n.val) :
    let L : Finset (PinnedLink N a n) := pinnedStencilStrip S s (s+w)
    let R : Finset (PinnedLink N a n) := pinnedStencilStrip S t (t+w)
    let E := L ∪ R
    let μ := wilsonStationaryPairPathLaw β N
    ∃ (FL : HeldShellForest Lᶜ) (FR : HeldShellForest Rᶜ)
      (dL : Disjoint FL.frameSupport E) (dR : Disjoint FR.frameSupport E),
      let U (y : EndFrameExterior E) :=
        twoEndFrames (N := N) (s+w+1) (endForestFrame FL dL y) (endForestFrame FR dR y)
      ∃ common : Measure (PairedHistory N a n), common ≤ μ ∧
        common ≤ μ.map (exchangeSelectedFramedEnds E U) ∧
        Real.exp (-(2*stencilEndThermalBound a S.card w)) ≤ common.real Set.univ := by
  intro L R E μ
  obtain ⟨FL,FR,dl,dr,Um,safe,paid⟩ :=
    wilson_stencil_ends_action_mean hn hβ S padded gap buffer short
  refine ⟨FL,FR,dl,dr,?_⟩
  intro U
  have β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  have Ab := selected_framed_end_action_bm β0 E safe U Um
  rw [selected_framed_ends_exchange_map β0 E safe U Um]
  exact common_measure_from_abs_action Ab paid

/-- The squared held readings with exactly the interaction weights
of the native end action. -/
def nativeHeldCutSlowEnergy (β : ℝ) (μ : Measure (PairedHistory N a n))
    (R : Finset (PinnedLink N a n)) (F : HeldShellForest R) : ℝ :=
  ∑ i ∈ pinnedCutInteractions R, pinnedInteractionWeight β i *
    (∫ z,(nativeHeldCutChord R F i z)^2 ∂μ)

set_option maxHeartbeats 900000 in
/-- For growing stencils the native slow energy and the number of
physical plaquettes enter the physical-clock bound separately.
The mixed term pays the whole collection by Cauchy--Schwarz. -/
theorem stencil_end_native_bill_physical {β : ℝ} (hβ : 1 ≤ β) (hn : 2 ≤ n.val)
    (S : Finset (Tile a n)) {s w : ℕ} (buffer : s+w < N) {τ : ℝ} (hτ : 0 ≤ τ) :
    let R : Finset (PinnedLink N a n) := (pinnedStencilStrip S s (s+w))ᶜ
    ∀ F : HeldShellForest R,
      let μ := wilsonStationaryPairPathLaw β N
      let H := nativeHeldCutSlowEnergy β μ R F
      let P := ((pinnedCutInteractions R).card:ℝ)*(8*wilsonVacuumLocalThermalConstant a)
      τ*nativeHeldCutActionBill β μ R F (fun _ => 1) ≤ τ*H+2*Real.sqrt (τ^2*H*P) := by
  intro R F μ H P
  classical
  let cut := pinnedCutInteractions R
  let h (i : PinnedInteraction N a n) :=
    pinnedInteractionWeight β i*(∫ z,(nativeHeldCutChord R F i z)^2 ∂μ)
  let p (i : PinnedInteraction N a n) :=
    pinnedInteractionWeight β i*(∫ z,pinnedPairPlaquettePrice z.1 z.2 i ∂μ)
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  have H0 (i) : 0 ≤ h i := mul_nonneg (pinned_interaction_weight_nonneg β0 i)
    (integral_nonneg (fun z => sq_nonneg (nativeHeldCutChord R F i z)))
  have price0 (i) : 0 ≤ ∫ z,pinnedPairPlaquettePrice z.1 z.2 i ∂μ := by
    simp_rw [interaction_price_eq_thermal_receipt]
    exact integral_nonneg fun z => held_return_receipt_price_nonneg z.1 z.2 _
  have P0 (i) : 0 ≤ p i := mul_nonneg (pinned_interaction_weight_nonneg β0 i) (price0 i)
  have wt (i : PinnedInteraction N a n) : pinnedInteractionWeight β i ≤ β := by
    rcases i with _|⟨j,e|f|f⟩ <;> simp [pinnedInteractionWeight,β0]
  have paid : ∑ i ∈ cut, p i ≤ P := by
    calc
      _ ≤ ∑ _ ∈ cut, 8*wilsonVacuumLocalThermalConstant a := Finset.sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_right (wt i) (price0 i)).trans
          (stencil_end_fast_thermal hn hβ S buffer i hi)
      _ = _ := by simp [P,cut,nsmul_eq_mul]
  have mix : ∑ i ∈ cut, Real.sqrt (h i*p i) ≤ Real.sqrt (H*P) := by
    apply Real.le_sqrt_of_sq_le
    have cs := Finset.sum_mul_sq_le_sq_mul_sq cut
      (fun i => Real.sqrt (h i)) (fun i => Real.sqrt (p i))
    simp_rw [Real.sq_sqrt (H0 _),Real.sq_sqrt (P0 _),← Real.sqrt_mul (H0 _)] at cs
    exact cs.trans (mul_le_mul_of_nonneg_left paid (Finset.sum_nonneg fun i _ => H0 i))
  have exactBill : nativeHeldCutActionBill β μ R F (fun _ => 1) =
      H+2*(∑ i ∈ cut, Real.sqrt (h i*p i)) := by
    have Hsum : H = ∑ i ∈ cut, h i := rfl
    rw [Hsum,Finset.mul_sum,← Finset.sum_add_distrib]
    unfold nativeHeldCutActionBill
    apply Finset.sum_congr rfl
    intro i hi
    have nv : i ≠ .inl () := fun eq => stencil_end_no_vacuum S buffer (eq ▸ hi)
    simp only [if_neg nv,one_mul,h,p]
  rw [exactBill]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (le_rfl : H ≤ H) (mul_le_mul_of_nonneg_left mix two_pos.le)) hτ).trans_eq ?_
  rw [show τ^2*H*P = τ^2*(H*P) by ring,
    Real.sqrt_mul (sq_nonneg τ),Real.sqrt_sq hτ]
  ring

/-- Number of native interaction addresses funded by one marked
link. Spatial half weights and temporal faces use the same cap. -/
def pinnedIncidentCapacity (a : Axis) : ℕ :=
  3*Fintype.card (Flat a → Fin 3)*Fintype.card (Flat a)*Fintype.card (InteractionTag a)

private def adjacentPinnedTimes (s : Fin (N+1)) : Finset (Fin (N+1)) :=
  Finset.univ.filter (fun t => t.val ≤ s.val+1 ∧ s.val ≤ t.val+1)

private theorem adjacent_pinned_times_card (s : Fin (N+1)) : (adjacentPinnedTimes s).card ≤ 3 := by
  have h : (adjacentPinnedTimes s).card ≤ (Finset.Icc (s.val-1) (s.val+1)).card :=
    Finset.card_le_card_of_injOn Fin.val (fun t ht => by
      have h := (Finset.mem_filter.mp ht).2
      exact Finset.mem_Icc.mpr ⟨by omega,h.1⟩) (fun _ _ _ _ h => Fin.ext h)
  exact h.trans (by rw [Nat.card_Icc]; omega)

/-- After removing matched links, only a bounded number of native
plaquette slots can be charged to each unmatched address. -/
theorem pinned_incident_interactions_card (A G : Finset (PinnedLink N a n))
    (nonvac : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions A) :
    ((pinnedCutInteractions A).filter
      (fun k => ∃ v ∈ pinnedInteractionSupport k, v ∈ G)).card ≤ G.card*pinnedIncidentCapacity a := by
  classical
  let width := 3*Fintype.card (Flat a → Fin 3)*Fintype.card (Flat a)
  let incidence (v : PinnedLink N a n) := adjacentPinnedTimes v.1 ×ˢ stencilHalo ({v.2} : Finset (Tile a n))
  let W := G.biUnion incidence
  have card (v : PinnedLink N a n) : (incidence v).card ≤ width := by
    have halo : (stencilHalo ({v.2} : Finset (Tile a n))).card ≤
        Fintype.card (Flat a → Fin 3)*Fintype.card (Flat a) := by
      unfold stencilHalo
      refine Finset.card_image_le.trans_eq ?_
      simp [Finset.card_product]
    unfold incidence width
    rw [Finset.card_product,mul_assoc]
    exact Nat.mul_le_mul (adjacent_pinned_times_card _) halo
  have WC : W.card ≤ G.card*width := Finset.card_biUnion_le_card_mul G incidence width
    (fun v _ => card v)
  let D := W ×ˢ (Finset.univ : Finset (InteractionTag a))
  let cuts := (pinnedCutInteractions A).filter (fun k => ∃ v ∈ pinnedInteractionSupport k, v ∈ G)
  have into (i : PinnedInteraction N a n) (hi : i ∈ cuts) :
      interactionAddress i ∈ D.image some := by
    obtain ⟨icut,v,hv,seen⟩ := Finset.mem_filter.mp hi
    have nv : i ≠ Sum.inl () := fun eq => nonvac (eq ▸ icut)
    obtain ⟨u,hu,k,code⟩ := interaction_address_in_support i nv
    have t₁ := interaction_times_close i hu hv
    have t₂ := interaction_times_close i hv hu
    have uh : u ∈ incidence v :=
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t₁,t₂⟩,
        stencil_halo_mem {v.2} (Finset.mem_singleton_self _)
          (pinned_local_interaction_row_displacement nv hv hu)⟩
    have uw : u ∈ W := Finset.mem_biUnion.mpr ⟨v,seen,uh⟩
    exact Finset.mem_image.mpr ⟨(u,k),Finset.mem_product.mpr ⟨uw,Finset.mem_univ _⟩,code.symm⟩
  have h := Finset.card_le_card_of_injOn interactionAddress into interaction_address_injective.injOn
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_product,Finset.card_univ] at h
  exact h.trans ((Nat.mul_le_mul_right _ WC).trans_eq (by simp [pinnedIncidentCapacity,width,mul_assoc]))

theorem buffered_cut_fast_thermal (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (R : Finset (PinnedLink N a n)) (buffer : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R) :
    β*(∫ z : PairedHistory N a n, pinnedPairPlaquettePrice z.1 z.2 i
      ∂wilsonStationaryPairPathLaw β N) ≤ 8*wilsonVacuumLocalThermalConstant a := by
  classical
  simp_rw [interaction_price_eq_thermal_receipt]
  apply held_return_receipt_thermal_mean hn hβ
  intro t f he
  rcases i with _|⟨j,e|g|g⟩
  · simp [interactionThermalReceipt] at he
  · simp [interactionThermalReceipt] at he
  · have h : j.castSucc = t := congrArg Prod.fst (Sum.inl.inj (Option.some.inj he))
    exact h ▸ j.isLt
  · have h : j.succ = t := congrArg Prod.fst (Sum.inl.inj (Option.some.inj he))
    obtain ⟨v,hv,on⟩ := (Finset.mem_filter.mp hi).2.1
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv
    have ne : j.succ ≠ Fin.last N := fun eq => buffer e (eq ▸ on)
    have lt : j.succ.val < N := by
      have b := j.succ.isLt
      by_contra! large
      exact ne (Fin.ext (by simp only [Fin.val_last]; omega))
    exact h ▸ lt

set_option maxHeartbeats 950000 in
private theorem framed_crossing_charge_mean
    {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (T R : Finset (PinnedLink N a n))
    (U : ShellInteriorField T → Thread SUtwo a n) (Um : Measurable U)
    {C : ℝ} (C0 : 0 ≤ C)
    (thermal : ∀ v, β*(∫ z,(framedMaskChord T R U v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C)
    (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R) (nv : i ≠ .inl ())
    (fast : β*(∫ z : PairedHistory N a n,pinnedPairPlaquettePrice z.1 z.2 i
      ∂wilsonStationaryPairPathLaw β N) ≤ 8*wilsonVacuumLocalThermalConstant a) :
    let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell T).symm z).1)⁻¹ z
    (∫ z,|pinnedInteractionLogCharge β (q z).1 (q z).2 R i|
      ∂wilsonStationaryPairPathLaw β N) ≤ 16*(1+ρ⁻¹)*C+8*ρ*wilsonVacuumLocalThermalConstant a := by
  classical
  intro q
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let cost (i : PinnedInteraction N a n) (z : PairedHistory N a n) :=
    |pinnedInteractionLogCharge β (q z).1 (q z).2 R i|
  have integrable : Integrable (cost i) μ :=
    (bm_of_selected_shell_frame T U Um _ (pinned_interaction_joint_log_charge_continuous hβ R i).abs).int
  change (∫ z,cost i z ∂μ) ≤ _
  have list (L : List (PinnedLink N a n)) :
      Integrable (fun z : PairedHistory N a n => (L.map (fun v => (framedMaskChord T R U v z)^2)).sum) μ ∧
      β*(∫ z : PairedHistory N a n, (L.map (fun v => (framedMaskChord T R U v z)^2)).sum ∂μ) ≤
        (L.length:ℝ)*C := by
    induction L with
    | nil => simp
    | cons v L ih =>
      obtain ⟨int,b⟩ := ih
      have iv := (framed_mask_chord_sq_bm T R U Um v).int (μ := μ)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      refine ⟨iv.add int,?_⟩
      rw [integral_add iv int,mul_add]
      linarith only [b,thermal v]
  let c := 4*(1+ρ⁻¹)
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  let L := interactionSlots i
  let G (z : PairedHistory N a n) := (L.map (fun v => (framedMaskChord T R U v z)^2)).sum
  let P (z : PairedHistory N a n) := pinnedPairPlaquettePrice z.1 z.2 i
  obtain ⟨ig,hg⟩ := list L
  have ip : Integrable P μ := by
    simpa only [P,interaction_price_eq_thermal_receipt] using (held_return_receipt_price_bm (interactionThermalReceipt i)).int (μ := μ)
  have W0 := pinned_interaction_weight_nonneg hβ i
  have W1 : pinnedInteractionWeight β i ≤ β := by
    rcases i with _|⟨j,e|f|f⟩ <;> simp [pinnedInteractionWeight,hβ]
  have pt (z : PairedHistory N a n) : cost i z ≤ (c*β)*G z+(ρ*β)*P z := by
    have g0 : 0 ≤ G z := by
      unfold G
      apply List.sum_nonneg
      intro v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact sq_nonneg _
    have p0 : 0 ≤ P z := by
      rw [show P z = heldReturnReceiptPrice z.1 z.2 (interactionThermalReceipt i) from interaction_price_eq_thermal_receipt z i]
      exact held_return_receipt_price_nonneg _ _ _
    have hs := sum_sq_le_length (L.map (fun v => framedMaskChord T R U v z))
    simp only [List.length_map,List.map_map,Function.comp_def] at hs
    have eq := pinned_crossing_held_action_bound hβ hρ
      (q z).1 (q z).2 R i hi nv
    dsimp only at eq
    rw [interaction_member_sum_slots,pinned_pair_plaquette_price_repaint] at eq
    change cost i z ≤ (1+ρ⁻¹)*(pinnedInteractionWeight β i*
      ((L.map (fun v => framedMaskChord T R U v z)).sum)^2)+ρ*(pinnedInteractionWeight β i*P z) at eq
    have len : (L.length:ℝ) ≤ 4 := by exact_mod_cast interaction_slots_len i
    have hs' := hs.trans (mul_le_mul_of_nonneg_right len g0)
    have d := mul_le_mul W1 hs' (sq_nonneg _) hβ
    have p := mul_le_mul_of_nonneg_right W1 p0
    have d' := mul_le_mul_of_nonneg_left d (show 0 ≤ 1+ρ⁻¹ by positivity)
    have p' := mul_le_mul_of_nonneg_left p hρ.le
    dsimp [c]
    linarith only [eq,d',p']
  have b := integral_mono integrable ((ig.const_mul (c*β)).add (ip.const_mul (ρ*β))) pt
  change (∫ z,cost i z ∂μ) ≤ (∫ z,(c*β)*G z+(ρ*β)*P z ∂μ) at b
  rw [integral_add (ig.const_mul (c*β)) (ip.const_mul (ρ*β)),integral_const_mul,integral_const_mul] at b
  have l : (L.length:ℝ) ≤ 4 := by exact_mod_cast interaction_slots_len i
  have s := hg.trans (mul_le_mul_of_nonneg_right l C0)
  have p : β*(∫ z,P z ∂μ) ≤ 8*wilsonVacuumLocalThermalConstant a := fast
  have s' := mul_le_mul_of_nonneg_left s c0
  have p' := mul_le_mul_of_nonneg_left p hρ.le
  dsimp [c] at s' b
  linarith only [b,s',p']

set_option maxHeartbeats 2000000 in
/-- Price a native edit in a frame selected once for the entire sweep.
Only addresses on the changed side need a chord estimate. Their
other plaquette partners are paid by the original gauge-invariant
curvature, with the full Wilson coupling in both terms. -/
theorem framed_mask_action_le_sparse_thermal
    (hn : 2 ≤ n.val) {β ρ : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ)
    (T R H : Finset (PinnedLink N a n)) (buffer : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (U : ShellInteriorField T → Thread SUtwo a n) (Um : Measurable U)
    (matched : ∀ v ∈ H, ∀ z, framedMaskChord T R U v z = 0)
    (C : ℝ) (C0 : 0 ≤ C)
    (thermal : ∀ v ∈ R \ H, β*(∫ z, (framedMaskChord T R U v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C) :
    let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell T).symm z).1)⁻¹ z
    (∫ z, |pinnedContourLogAction β (q z).1 (q z).2 R| ∂wilsonStationaryPairPathLaw β N) ≤
      ((R \ H).card:ℝ)*(pinnedIncidentCapacity a:ℝ)*(16*(1+ρ⁻¹)*C+8*ρ*wilsonVacuumLocalThermalConstant a) := by
  classical
  intro q
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have β0 : 0 ≤ β := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let cost (i : PinnedInteraction N a n) (z : PairedHistory N a n) :=
    |pinnedInteractionLogCharge β (q z).1 (q z).2 R i|
  let active := (pinnedCutInteractions R).filter
    (fun i => ∃ v ∈ pinnedInteractionSupport i, v ∈ R \ H)
  have nonvac := pinned_vacuum_off_contour R (Or.inr buffer)
  have integrable (i : PinnedInteraction N a n) : Integrable (cost i) μ :=
    (bm_of_selected_shell_frame T U Um _ (pinned_interaction_joint_log_charge_continuous β0 R i).abs).int
  have slot (v : PinnedLink N a n) : β*(∫ z,(framedMaskChord T R U v z)^2 ∂μ) ≤ C := by
    by_cases hv : v ∈ R
    · by_cases vh : v ∈ H
      · simpa only [matched v vh, zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,mul_zero] using C0
      · exact thermal v (Finset.mem_sdiff.mpr ⟨hv,vh⟩)
    · have eq (z) : framedMaskChord T R U v z = 0 := if_neg hv
      simpa only [eq, zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,mul_zero] using C0
  have per (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R) :
      (∫ z,cost i z ∂μ) ≤ 16*(1+ρ⁻¹)*C+8*ρ*wilsonVacuumLocalThermalConstant a :=
    framed_crossing_charge_mean β0 hρ T R U Um C0 slot i hi (fun eq => nonvac (eq ▸ hi))
      (buffered_cut_fast_thermal hn hβ R buffer i hi)
  have aBound (z : PairedHistory N a n) :
      |pinnedContourLogAction β (q z).1 (q z).2 R| ≤ ∑ i ∈ active,cost i z := by
    rw [pinned_contour_log_action_on_unmatched]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => abs_nonneg _)
    intro i hi
    obtain ⟨cross,⟨v,vs,vr,diff⟩,_⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨cross,v,vs,Finset.mem_sdiff.mpr ⟨vr,?_⟩⟩
    intro vh
    have eq := matched v vh z
    unfold framedMaskChord at eq
    rw [if_pos vr] at eq
    apply diff
    unfold pinnedExchangeChord at eq
    have eqLift := sub_eq_zero.mp (norm_eq_zero.mp eq)
    exact (Orient.lift_inj eqLift).symm
  have ia := (bm_of_selected_shell_frame T U Um _
    (pinned_contour_joint_log_action_continuous β0 R)).int (μ := μ)
  have total := integral_mono ia.abs (integrable_finsetSum _ (fun i _ => integrable i)) aBound
  rw [integral_finsetSum _ (fun i _ => integrable i)] at total
  have count : (active.card:ℝ) ≤ ((R \ H).card:ℝ)*(pinnedIncidentCapacity a:ℝ) := by
    exact_mod_cast pinned_incident_interactions_card R (R \ H) nonvac
  have Cfast : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  refine total.trans ((Finset.sum_le_sum (fun i hi => per i (Finset.mem_filter.mp hi).1)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right count (by positivity)

set_option maxHeartbeats 1500000 in
/-- Price the full native cut on the same stationary pair law. Exactly
matched held links generate no charge. Each remaining held address
pays a bounded multiplicity of interactions, including shared faces
and both spatial half weights. -/
theorem selected_held_cut_action_le_sparse_thermal
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (R H : Finset (PinnedLink N a n)) (buffer : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (U : ShellInteriorField R → Thread SUtwo a n) (Um : Measurable U)
    (matched : ∀ v ∈ H, ∀ z, selectedHeldChord R U v z = 0)
    (C : ℝ) (C0 : 0 ≤ C)
    (thermal : ∀ v ∈ R \ H, β*(∫ z, (selectedHeldChord R U v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C) :
    (∫ z, |selectedShellLogAction β R U z| ∂wilsonStationaryPairPathLaw β N) ≤
      ((R \ H).card:ℝ)*(pinnedIncidentCapacity a:ℝ)*(32*C+8*wilsonVacuumLocalThermalConstant a) := by
  have paid := framed_mask_action_le_sparse_thermal hn hβ zero_lt_one R R H buffer U Um matched C C0 thermal
  norm_num at paid
  exact paid


private theorem interaction_chart_representative
    (H G R : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n)
    (outside : i ∉ pinnedCutInteractionsOffMatches (H ∪ G) R) :
    ∃ P ⊆ G \ H,
      ((∀ v ∈ pinnedUnmatchedSupport H i, v ∈ P ↔ v ∈ R) ∨
        (∀ v ∈ pinnedUnmatchedSupport H i, v ∈ P ↔ v ∉ R)) := by
  classical
  have extLink (v : PinnedLink N a n) (hv : v ∈ pinnedUnmatchedSupport H i) (vg : v ∉ G) :
      v ∈ pinnedUnmatchedSupport (H ∪ G) i := by
    obtain ⟨on,off⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨on,by simp [Finset.mem_union,off,vg]⟩
  by_cases h : ∃ v ∈ pinnedUnmatchedSupport (H ∪ G) i, v ∈ R
  · refine ⟨(G \ H) \ R,Finset.sdiff_subset,Or.inr ?_⟩
    intro v hv
    have off := (Finset.mem_sdiff.mp hv).2
    constructor
    · exact fun e => (Finset.mem_sdiff.mp e).2
    · intro e
      have vg : v ∈ G := by
        by_contra notG
        exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,v,extLink v hv notG,e⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨vg,off⟩,e⟩
  · refine ⟨(G \ H) ∩ R,Finset.inter_subset_left,Or.inl ?_⟩
    intro v hv
    have off := (Finset.mem_sdiff.mp hv).2
    constructor
    · exact fun e => (Finset.mem_inter.mp e).2
    · intro e
      have vg : v ∈ G := by
        by_contra notG
        exact h ⟨v,extLink v hv notG,e⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨vg,off⟩,e⟩

private theorem chart_representative_keeps_crossing
    {H R P : Finset (PinnedLink N a n)} {i : PinnedInteraction N a n}
    (colors : (∀ v ∈ pinnedUnmatchedSupport H i, v ∈ P ↔ v ∈ R) ∨
      (∀ v ∈ pinnedUnmatchedSupport H i, v ∈ P ↔ v ∉ R))
    (cross : i ∈ pinnedCutInteractionsOffMatches H R) :
    (∃ v ∈ pinnedInteractionSupport i, v ∈ P) ∧ i ∈ pinnedCutInteractions P := by
  classical
  obtain ⟨_,⟨x,hx,inR⟩,⟨y,hy,outR⟩⟩ := Finset.mem_filter.mp cross
  have crossP : i ∈ pinnedCutInteractionsOffMatches H P := by
    rcases colors with same|flip
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx,(same x hx).mpr inR⟩,
        y,hy,fun h => outR ((same y hy).mp h)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,(flip y hy).mpr outR⟩,
        x,hx,fun h => (flip x hx).mp h inR⟩
  have hp := pinned_cut_off_matches_subset H P crossP
  exact ⟨(Finset.mem_filter.mp hp).2.1,hp⟩

private theorem pinned_contour_log_action_on_off_matches
    (β : ℝ) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2) :
    pinnedContourLogAction β p q R =
      ∑ i ∈ pinnedCutInteractionsOffMatches H R,pinnedInteractionLogCharge β p q R i := by
  classical
  rw [pinned_contour_log_action_on_unmatched]
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨_,⟨v,vs,vin,vd⟩,w,ws,wout,wd⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v,Finset.mem_sdiff.mpr ⟨vs,fun h => vd (matched v h)⟩,vin⟩,
      w,Finset.mem_sdiff.mpr ⟨ws,fun h => wd (matched w h)⟩,wout⟩
  · intro i hiJ quiet
    let H' := Finset.univ.filter (fun v : PinnedLink N a n =>
      (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    have neq (v : PinnedLink N a n) (hv : v ∈ pinnedUnmatchedSupport H' i) :
        (pinnedHistoryLink p q v).1 ≠ (pinnedHistoryLink p q v).2 := fun e =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    have atCut := pinned_cut_off_matches_subset H R hiJ
    have color : (∀ v ∈ pinnedUnmatchedSupport H' i, v ∈ (∅ : Finset (PinnedLink N a n)) ↔ v ∈ R) ∨
        (∀ v ∈ pinnedUnmatchedSupport H' i, v ∈ (∅ : Finset (PinnedLink N a n)) ↔ v ∉ R) := by
      by_cases has : ∃ u ∈ pinnedInteractionSupport i, u ∈ R ∧
          (pinnedHistoryLink p q u).1 ≠ (pinnedHistoryLink p q u).2
      · exact Or.inr (fun v hv => ⟨fun h => (Finset.notMem_empty v h).elim,fun off =>
          (quiet (Finset.mem_filter.mpr ⟨atCut,has,v,(Finset.mem_sdiff.mp hv).1,off,neq v hv⟩)).elim⟩)
      · exact Or.inl (fun v hv => ⟨fun h => (Finset.notMem_empty v h).elim,fun on =>
          (has ⟨v,(Finset.mem_sdiff.mp hv).1,on,neq v hv⟩).elim⟩)
    rw [pinned_interaction_log_charge_eq_of_unmatched_colors β i
      (fun v hv => (Finset.mem_filter.mp hv).2) color]
    have none : Foundations.Spectral.ReplicaCluster.flip (∅ : Finset (PinnedLink N a n))
        (fun _ => false) = fun _ => false := by
      funext v
      simp [Foundations.Spectral.ReplicaCluster.flip]
    rw [pinnedInteractionLogCharge,none,sub_self]

set_option maxHeartbeats 1700000 in
/-- Account for a complete cut in its original stationary law.
Faces with one unmatched exterior color pay from the marked chart.
The remaining exterior charges are added with their signs before
taking the absolute value. -/
theorem framed_mask_action_le_chart_thermal_add_weighted_exterior
    (hn : 2 ≤ n.val) {β ρ : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ)
    (H R G : Finset (PinnedLink N a n)) (buffer : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (W : PairedHistory N a n → ℝ) (wb : BM W) (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1)
    {C : ℝ} (C0 : 0 ≤ C)
    (thermal : ∀ v ∈ G \ H, β*(∫ z,(framedMaskChord H G U v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C) :
    let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
    (∫ z,W z*|pinnedContourLogAction β (q z).1 (q z).2 R| ∂wilsonStationaryPairPathLaw β N) ≤
      (G.card:ℝ)*(pinnedIncidentCapacity a:ℝ)*(16*(1+ρ⁻¹)*C+8*ρ*wilsonVacuumLocalThermalConstant a) +
        ∫ z,W z*|∑ i ∈ pinnedCutInteractionsOffMatches (H ∪ G) R,
          pinnedInteractionLogCharge β (q z).1 (q z).2 R i| ∂wilsonStationaryPairPathLaw β N := by
  classical
  intro q
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let J := pinnedCutInteractionsOffMatches H R
  let exterior := pinnedCutInteractionsOffMatches (H ∪ G) R
  let chart := J \ exterior
  let cost (i : PinnedInteraction N a n) (z : PairedHistory N a n) :=
    |pinnedInteractionLogCharge β (q z).1 (q z).2 R i|
  let extCost (z : PairedHistory N a n) :=
    |∑ i ∈ exterior,pinnedInteractionLogCharge β (q z).1 (q z).2 R i|
  let E := 16*(1+ρ⁻¹)*C+8*ρ*wilsonVacuumLocalThermalConstant a
  have nonvac := pinned_vacuum_off_contour R (Or.inr buffer)
  have int (i : PinnedInteraction N a n) : Integrable (cost i) μ :=
    (bm_of_selected_shell_frame H U Um _ (pinned_interaction_joint_log_charge_continuous β0 R i).abs).int
  have per (i : PinnedInteraction N a n) (hi : i ∈ chart) :
      (∫ z,cost i z ∂μ) ≤ E ∧ ∃ v ∈ pinnedInteractionSupport i, v ∈ G := by
    obtain ⟨on,off⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨P,fit,colors⟩ := interaction_chart_representative H G R i off
    obtain ⟨⟨v,hv,vP⟩,crossP⟩ := chart_representative_keeps_crossing colors on
    refine ⟨?_,v,hv,(Finset.mem_sdiff.mp (fit vP)).1⟩
    have crossR := pinned_cut_off_matches_subset H R on
    have paid (v : PinnedLink N a n) : β*(∫ z,(framedMaskChord H P U v z)^2 ∂μ) ≤ C := by
      by_cases member : v ∈ P
      · have g := (Finset.mem_sdiff.mp (fit member)).1
        have eq (z : PairedHistory N a n) : framedMaskChord H P U v z = framedMaskChord H G U v z := by
          simp [framedMaskChord,member,g]
        simp_rw [eq]
        exact thermal v (fit member)
      · simp only [framedMaskChord,if_neg member,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,mul_zero]
        exact C0
    have eq (z : PairedHistory N a n) : cost i z = |pinnedInteractionLogCharge β (q z).1 (q z).2 P i| :=
      congrArg abs (pinned_interaction_log_charge_eq_of_unmatched_colors β i (matched z) colors)
    simp_rw [eq]
    exact framed_crossing_charge_mean β0 hρ H P U Um C0 paid i crossP
      (fun eq => nonvac (eq ▸ crossR)) (buffered_cut_fast_thermal hn hβ R buffer i crossR)
  have cover : chart ⊆ (pinnedCutInteractions R).filter (fun i => ∃ v ∈ pinnedInteractionSupport i, v ∈ G) :=
    fun i hi => Finset.mem_filter.mpr ⟨pinned_cut_off_matches_subset H R (Finset.sdiff_subset hi),(per i hi).2⟩
  have count : (chart.card:ℝ) ≤ (G.card:ℝ)*(pinnedIncidentCapacity a:ℝ) := by
    exact_mod_cast (Finset.card_le_card cover).trans (pinned_incident_interactions_card R G nonvac)
  have extSub : exterior ⊆ J := by
    intro i hi
    obtain ⟨_,⟨v,hv,vin⟩,w,hw,wout⟩ := Finset.mem_filter.mp hi
    have sub : pinnedUnmatchedSupport (H ∪ G) i ⊆ pinnedUnmatchedSupport H i := by
      intro x hx
      obtain ⟨on,off⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨on,fun h => off (Finset.mem_union_left _ h)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,sub hv,vin⟩,w,sub hw,wout⟩
  have bound (z : PairedHistory N a n) : |pinnedContourLogAction β (q z).1 (q z).2 R| ≤
      (∑ i ∈ chart,cost i z)+extCost z := by
    rw [pinned_contour_log_action_on_off_matches β (q z).1 (q z).2 H R (matched z)]
    change |∑ i ∈ J,pinnedInteractionLogCharge β (q z).1 (q z).2 R i| ≤ _
    rw [← Finset.sum_sdiff extSub]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
  have ab := bm_of_selected_shell_frame H U Um _ (pinned_contour_joint_log_action_continuous β0 R).abs
  have ci := integrable_finsetSum chart (fun i _ => int i)
  have extB : BM extCost := bm_of_selected_shell_frame H U Um _
    ((continuous_finsetSum exterior (fun i _ =>
      pinned_interaction_joint_log_charge_continuous β0 R i)).abs)
  have extI := (wb.mul extB).int (μ := μ)
  have point (z : PairedHistory N a n) :
      W z*|pinnedContourLogAction β (q z).1 (q z).2 R| ≤
        (∑ i ∈ chart,cost i z)+W z*extCost z := by
    have charge := mul_le_mul_of_nonneg_left (bound z) (w0 z)
    have once := mul_le_of_le_one_left (Finset.sum_nonneg (s := chart) (f := fun i => cost i z)
      (fun i _ => abs_nonneg _)) (w1 z)
    rw [mul_add] at charge
    exact charge.trans (add_le_add_left once _)
  have cmp := integral_mono (μ := μ) (wb.mul ab).int (ci.add extI) point
  change _ ≤ ∫ z,(∑ i ∈ chart,cost i z)+W z*extCost z ∂μ at cmp
  rw [integral_add ci extI,integral_finsetSum chart (fun i _ => int i)] at cmp
  have clean := Finset.sum_le_sum (s := chart) (fun i hi => (per i hi).1)
  rw [Finset.sum_const,nsmul_eq_mul] at clean
  have Cfast : 0 ≤ wilsonVacuumLocalThermalConstant a := by
    unfold wilsonVacuumLocalThermalConstant
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  exact cmp.trans (add_le_add (clean.trans (mul_le_mul_of_nonneg_right count
    (show 0 ≤ E by unfold E; positivity))) le_rfl)

theorem framed_mask_action_le_chart_thermal_add_exterior
    (hn : 2 ≤ n.val) {β ρ : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ)
    (H R G : Finset (PinnedLink N a n)) (buffer : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    {C : ℝ} (C0 : 0 ≤ C)
    (thermal : ∀ v ∈ G \ H, β*(∫ z,(framedMaskChord H G U v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C) :
    let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
    (∫ z, |pinnedContourLogAction β (q z).1 (q z).2 R| ∂wilsonStationaryPairPathLaw β N) ≤
      (G.card:ℝ)*(pinnedIncidentCapacity a:ℝ)*(16*(1+ρ⁻¹)*C+8*ρ*wilsonVacuumLocalThermalConstant a) +
        ∫ z, |∑ i ∈ pinnedCutInteractionsOffMatches (H ∪ G) R,
          pinnedInteractionLogCharge β (q z).1 (q z).2 R i| ∂wilsonStationaryPairPathLaw β N := by
  simpa only [one_mul] using
    framed_mask_action_le_chart_thermal_add_weighted_exterior hn hβ hρ H R G buffer U Um
      matched (fun _ => 1) (BM.const 1) (fun _ => zero_le_one) (fun _ => le_rfl) C0 thermal

/-- When every native interaction has one unmatched exterior color,
its complete cut is paid by the marked chart addresses. -/
theorem framed_mask_action_le_exterior_monochromatic_thermal
    (hn : 2 ≤ n.val) {β ρ : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ)
    (H R G : Finset (PinnedLink N a n)) (buffer : ∀ e : Tile a n, (Fin.last N,e) ∉ R)
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (outside : pinnedCutInteractionsOffMatches (H ∪ G) R = ∅) {C : ℝ} (C0 : 0 ≤ C)
    (thermal : ∀ v ∈ G \ H, β*(∫ z,(framedMaskChord H G U v z)^2
      ∂wilsonStationaryPairPathLaw β N) ≤ C) :
    let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
    (∫ z, |pinnedContourLogAction β (q z).1 (q z).2 R| ∂wilsonStationaryPairPathLaw β N) ≤
      (G.card:ℝ)*(pinnedIncidentCapacity a:ℝ)*(16*(1+ρ⁻¹)*C+8*ρ*wilsonVacuumLocalThermalConstant a) := by
  simpa only [outside,Finset.sum_empty,abs_zero,integral_zero,add_zero] using
    framed_mask_action_le_chart_thermal_add_exterior hn hβ hρ H R G buffer U Um matched C0 thermal

end

end Foundations.Substitutions.WilsonTick
