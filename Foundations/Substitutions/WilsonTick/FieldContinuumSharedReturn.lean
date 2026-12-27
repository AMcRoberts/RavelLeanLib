import Foundations.Substitutions.WilsonTick.FieldContinuumEndReturnThermal

/-! Two occurrences of one finite return family on the original
stationary Wilson history. Both use the same ordered fillings at
each refinement and have separate recorded time windows. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators ENNReal Quaternion

noncomputable section

def returnWindowStart (size gap : ℕ) (endIndex : Bool) : ℕ :=
  if endIndex then 2*size+gap+3 else 1

def returnWindowShift (a : Axis) (size gap : ℕ) (endIndex : Bool) : Cover :=
  fun i => if i = a then (size + returnWindowStart size gap endIndex : ℕ) else 0

theorem return_window_recorded (a : Axis) {size gap : ℕ}
    (endIndex : Bool) (x : Cover) (cap : (x a).natAbs ≤ size)
    (nf : Side) (volume : 4*size+gap+4 < nf.val) :
    let start := returnWindowStart size gap endIndex
    let read := (exchangeTorusSite nf (returnWindowShift a size gap endIndex+x) a).val
    start ≤ read ∧ read ≤ start+2*size := by
  intro start read
  let v : ℤ := (size:ℤ)+start+x a
  have lo : (start:ℤ) ≤ v := by dsimp [v]; omega
  have hi : v ≤ (start:ℤ)+2*size := by dsimp [v]; omega
  have pos : 0 ≤ v := by omega
  have bound : v.toNat < nf.val := by
    have hs : start ≤ 2*size+gap+3 := by
      dsimp only [start,returnWindowStart]
      split_ifs <;> omega
    omega
  have addr : exchangeTorusSite nf (returnWindowShift a size gap endIndex+x) a = (v.toNat : Per nf) := by
    have hv : (v:Per nf) = (v.toNat:Per nf) := by rw [← Int.cast_natCast,Int.toNat_of_nonneg pos]
    rw [← hv]
    simp [exchangeTorusSite,returnWindowShift,v,start,Pi.add_apply,Nat.cast_add,Int.cast_add,add_assoc]
  change start ≤ (exchangeTorusSite nf (returnWindowShift a size gap endIndex+x) a).val ∧
    (exchangeTorusSite nf (returnWindowShift a size gap endIndex+x) a).val ≤ start+2*size
  rw [addr,ZMod.val_natCast_of_lt bound]
  omega

private theorem return_reads_append_left {n : Side} (b : Site n) (p q : Walk) :
    ∀ e ∈ returnReadLinks b p, e ∈ returnReadLinks b (p++q) := by
  induction p generalizing b with
  | nil => simp [returnReadLinks]
  | cons d p ih =>
    simp only [List.cons_append,returnReadLinks,List.mem_cons]
    exact fun e => Or.imp id (ih _ e)

variable {a : Axis} {n : Side} {N : ℕ}

private def sharedChartRow (b v : Row a n) : Cover :=
  fun d => if hd : d = a then 0 else ((v ⟨d,hd⟩-b ⟨d,hd⟩).val : ℤ)

/-- The actual off-tree members of one held collar, with every
original straddling incidence in its weight. -/
def sharedHeldEndEnergy {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z : PairedHistory N a n) : ℝ :=
  ∑ v ∈ heldCutCycleMembers F, heldCutMemberWeight R v*heldBasedChordSq F v z

private theorem shared_held_end_energy_bm {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) : BM (sharedHeldEndEnergy F) := by
  classical
  have read (v : {v // wilsonShellInterior R v}) : BM (heldBasedChordSq F v) := by
    let read (x : ShellInteriorField R) := F.basedLink x v
    have rc : Continuous read :=
      (((F.continuous_transport v.1.2.1).mul (continuous_apply v)).mul
        ((F.continuous_transport (forward a v.1.2.1 v.1.2.2)).inv))
    let l (u : SUtwo.El) := (Orient.lift u : ℍ[ℝ])
    have lc : Continuous l := continuous_subtype_val.comp Orient.lift_cont
    have c : Continuous (fun x => (returnChord (read x).1 (read x).2)^2) :=
      ((lc.comp rc.fst).sub (lc.comp rc.snd)).norm.pow 2
    obtain ⟨K,hK⟩ := (isCompact_univ.image c.abs).bddAbove
    exact ⟨c.measurable.comp (measurable_fst.comp (joinStationaryShell R).symm.measurable),
      K,fun z => hK ⟨((joinStationaryShell R).symm z).1,Set.mem_univ _,rfl⟩⟩
  have sum (U : Finset {v // wilsonShellInterior R v}) :
      BM (fun z => ∑ v ∈ U,heldCutMemberWeight R v*heldBasedChordSq F v z) := by
    induction U using Finset.induction_on with
    | empty => simpa using (BM.const (X := PairedHistory N a n) 0)
    | @insert v U h ih =>
      simp only [Finset.sum_insert h]
      have b := (BM.const (heldCutMemberWeight R v)).mul (read v)
      simpa only [zero_sub,sub_neg_eq_add] using b.sub ((BM.const 0).sub ih)
  exact sum _

private theorem shared_held_end_energy_nonneg {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (z : PairedHistory N a n) : 0 ≤ sharedHeldEndEnergy F z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem retained_joint_mark {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W A : X → ℝ} (wb : BM W) (ab : BM A)
    (w0 : ∀ z, 0 ≤ W z) (a0 : ∀ z, 0 ≤ A z) {ε B : ℝ} (ε0 : 0 < ε)
    (pay : (∫ z,W z*A z ∂μ) ≤ B) :
    let good := {z | A z ≤ ε}
    MeasurableSet good ∧ (∫ z,W z ∂μ) - B/ε ≤ ∫ z in good,W z ∂μ := by
  intro good
  have gm : MeasurableSet good := measurableSet_le ab.1 measurable_const
  refine ⟨gm,?_⟩
  have split : (∫ z in good,W z ∂μ) + (∫ z in goodᶜ,W z ∂μ) = ∫ z,W z ∂μ :=
    integral_add_compl gm wb.int
  have step : ε*(∫ z in goodᶜ,W z ∂μ) ≤ ∫ z,W z*A z ∂μ := by
    rw [← integral_const_mul]
    have hside : (∫ z in goodᶜ,ε*W z ∂μ) ≤ ∫ z in goodᶜ,W z*A z ∂μ := by
      apply setIntegral_mono_on
        ((wb.int.const_mul ε).integrableOn) (wb.mul ab).int.integrableOn gm.compl
      intro z hz
      have outside : ε < A z := lt_of_not_ge hz
      exact (mul_le_mul_of_nonneg_right outside.le (w0 z)).trans_eq (mul_comm _ _)
    exact hside.trans (setIntegral_le_integral (wb.mul ab).int
      (Eventually.of_forall fun z => mul_nonneg (w0 z) (a0 z)))
  have loss : (∫ z in goodᶜ,W z ∂μ) ≤ B/ε := by
    apply (le_div_iff₀ ε0).mpr
    rw [mul_comm]
    exact step.trans pay
  linarith only [loss,split]

/-- The pointwise slow part of the native action uses the squared
held-member sum in each straddling plaquette. -/
def heldEndSlowAction {R : Finset (PinnedLink N a n)}
    (β : ℝ) (F : HeldShellForest R) (z : PairedHistory N a n) : ℝ :=
  ∑ k ∈ pinnedCutInteractions R, pinnedInteractionWeight β k*(nativeHeldCutChord R F k z)^2

private theorem held_end_slow_action_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R) (z : PairedHistory N a n) :
    0 ≤ heldEndSlowAction β F z :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pinned_interaction_weight_nonneg hβ k) (sq_nonneg _)

set_option maxHeartbeats 1150000 in
/-- The slow cut action is paid by the fixed roster of held returns.
Each occurrence is counted with its native interaction weight and
the parent occurrences disappear exactly. -/
theorem held_end_slow_action_le_shared_returns {β : ℝ} (hβ : 0 ≤ β)
    (hn : 2 ≤ n.val) {R : Finset (PinnedLink N a n)}
    (noParent : ∀ e : Tile a n, (0,e) ∉ R)
    (noVacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R)
    (F : HeldShellForest R) (z : PairedHistory N a n) :
    heldEndSlowAction β F z ≤ 4*β*sharedHeldEndEnergy F z := by
  classical
  let x := ((joinStationaryShell R).symm z).1
  let y := ((joinStationaryShell R).symm z).2
  let q := repaintPairedHistory (F.frame x)⁻¹ z
  let d (v : PinnedLink N a n) := if v ∈ R then pinnedExchangeChord q.1 q.2 v else 0
  have squares (k : PinnedInteraction N a n) :
      (pinnedInteractionMemberSum d k)^2 ≤ 4*pinnedInteractionMemberSum (fun v => (d v)^2) k := by
    rcases k with h|⟨j,e|f|f⟩
    · simp [pinnedInteractionMemberSum]
    · change (d (j.castSucc,e)+d (j.succ,e))^2 ≤ 4*(d (j.castSucc,e)^2+d (j.succ,e)^2)
      nlinarith only [sq_nonneg (d (j.castSucc,e)-d (j.succ,e)),
        sq_nonneg (d (j.castSucc,e)),sq_nonneg (d (j.succ,e))]
    · simpa only [pinnedInteractionMemberSum,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
          (f := fun k => d (j.castSucc,smallFaceMember f k))
    · simpa only [pinnedInteractionMemberSum,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
          (f := fun k => d (j.succ,smallFaceMember f k))
  have weight (k : PinnedInteraction N a n) : pinnedInteractionWeight β k ≤ β := by
    rcases k with _|⟨_,e|f|f⟩ <;> simp [pinnedInteractionWeight,hβ]
  have cap : heldEndSlowAction β F z ≤ 4*β*pinnedContourMemberSum R (fun v => (d v)^2) := by
    unfold heldEndSlowAction pinnedContourMemberSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h := (mul_le_mul_of_nonneg_right (weight k) (sq_nonneg (nativeHeldCutChord R F k z))).trans
      (mul_le_mul_of_nonneg_left (squares k) hβ)
    exact h.trans_eq (by ring)
  let c (v : {v // wilsonShellInterior R v}) := heldBasedChordSq F v z
  have chord (v : {v // wilsonShellInterior R v}) :
      (pinnedExchangeChord q.1 q.2 (v.1.1.succ,v.1.2))^2 = c v := by
    have read := held_shell_framed_occurrence_chord R F x y v
    dsimp only at read
    rw [show joinStationaryShell R (x,y) = z from (joinStationaryShell R).apply_symm_apply z] at read
    change (pinnedExchangeChord q.1 q.2 (v.1.1.succ,v.1.2))^2 = _
    rw [read]
    rfl
  have cost : (fun v : PinnedLink N a n => (d v)^2) =
      (fun v : PinnedLink N a n => Fin.cases (fun _ => (0:ℝ))
        (fun j e => if h : wilsonShellInterior R (j,e) then c ⟨(j,e),h⟩ else 0) v.1 v.2) := by
    funext v
    rcases v with ⟨t,e⟩
    induction t using Fin.cases with
    | zero =>
      change (d (0,e))^2 = 0
      simp [d,noParent e]
    | succ j =>
      by_cases hm : wilsonShellInterior R (j,e)
      · have h : (j.succ,e) ∈ R := hm
        simpa only [d,if_pos h,Fin.cases_succ,dif_pos hm] using chord ⟨(j,e),hm⟩
      · have h : (j.succ,e) ∉ R := hm
        simp [d,hm]
  have sum : (∑ v ∈ heldCutMembers R,heldCutMemberWeight R v*c v) = sharedHeldEndEnergy F z := by
    symm
    unfold sharedHeldEndEnergy heldCutCycleMembers
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv out
    have parent : v.1 ∈ F.parentOccurrences := by
      by_contra notParent
      exact out (Finset.mem_filter.mpr ⟨hv,notParent⟩)
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp parent
    have hu' := (Finset.mem_filter.mp hu).2
    have e : (⟨F.link u,F.held u hu'⟩ : {v // wilsonShellInterior R v}) = v := Subtype.ext eq
    rw [← e]
    simp [heldBasedChordSq,F.based_link_parent _ u hu',returnChord]
  rw [cost,held_member_sum_eq_weighted hn R noParent noVacuum c,sum] at cap
  exact cap

private theorem shared_travel_on_reads {U V : Links (Per n) WilsonPairedLink}
    (x : Site n) (p : Walk) (same : ∀ e ∈ returnReadLinks x p, U e = V e) :
    travel U x p = travel V x p := by
  induction p generalizing x with
  | nil => rfl
  | cons d p ih =>
    have head : U (d.used x) = V (d.used x) := same _ (List.mem_cons_self ..)
    have tail : travel U (x+d.vec) p = travel V (x+d.vec) p :=
      ih _ (fun e h => same e (List.mem_cons_of_mem _ h))
    simp only [travel,tail,Step.read]
    split <;> rw [head]

private theorem shared_travel_swap (V : Links (Per n) WilsonPairedLink)
    (x : Site n) (w : Walk) :
    travel (fun e => (V e).swap) x w = (travel V x w).swap := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    simp only [travel,ih,Step.read]
    split <;> rfl

/-- An actual pinned exchange moves the whole ordered read on
a route whose spatial occurrences all have one color. -/
theorem pinned_exchange_shared_return_read (E : Finset (PinnedLink N a n))
    (safe : ∀ e : Tile a n, (0,e) ∉ E)
    (z : PairedHistory N a n) (x : Site n) (w : Walk) (moves : Bool)
    (colors : WilsonFineRouteColor E x w moves) :
    let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) x w
    travel (HeldShellForest.nativeHistoryLinks z.1 (exchangePinnedHistory E z.2)) x w =
      if moves then u.swap else u := by
  intro u
  classical
  have allowed : Disjoint E (pinnedDisagreement N z.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨j,e⟩ hm hd
    have h : j = 0 := ((Finset.mem_filter.mp hd).2).1
    exact safe e (h ▸ hm)
  let V := HeldShellForest.nativeHistoryLinks z.1 z.2
  let Q := HeldShellForest.nativeHistoryLinks z.1 (exchangePinnedHistory E z.2)
  have eq (l : Edge (Site n)) (hl : l ∈ returnReadLinks x w) :
      Q l = if moves then (V l).swap else V l := by
    by_cases space : l.2 ≠ a
    · obtain ⟨recorded,side⟩ := colors l hl space
      have first := fine_history_spatial_read z l space recorded
      have second := fine_history_spatial_read (z.1,exchangePinnedHistory E z.2) l space recorded
      change V l = _ at first
      change Q l = _ at second
      rw [first,second,pinnedHistoryLink_exchange z.1 z.2 E allowed]
      cases moves with
      | false => exact if_neg (fun h => Bool.noConfusion (side.mp h))
      | true => exact if_pos (side.mpr rfl)
    · have dir : l.2 = a := not_ne_iff.mp space
      have first : V l = 1 := by
        obtain ⟨p,d⟩ := l
        change d = a at dir
        subst d
        exact fine_history_time_read z p
      have second : Q l = 1 := by
        obtain ⟨p,d⟩ := l
        change d = a at dir
        subst d
        exact fine_history_time_read (z.1,exchangePinnedHistory E z.2) p
      rw [first,second]
      cases moves <;> rfl
  change travel Q x w = if moves then (travel V x w).swap else travel V x w
  cases moves
  · exact shared_travel_on_reads x w (fun l hl => eq l hl)
  · exact (shared_travel_on_reads x w (fun l hl => eq l hl)).trans (shared_travel_swap V x w)

set_option maxHeartbeats 1100000 in
/-- One native fine mask exchanges every read of the first returned
chart and preserves every read of the second. No inferred coarse
transition is used: the mask contains the actual fine addresses. -/
theorem fine_exchange_for_separated_return_charts
    {J : Type*} [Fintype J] (root : Bool → J → Site n) (word : J → Walk) (cut : ℕ)
    (near : ∀ j l, l ∈ returnReadLinks (root false j) (word j) →
      0 < (l.1 a).val ∧ (l.1 a).val < cut ∧ (l.1 a).val < N)
    (far : ∀ j l, l ∈ returnReadLinks (root true j) (word j) →
      cut ≤ (l.1 a).val ∧ (l.1 a).val < N) :
    ∃ E : Finset (PinnedLink N a n),
      (∀ e : Tile a n, (0,e) ∉ E) ∧
      (∀ e : Tile a n, (Fin.last N,e) ∉ E) ∧
      ∀ (z : PairedHistory N a n) (j : J) (endIndex : Bool),
        let u := travel (HeldShellForest.nativeHistoryLinks z.1 z.2) (root endIndex j) (word j)
        travel (HeldShellForest.nativeHistoryLinks z.1 (exchangePinnedHistory E z.2))
          (root endIndex j) (word j) = if endIndex then u else u.swap := by
  classical
  let E := Finset.univ.biUnion (fun j => wilsonFineRouteSupport N a (root false j) (word j))
  have below (v : PinnedLink N a n) (hv : v ∈ E) :
      0 < v.1.val ∧ v.1.val < cut ∧ v.1.val < N := by
    obtain ⟨j,_,hm⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨l,hl,sp,tm,eq⟩ := (Finset.mem_filter.mp hm).2
    rw [← eq]
    exact near j l hl
  have noParent (e : Tile a n) : (0,e) ∉ E := by
    intro h
    have p : (0:ℕ) < 0 := (below _ h).1
    omega
  have noTerminal (e : Tile a n) : (Fin.last N,e) ∉ E := by
    intro h
    have p : N < N := (below _ h).2.2
    omega
  refine ⟨E,noParent,noTerminal,fun z j side => ?_⟩
  cases side with
  | false =>
    have move : WilsonFineRouteColor E (root false j) (word j) true := by
      intro l hl space
      have tm : (l.1 a).val < N+1 := (near j l hl).2.2.trans (Nat.lt_succ_self _)
      refine ⟨tm,?_⟩
      simp only [iff_true]
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,space,tm,rfl⟩⟩
    exact pinned_exchange_shared_return_read E noParent z (root false j) (word j) true move
  | true =>
    have keep : WilsonFineRouteColor E (root true j) (word j) false := by
      intro l hl space
      have tm : (l.1 a).val < N+1 := (far j l hl).2.trans (Nat.lt_succ_self _)
      refine ⟨tm,?_⟩
      simp only [Bool.false_eq_true,iff_false]
      intro hm
      exact (not_le_of_gt (below _ hm).2.1) (far j l hl).1
    exact pinned_exchange_shared_return_read E noParent z (root true j) (word j) false keep

end

end Foundations.Substitutions.WilsonTick
