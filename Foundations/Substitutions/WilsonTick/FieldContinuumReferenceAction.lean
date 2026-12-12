import Foundations.Substitutions.WilsonTick.FieldContinuumLayerRepair
import Foundations.Substitutions.WilsonTick.FieldContinuumPinnedRotation

/-! A gauge sign on a row unseen by the held frame changes the two
mixed temporal reads and leaves the native stationary law invariant.
We measure its effect on the full cut action before choosing a
reference family. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- The complete interactions reach a link below a terminal slice
for the first time at its native temporal distance. Additional
terminal records can be included at that date or later. -/
theorem pinned_layers_reach_before_terminal_slice
    (B : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (slice : ∀ e : Tile a n, (t,e) ∈ B)
    (later : ∀ v ∈ B, t.val ≤ v.1.val)
    (v : PinnedLink N a n) (early : v.1.val ≤ t.val) (k : ℕ) :
    v ∈ pinnedContourLayers B k ↔ t.val ≤ v.1.val+k := by
  classical
  constructor
  · intro h
    obtain ⟨w,hw,_,near⟩ := pinned_contour_layers_time_witness B k v h
    exact (later w hw).trans near
  · have start (v : PinnedLink N a n) (eq : v.1.val = t.val) : v ∈ B := by
      have h : v = (t,v.2) := Prod.ext (Fin.ext eq) rfl
      rw [h]
      exact slice _
    induction k generalizing v with
    | zero =>
      intro close
      exact start v (by omega)
    | succ k ih =>
      intro close
      by_cases eq : v.1.val = t.val
      · exact pinned_contour_layers_mono B (Nat.zero_le _) (start v eq)
      · have lt : v.1.val < t.val := lt_of_le_of_ne early eq
        let j : Fin N := ⟨v.1.val,by have := t.isLt; omega⟩
        let w : PinnedLink N a n := (j.succ,v.2)
        let p : PinnedInteraction N a n := .inr (j,.inl v.2)
        have asc : w.1.val = v.1.val+1 := rfl
        have near : w ∈ pinnedContourLayers B k :=
          ih w (by omega) (by omega)
        have head : (j.castSucc,v.2) = v := Prod.ext (Fin.ext rfl) rfl
        have edge (x) : x ∈ pinnedInteractionSupport p ↔ x = v ∨ x = w := by
          simp [p,pinnedInteractionSupport,head,w]
        change v ∈ pinnedContourGrow (pinnedContourLayers B k)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,p,(edge v).mpr (Or.inl rfl),w,(edge w).mpr (Or.inr rfl),near⟩)

/-- Distinct native clock dates below the terminal slice occupy
distinct layers of the full plaquette sweep. -/
theorem pinned_witnesses_enter_at_distinct_layers
    (B : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (slice : ∀ e : Tile a n, (t,e) ∈ B)
    (later : ∀ v ∈ B, t.val ≤ v.1.val)
    (v w : PinnedLink N a n) (hv : v.1.val < t.val) (hw : w.1.val < t.val) :
    let j := t.val-v.1.val-1
    v ∈ pinnedContourLayers B (j+1) ∧ v ∉ pinnedContourLayers B j ∧
      (v.1.val ≠ w.1.val → j ≠ t.val-w.1.val-1) := by
  intro j
  have enters (k) := pinned_layers_reach_before_terminal_slice B t slice later v hv.le k
  refine ⟨(enters (j+1)).mpr ?_,fun h => ?_,fun he same => ?_⟩
  · dsimp only [j]
    omega
  · have close := (enters j).mp h
    dsimp only [j] at close
    omega
  · dsimp only [j] at same
    omega

/-- Assign each available clock date to one stage in the full sweep.
Several free links on a date still supply exactly one stage. -/
theorem pinned_terminal_layer_witness_roster
    (B P : Finset (PinnedLink N a n)) (t : Fin (N+1)) (M : ℕ)
    (slice : ∀ e : Tile a n, (t,e) ∈ B)
    (later : ∀ v ∈ B, t.val ≤ v.1.val)
    (window : ∀ v ∈ P, v.1.val < t.val ∧ t.val ≤ v.1.val+M) :
    ∃ I : Finset ℕ, I ⊆ Finset.range M ∧ I.card = (P.image (fun v => v.1.val)).card ∧
      ∀ k ∈ I, ∃ v ∈ P, v ∈ pinnedContourLayers B (k+1) ∧ v ∉ pinnedContourLayers B k := by
  classical
  let dates := P.image (fun v => v.1.val)
  let stage (u : ℕ) := t.val-u-1
  let I := dates.image stage
  have bounds (u : ℕ) (h : u ∈ dates) : u < t.val ∧ t.val ≤ u+M := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact window v hv
  have unique : Set.InjOn stage (↑dates : Set ℕ) := by
    intro i hi j hj h
    have li := (bounds i hi).1
    have lj := (bounds j hj).1
    dsimp only [stage] at h
    omega
  refine ⟨I,?_,Finset.card_image_of_injOn unique,?_⟩
  · intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨low,high⟩ := bounds u hu
    apply Finset.mem_range.mpr
    dsimp only [stage]
    omega
  · intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    have h := pinned_witnesses_enter_at_distinct_layers B t slice later v v
      (window v hv).1 (window v hv).1
    exact ⟨v,hv,h.1,h.2.1⟩

/-- Every other distinct recorded date gives a pivot whose two
neighboring draws are separated from every earlier pivot. -/
private theorem spaced_pivots_from_recorded_dates
    (P : Finset (PinnedLink N a n)) (hN : 2 ≤ N)
    (window : ∀ x ∈ P, 0 < x.1.val ∧ x.1.val < N) :
    ∃ M : ℕ, (P.image (fun x => x.1.val)).card ≤ 2*M ∧
      ∃ (j : ℕ → Fin N) (e : ℕ → Tile a n), (∀ k, (j k).val+1 < N) ∧
        (∀ k < M, ((j k).succ,e k) ∈ P) ∧
        ∀ k < M, ∀ i < k, (j i).val+1 < (j k).val := by
  classical
  let dates := P.image (fun x => x.1.val)
  let M := (dates.card+1)/2
  let f := dates.orderEmbOfFin rfl
  let atDate (i : Fin M) := f ⟨2*i.val,by have := i.isLt; dsimp [M] at *; omega⟩
  have locate (i : Fin M) : ∃ x ∈ P, x.1.val = atDate i := by
    apply Finset.mem_image.mp
    exact dates.orderEmbOfFin_mem rfl _
  choose x mem date using locate
  let j (k : ℕ) : Fin N :=
    if h : k<M then ⟨(x ⟨k,h⟩).1.val-1,by have := (window _ (mem ⟨k,h⟩)).2; omega⟩
    else ⟨0,by omega⟩
  let e (k : ℕ) : Tile a n := if h : k<M then (x ⟨k,h⟩).2 else
    (0,⟨a+1,(show ∀ a : Axis, a+1 ≠ a by decide) a⟩)
  have clock (k : ℕ) (hk : k<M) : (j k).val+1 = atDate ⟨k,hk⟩ := by
    have h := (window _ (mem ⟨k,hk⟩)).1
    simp only [j,dif_pos hk]
    change (x ⟨k,hk⟩).1.val-1+1 = _
    rw [Nat.sub_add_cancel (by omega),date]
  refine ⟨M,by dsimp [M,dates]; omega,j,e,?_,?_,?_⟩
  · intro k
    by_cases hk : k<M
    · rw [clock k hk,← date]
      exact (window _ (mem ⟨k,hk⟩)).2
    · simp only [j,dif_neg hk,Fin.val_mk,zero_add]
      omega
  · intro k hk
    have h : ((j k).succ,e k) = x ⟨k,hk⟩ :=
      Prod.ext (Fin.ext ((clock k hk).trans (date ⟨k,hk⟩).symm)) (by simp [e,hk])
    exact h.symm ▸ mem ⟨k,hk⟩
  · intro k hk i hi
    have hi' := hi.trans hk
    have lt : 2*i+1 < 2*k := by omega
    have room : 2*k < dates.card := by dsimp [M] at hk; omega
    let mid : Fin dates.card := ⟨2*i+1,lt.trans room⟩
    have before : atDate ⟨i,hi'⟩ < f mid := f.strictMono (show 2*i < 2*i+1 by omega)
    have after : f mid < atDate ⟨k,hk⟩ := f.strictMono lt
    rw [clock i hi']
    have h := clock k hk
    omega

private theorem centered_pivot_cap_clock_threshold {lambda c B : ℝ}
    (hl : 1 < lambda) (c0 : 0 < c) (B0 : 0 < B) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ β : ℝ, 1 ≤ β → β ≤ B*(m+1) →
      ∀ M : ℕ, c*lambda^m ≤ 2*(M:ℝ) → Real.log 2 ≤ (centeredPivotCapFloor β)^2*(M:ℝ) := by
  let D := (centeredPivotCapFloor 1)^2
  have D0 : 0 < D := by unfold D centeredPivotCapFloor; positivity
  let ε := c*D/(2*(Real.log 2+1)*B^4)
  have ε0 : 0 < ε := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold ε
    positivity
  have grows : Tendsto (fun m : ℕ => ((m:ℝ)+1)^4/lambda^m) atTop (nhds 0) := by
    have h := ((tendsto_pow_const_div_const_pow_of_one_lt 4 hl).comp (tendsto_add_atTop_nat 1)).const_mul lambda
    convert h using 1
    · funext m
      simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp [(pow_pos (zero_lt_one.trans hl) m).ne',(zero_lt_one.trans hl).ne'] <;> ring
    · simp
  obtain ⟨depth,small⟩ := Filter.eventually_atTop.1 (grows.eventually (gt_mem_nhds ε0))
  refine ⟨depth,fun m hm β hβ slope M many => ?_⟩
  have lambdaPos : 0 < lambda^m := pow_pos (zero_lt_one.trans hl) _
  have β0 : 0 < β := zero_lt_one.trans_le hβ
  have small' : ((m:ℝ)+1)^4 < ε*lambda^m := (div_lt_iff₀ lambdaPos).mp (small m hm)
  have coef0 : 0 < 2*(Real.log 2+1)*B^4 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  have top := mul_lt_mul_of_pos_left small' coef0
  have norm : 2*(Real.log 2+1)*B^4*(ε*lambda^m) = c*D*lambda^m := by
    unfold ε
    field_simp [coef0.ne']
  rw [norm] at top
  have large := mul_le_mul_of_nonneg_right many D0.le
  have ps : β^4 ≤ B^4*((m:ℝ)+1)^4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ β0.le slope 4
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have enough : Real.log 2*β^4 ≤ D*(M:ℝ) := by
    nlinarith only [large,top,mul_le_mul_of_nonneg_left ps (show 0 ≤ 2*(Real.log 2+1) by positivity),
      pow_nonneg β0.le 4]
  have scale : (centeredPivotCapFloor β)^2*β^4 = D := by
    unfold D centeredPivotCapFloor
    field_simp [β0.ne',Real.pi_pos.ne']
    <;> ring
  apply le_of_mul_le_mul_right _ (pow_pos β0 4)
  rw [mul_right_comm,scale]
  exact enough

/-- At most linear growth of the bare coupling leaves enough
spaced, literal return dates in one refined rail block to remove
half the native centered-pivot survivor. All cuts use the same
placed chart and original stationary law. -/
theorem pisot_refined_centered_block_pays_half
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Axis → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (r : ℕ) {C : ℝ} (C0 : 0 < C) :
    ∃ depth : ℕ, ∀ m ≥ depth, ∀ (u v : List Axis), u ≠ [] →
      ∀ (c : Cover) (extra : Finset Cover),
        let w := u.flatMap (sigma.iter m)
        let w' := v.flatMap (sigma.iter m)
        ∃ (t : Cover) (lim : ℕ), ∀ (n : Side) (N : ℕ), lim ≤ N → N < n.val →
          let tube := nativeRailAddresses a n N t (railTubeLinks a r c w w')
          let Ref := nativeRailAddresses a n N t (railReferenceLinks a c w)
          (∀ x ∈ extra, ∀ d : Axis, ((exchangeTorusSite n (t+x) d).val:ℤ) = (t+x) d) ∧
          ∃ (F : HeldShellForest tube) (P : Finset (PinnedLink N a n))
            (M : ℕ) (j : ℕ → Fin N) (e : ℕ → Tile a n)
            (room : ∀ k, (j k).val+1 < N),
            Ref ⊆ F.frameSupport ∧ Disjoint P F.frameSupport ∧
            (∀ k < M, ((j k).succ,e k) ∈ P) ∧
            (∀ k < M, ∀ i < k, (j i).val+1 < (j k).val) ∧
            ∀ {β : ℝ}, 1 ≤ β → β ≤ C*(m+1) →
              (∫ z,∏ k ∈ Finset.range M,
                |contourOdds (centeredPivotAction β (j k) (room k) (e k) z)|
                ∂wilsonStationaryPairPathLaw β N) ≤ 1/2 := by
  classical
  obtain ⟨rate,Qs,initial,rate0,Qs0,place⟩ :=
    pisot_refined_rail_supplies_distinct_clock_witnesses sigma pisot irr lengths a r
  obtain ⟨scale,enough⟩ := centered_pivot_cap_clock_threshold pisot.2.1 rate0 C0
  refine ⟨max initial scale,fun m hm u v nonempty c extra => ?_⟩
  intro w w'
  obtain ⟨t,lim,placed⟩ := place m ((le_max_left _ _).trans hm) u v nonempty c extra
  refine ⟨t,lim,fun n N wide inside => ?_⟩
  intro tube Ref
  obtain ⟨keep,F,P,held,dis,full,_,good⟩ := placed n N wide inside
  have nonemptyP : P.Nonempty := by
    have p := (mul_pos rate0 (pow_pos (zero_lt_one.trans pisot.2.1) m)).trans full
    have someDate : (P.image (fun y => y.1.val)).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast p)
    obtain ⟨d,hd⟩ := someDate
    obtain ⟨x,hx,_⟩ := Finset.mem_image.mp hd
    exact ⟨x,hx⟩
  have N2 : 2 ≤ N := by
    obtain ⟨x,hx⟩ := nonemptyP
    have h := (good x hx).1
    omega
  have hn : 3 ≤ n.val := by omega
  obtain ⟨M,count,j,e,room,selected,spaced⟩ :=
    spaced_pivots_from_recorded_dates P N2 (fun y hy => (good y hy).1)
  refine ⟨keep,F,P,M,j,e,room,held,dis,selected,spaced,fun {β} hβ upper => ?_⟩
  have rateBound : rate*lambda^m ≤ 2*(M:ℝ) :=
    full.le.trans (by exact_mod_cast count)
  exact centered_pivot_block_pays_half hn hβ M j room e spaced
    (enough m ((le_max_right _ _).trans hm) β hβ upper M rateBound)

/-- Use the same recorded frame after adjoining more held addresses. -/
def extendHeldShellFrame {H R : Finset (PinnedLink N a n)} (keep : H ⊆ R)
    (U : ShellInteriorField H → Thread SUtwo a n) : ShellInteriorField R → Thread SUtwo a n :=
  fun x => U (fun v => x ⟨v.1,keep v.2⟩)

theorem extend_held_shell_frame_measurable {H R : Finset (PinnedLink N a n)}
    (keep : H ⊆ R) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U) :
    Measurable (extendHeldShellFrame keep U) := by
  apply Um.comp (measurable_pi_lambda _ ?_)
  intro v
  exact measurable_pi_apply (⟨v.1,keep v.2⟩ : {w // wilsonShellInterior R w})

/-- The complete exterior exchange uses the signed action of the
paid interior exchange. The enlarged held set uses the original
frame and keeps exactly the same matched addresses there. -/
theorem selected_shell_completion_action (β : ℝ)
    (H E : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (z : PairedHistory N a n) :
    selectedShellLogAction β (H ∪ E) (extendHeldShellFrame Finset.subset_union_left U) z =
      heldFramedMaskAction β H U E z := by
  classical
  let u := U ((joinStationaryShell H).symm z).1
  let q := repaintPairedHistory u⁻¹ z
  have frame :
      extendHeldShellFrame (R := H ∪ E) Finset.subset_union_left U
        ((joinStationaryShell (H ∪ E)).symm z).1 = u := by
    rfl
  have parity : (H ∪ E) ∆ E = H \ E := by
    ext v
    by_cases hH : v ∈ H <;> by_cases hE : v ∈ E <;> simp [Finset.mem_symmDiff,hH,hE]
  have quiet : pinnedCutInteractionsOffMatches H ((H ∪ E) ∆ E) = ∅ := by
    rw [parity]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,⟨v,hv,hH⟩,_⟩ := Finset.mem_filter.mp hi
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hH).1
  unfold selectedShellLogAction heldFramedMaskAction
  rw [frame]
  exact pinned_contour_action_eq_of_off_tree_parity β q.1 q.2 H (H ∪ E) E (matched z) quiet

/-- Extend both cuts by the same exterior convention. Their full
exchanges disagree exactly at the old relative addresses, including
when the exterior extends to the vacuum parent and the terminal draw. -/
theorem selected_shell_completion_relative_addresses
    (H E F : Finset (PinnedLink N a n)) (eH : Disjoint E H) (fH : Disjoint F H) :
    (Finset.univ \ (H ∪ E)) ∆ (Finset.univ \ (H ∪ F)) = E ∆ F := by
  classical
  ext v
  by_cases h : v ∈ H
  · have e : v ∉ E := fun i => Finset.disjoint_left.mp eH i h
    have f : v ∉ F := fun i => Finset.disjoint_left.mp fH i h
    simp [Finset.mem_symmDiff,h,e,f]
  · by_cases e : v ∈ E <;> by_cases f : v ∈ F <;> simp [Finset.mem_symmDiff,h,e,f]

/-- Holding an additional matched record has the same effect as
exchanging that record in the common frame. This extends a complete
cut through the held rail without changing any output coordinate. -/
theorem completed_shell_exchange_ignores_matched
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (safe : ∀ e : Tile a n, (0,e) ∉ H ∪ R) (z : PairedHistory N a n)
    (matched : ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2) :
    exchangeSelectedShell (H ∪ R) (extendHeldShellFrame Finset.subset_union_left U) z =
      exchangeSelectedShell R (fun _ => U ((joinStationaryShell H).symm z).1) z := by
  classical
  let u := U ((joinStationaryShell H).symm z).1
  let V := extendHeldShellFrame (R := H ∪ R) Finset.subset_union_left U
  let x := exchangeSelectedShell (H ∪ R) V z
  let y := exchangeSelectedShell R (fun _ => u) z
  have small (e : Tile a n) : (0,e) ∉ R := fun h => safe e (Finset.mem_union_right _ h)
  have hV : V ((joinStationaryShell (H ∪ R)).symm z).1 = u := rfl
  have shape (v : PinnedLink N a n) : pinnedHistoryLink x.1 x.2 v = pinnedHistoryLink y.1 y.2 v := by
    have X := exchange_selected_shell_link_read (H ∪ R) V safe z v
    have Y := exchange_selected_shell_link_read R (fun _ => u) small z v
    dsimp only at X Y
    rw [hV] at X
    rw [X,Y]
    by_cases inR : v ∈ R
    · simp only [if_pos inR,if_pos (Finset.mem_union_right H inR)]
    by_cases inH : v ∈ H
    · rw [if_pos (Finset.mem_union_left R inH),if_neg inR]
      let p := pinnedHistoryLink z.1 z.2 v
      have repaint (q : Thread SUtwo a n) : let w := repaintPairedHistory q z
          pinnedHistoryLink w.1 w.2 v =
            (p.1,q v.2.1*p.2*(q (forward a v.2.1 v.2.2))⁻¹) := by
        rcases v with ⟨i,e⟩
        induction i using Fin.cases <;> rfl
      have hp := matched v inH
      change (pinnedHistoryLink (repaintPairedHistory u⁻¹ z).1 (repaintPairedHistory u⁻¹ z).2 v).1 = _ at hp
      rw [repaint u⁻¹] at hp
      simp only [Pi.inv_apply,inv_inv] at hp
      refine Prod.ext hp ?_
      change p.2 = u v.2.1*p.1*(u (forward a v.2.1 v.2.2))⁻¹
      rw [hp]
      group
    · rw [if_neg (by simp [inH,inR]),if_neg inR]
  apply Prod.ext
  · apply Prod.ext <;> funext e
    · exact congrArg Prod.fst (shape (0,e))
    · exact congrArg Prod.snd (shape (0,e))
  · funext j
    apply Prod.ext <;> funext e
    · exact congrArg Prod.fst (shape (j.succ,e))
    · exact congrArg Prod.snd (shape (j.succ,e))

/-- A completed exchange preserves the read at its held end and
reverses the read at the other end in the recorded gauge. -/
theorem selected_shell_complete_read_odd
    (R : Finset (PinnedLink N a n)) (U : ShellInteriorField R → Thread SUtwo a n)
    (safe : ∀ e : Tile a n, (0,e) ∉ R) (s t : Fin (N+1))
    (S D : Finset (Tile a n)) (source : ∀ e ∈ S, (s,e) ∈ R)
    (target : ∀ e ∈ D, (t,e) ∉ R)
    (f g : Leaf SUtwo a n → ℝ)
    (locf : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (locg : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (inv : ∀ u X, g (repaint a X u) = g X) (z : PairedHistory N a n) :
    let read := fun w : PairedHistory N a n =>
      let X := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
      (f (X s).1-f (X s).2)*(g (X t).1-g (X t).2)
    read (exchangeSelectedShell R U z) = -read z := by
  classical
  intro read
  let w := exchangeSelectedShell R U z
  let u := U ((joinStationaryShell R).symm z).1
  let X := Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2
  let Y := Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2
  have hold (e : Tile a n) (he : e ∈ S) : ((Y s).1 e,(Y s).2 e) = ((X s).1 e,(X s).2 e) :=
    exchange_selected_shell_fixes_interior R U safe z (s,e) (source e he)
  have swap (e : Tile a n) (he : e ∈ D) :
      ((Y t).1 e,(Y t).2 e) = (repaint a (X t).2 u⁻¹ e,repaint a (X t).1 u e) := by
    have out := exchange_selected_shell_link_read R U safe z (t,e)
    dsimp only at out
    rw [if_neg (target e he)] at out
    simpa only [Y,X,w,u,pinnedHistoryLink,repaint,Pi.inv_apply,inv_inv] using out
  have fs : f (Y s).1 = f (X s).1 := locf _ _ fun e he => (Prod.mk.inj (hold e he)).1
  have ft : f (Y s).2 = f (X s).2 := locf _ _ fun e he => (Prod.mk.inj (hold e he)).2
  have gs : g (Y t).1 = g (X t).2 :=
    (locg _ _ fun e he => (Prod.mk.inj (swap e he)).1).trans (inv _ _)
  have gt : g (Y t).2 = g (X t).1 :=
    (locg _ _ fun e he => (Prod.mk.inj (swap e he)).2).trans (inv _ _)
  change (f (Y s).1-f (Y s).2)*(g (Y t).1-g (Y t).2) = _
  rw [fs,ft,gs,gt]
  change (f (X s).1-f (X s).2)*(g (X t).2-g (X t).1) =
    -((f (X s).1-f (X s).2)*(g (X t).1-g (X t).2))
  ring

/-- The completed exchange acts on the full readout with precisely
the survival odds of its paid local action. -/
theorem selected_shell_completed_odd_read_survival {β : ℝ} (hβ : 0 ≤ β)
    (H E : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (safe : ∀ e : Tile a n, (0,e) ∉ H ∪ E)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (f : PairedHistory N a n → ℝ) (fb : BM f) {L : ℝ} (bound : ∀ z, |f z| ≤ L)
    (odd : ∀ z, f (exchangeSelectedShell (H ∪ E) (extendHeldShellFrame Finset.subset_union_left U) z) = -f z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    |∫ z,f z ∂μ| ≤ L*(∫ z,|contourOdds (heldFramedMaskAction β H U E z)| ∂μ) := by
  let V := extendHeldShellFrame (R := H ∪ E) Finset.subset_union_left U
  have Vm : Measurable V := extend_held_shell_frame_measurable _ U Um
  let A := selectedShellLogAction β (H ∪ E) V
  let T := exchangeSelectedShell (H ∪ E) V
  have survival := wilson_stationary_ordered_odd_read_survival hβ 1 (fun _ => A) (fun _ => T)
    (fun _ _ => (selected_shell_log_action_bm hβ _ V Vm).1)
    (fun _ _ => exchange_selected_shell_preserving hβ _ V Vm)
    (fun _ _ => exchange_selected_shell_involutive _ V)
    (fun _ _ => selected_shell_log_density hβ _ V safe)
    (by intro i j lt hj; omega) f fb (fun _ _ => odd) bound
  simp only [Finset.prod_range_one] at survival
  simpa only [A,V,selected_shell_completion_action β H E U matched] using survival

/-- A free dated witness pays for the completed exterior exchange
on any bounded read that this exchange reverses. -/
theorem dated_witness_completed_read_decay {β Q : ℝ} (hβ : 1 ≤ β) (Q0 : 0 ≤ Q)
    (hn : 3 ≤ n.val) (inside : N < n.val)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (root : F.onFrameSupport.rootVertex e.1 = F.onFrameSupport.rootVertex (forward a e.1 e.2))
    (weak : 480*wilsonVacuumLocalThermalConstant a/β ≤ 1/2)
    (thermal : β*(∫ z,F.onFrameSupport.nativeStapleClosingBill (j.val+1) e z
      ∂wilsonStationaryPairPathLaw β N) ≤ Q)
    (f : PairedHistory N a n → ℝ) (fb : BM f) {L : ℝ} (bound : ∀ z, |f z| ≤ L)
    (odd : ∀ z, f (exchangeSelectedShell (F.frameSupport ∪ {(j.succ,e)})
      (extendHeldShellFrame Finset.subset_union_left F.onFrameSupport.frame) z) = -f z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let δ := (1/2)*Real.exp (-(2*(192*Q+3*(2*max (2*Radial.K) 2))/1))
    |∫ z,f z ∂μ| ≤ L*(1-δ) := by
  classical
  intro μ δ
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let H := F.frameSupport
  let U := F.onFrameSupport.frame
  let E : Finset (PinnedLink N a n) := {(j.succ,e)}
  let A := heldFramedMaskAction β H U E
  have safe (d : Tile a n) : (0,d) ∉ H ∪ E := by
    intro h
    rcases Finset.mem_union.mp h with old|fresh
    · exact F.frameSupport_no_parent d old
    · have h := congrArg (fun v : PinnedLink N a n => v.1.val) (Finset.mem_singleton.mp fresh)
      simp at h
  have bound₀ : 0 ≤ L := (abs_nonneg (f ((1,1),fun _ => (1,1)))).trans (bound _)
  have pay := held_forest_reference_payment_from_closing_phase hn inside hβ F E j room e root
    (by simp [E,pinnedCutInteractionsOffMatches]) (fun _ => 1) (BM.const 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) one_pos Q0
    (by change 1 ≤ ∫ _ : PairedHistory N a n, (1:ℝ) ∂μ; simp) weak thermal
  have Ab := held_framed_mask_action_bm β0 H U F.onFrameSupport.continuous_frame.measurable E
  have oddsI : Integrable (fun z => |contourOdds (A z)|) μ := by
    apply (show BM (fun z => |contourOdds (A z)|) from ?_).int
    refine ⟨(continuous_contourOdds.measurable.comp Ab.1).abs,1,fun z => ?_⟩
    rw [abs_abs]
    exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have remaining : (∫ z,|contourOdds (A z)| ∂μ) ≤ 1-δ := by
    change δ ≤ ∫ z,1*(1-|contourOdds (A z)|) ∂μ at pay
    rw [show (fun z => 1*(1-|contourOdds (A z)|)) = (fun z => 1-|contourOdds (A z)|) by simp,
      integral_sub (integrable_const _) oddsI] at pay
    simp only [integral_const,probReal_univ,one_smul] at pay
    linarith only [pay]
  have full := selected_shell_completed_odd_read_survival β0 H E U F.onFrameSupport.continuous_frame.measurable
    safe (fun z _ hv => F.frameSupport_agrees z _ hv) f fb bound odd
  exact full.trans (mul_le_mul_of_nonneg_left remaining bound₀)

/-- The paid witness applies to the actual refined covariance when
its completed shell holds the source cores and exchanges the target
cores. The bound is on the original stationary Wilson law. -/
theorem refined_wilson_covariance_le_dated_completion {β Q Df Dg : ℝ}
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hfine : 3 ≤ nf.val)
    (inside : Nf < nf.val) (hβ : 1 ≤ β) (Q0 : 0 ≤ Q)
    {B : Finset (PinnedLink Nf a nf)} (F : HeldShellForest B)
    (j : Fin Nf) (room : j.val+1 < Nf) (e : Tile a nf)
    (root : F.onFrameSupport.rootVertex e.1 = F.onFrameSupport.rootVertex (forward a e.1 e.2))
    (weak : 480*wilsonVacuumLocalThermalConstant a/β ≤ 1/2)
    (thermal : β*(∫ z,F.onFrameSupport.nativeStapleClosingBill (j.val+1) e z
      ∂wilsonStationaryPairPathLaw β Nf) ≤ Q)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (src : ∀ l ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,l)
      WilsonFineRouteColor (F.frameSupport ∪ {(j.succ,e)}) p.1 p.2 true)
    (endp : ∀ l ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,l)
      WilsonFineRouteColor (F.frameSupport ∪ {(j.succ,e)}) p.1 p.2 false)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ v X, f (repaint a X v) = f X) (gInv : ∀ v X, g (repaint a X v) = g X)
    (fOsc : ∀ X Y, |f X-f Y| ≤ Df) (gOsc : ∀ X Y, |g X-g Y| ≤ Dg) :
    let δ := (1/2)*Real.exp (-(2*(192*Q+3*(2*max (2*Radial.K) 2))/1))
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤ (Df*Dg)/2*(1-δ) := by
  intro δ
  let R := F.frameSupport ∪ ({(j.succ,e)} : Finset (PinnedLink Nf a nf))
  let U := extendHeldShellFrame (R := R) Finset.subset_union_left F.onFrameSupport.frame
  let read := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
  have safe (v : Tile a nf) : (0,v) ∉ R := by
    intro hv
    rcases Finset.mem_union.mp hv with h|h
    · exact F.frameSupport_no_parent v h
    · exact Fin.succ_ne_zero _ (congrArg Prod.fst (Finset.mem_singleton.mp h)).symm
  have odd : ∀ z, read (exchangeSelectedShell R U z) = -read z :=
    refined_wilson_pair_readout_odd sigma m t b direction hn R U safe s u S D
      srcChart endChart src endp f g fLocal gLocal fInv gInv
  have cap (z) : |read z| ≤ Df*Dg := by
    unfold read refinedWilsonPairReadout
    rw [abs_mul]
    exact mul_le_mul (fOsc _ _) (gOsc _ _) (abs_nonneg _)
      (by simpa using fOsc (1 : Leaf SUtwo a n) 1)
  have h := dated_witness_completed_read_decay hβ Q0 hfine inside F j room e root weak thermal
    read (refined_wilson_pair_readout_bm sigma m t b s u f g fb gb) cap odd
  unfold read at h
  dsimp only at h
  rw [refined_wilson_pair_readout_covariance (zero_le_one.trans hβ) sigma m t b nf Nf s u f g fb gb,
    abs_mul,show |(2:ℝ)| = 2 by norm_num] at h
  change 2*|refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤ Df*Dg*(1-δ) at h
  nlinarith only [h]

/-- A later completed shell holds every record read by the earlier
action and retains its original frame. -/
private theorem completed_shell_action_fixed_by_later (β : ℝ)
    (H R S : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (nested : pinnedContourGrow R ⊆ S) (safe : ∀ e : Tile a n, (0,e) ∉ H ∪ S)
    (z : PairedHistory N a n) :
    heldFramedMaskAction β H U R
      (exchangeSelectedShell (H ∪ S) (extendHeldShellFrame Finset.subset_union_left U) z) =
      heldFramedMaskAction β H U R z := by
  classical
  let V := extendHeldShellFrame (R := H ∪ S) Finset.subset_union_left U
  let y := exchangeSelectedShell (H ∪ S) V z
  have fixed (v) (hv : v ∈ H ∪ S) :
      pinnedHistoryLink y.1 y.2 v = pinnedHistoryLink z.1 z.2 v :=
    exchange_selected_shell_fixes_interior _ _ safe z v hv
  let frame := U ((joinStationaryShell H).symm z).1
  have keep : U ((joinStationaryShell H).symm y).1 = frame := by
    apply congrArg U
    funext v
    exact fixed (v.1.1.succ,v.1.2) (Finset.mem_union_left _ v.2)
  change selectedShellLogAction β R (fun _ => U ((joinStationaryShell H).symm y).1) y =
    selectedShellLogAction β R (fun _ => frame) z
  rw [keep]
  apply selected_shell_log_action_congr
  · intro v hv
    exact fixed v (Finset.mem_union_right _ (nested (Finset.mem_union_left _ hv)))
  · intro l hl v hv
    obtain ⟨_,⟨w,hw,on⟩,_⟩ := Finset.mem_filter.mp hl
    have reach : v ∈ pinnedContourGrow R :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hv,w,hw,on⟩)
    exact fixed v (Finset.mem_union_right _ (nested reach))

/-- Carry the complete Wilson sweep through one matched frame. The
original source and target colors determine the read, and later cuts
fix the full support of each earlier action. -/
theorem refined_wilson_covariance_le_completed_shell_sweep {β Df Dg : ℝ} (hβ : 0 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ v X, f (repaint a X v) = f X) (gInv : ∀ v X, g (repaint a X v) = g X)
    (fOsc : ∀ X Y, |f X-f Y| ≤ Df) (gOsc : ∀ X Y, |g X-g Y| ≤ Dg)
    {B : Finset (PinnedLink Nf a nf)} (F : HeldShellForest B)
    (M : ℕ) (R : ℕ → Finset (PinnedLink Nf a nf))
    (padded : ∀ k < M, ∀ e : Tile a nf, (0,e) ∉ R k)
    (nested : ∀ i k, i < k → k < M → pinnedContourGrow (R i) ⊆ R k)
    (src : ∀ k < M, ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      WilsonFineRouteColor (R k) p.1 p.2 true)
    (endp : ∀ k < M, ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      WilsonFineRouteColor (R k) p.1 p.2 false) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let A := heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(∫ z,∏ k ∈ Finset.range M, |contourOdds (A (R k) z)| ∂μ) := by
  classical
  intro μ A
  let H := F.frameSupport
  let U := F.onFrameSupport.frame
  let V (k : ℕ) := extendHeldShellFrame (R := H ∪ R k) Finset.subset_union_left U
  let T k := exchangeSelectedShell (H ∪ R k) (V k)
  let C k := selectedShellLogAction β (H ∪ R k) (V k)
  let read := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
  have Vm (k) : Measurable (V k) := extend_held_shell_frame_measurable _ _ F.onFrameSupport.continuous_frame.measurable
  have safe (k) (hk : k < M) (e : Tile a nf) : (0,e) ∉ H ∪ R k := by
    intro he
    exact (Finset.mem_union.mp he).elim (F.frameSupport_no_parent e) (padded k hk e)
  have common (k) (z) : C k z = A (R k) z :=
    selected_shell_completion_action β H (R k) U (fun z _ h => F.frameSupport_agrees z _ h) z
  have earlier (i k) (hi : i < k) (hk : k < M) (z : PairedHistory Nf a nf) : C i (T k z) = C i z := by
    rw [common,common]
    exact completed_shell_action_fixed_by_later β H (R i) (R k) U (nested i k hi hk) (safe k hk) z
  have odd (k) (hk : k < M) (z : PairedHistory Nf a nf) : read (T k z) = -read z := by
    have shape := completed_shell_exchange_ignores_matched H (R k) U (safe k hk) z
      (fun _ hv => F.frameSupport_agrees z _ hv)
    change read (exchangeSelectedShell (H ∪ R k) (V k) z) = _
    rw [shape]
    exact refined_wilson_pair_readout_odd sigma m t b direction hn _ _ (padded k hk) s u S D
      srcChart endChart (src k hk) (endp k hk) f g fLocal gLocal fInv gInv z
  have cap (z) : |read z| ≤ Df*Dg := by
    unfold read refinedWilsonPairReadout
    rw [abs_mul]
    exact mul_le_mul (fOsc _ _) (gOsc _ _) (abs_nonneg _)
      (by simpa using fOsc (1 : Leaf SUtwo a n) 1)
  have survive := wilson_stationary_ordered_odd_read_survival hβ M C T
    (fun k _ => (selected_shell_log_action_bm hβ _ _ (Vm k)).1)
    (fun k _ => exchange_selected_shell_preserving hβ _ _ (Vm k))
    (fun k _ => exchange_selected_shell_involutive _ (V k))
    (fun k hk => selected_shell_log_density hβ _ _ (safe k hk))
    earlier read (refined_wilson_pair_readout_bm sigma m t b s u f g fb gb) odd cap
  dsimp only at survive
  simp_rw [common] at survive
  unfold read at survive
  rw [refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb,
    abs_mul,show |(2:ℝ)| = 2 by norm_num] at survive
  nlinarith only [survive]

/-- The completed native sweep pays its exact common submeasure at
each cut. On the recorded source and held rail, all payments plus
the final surviving law give the original Wilson marginal. -/
theorem completed_native_sweep_common_partition {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (seed : Finset (PinnedLink N a n)) (M : ℕ)
    (guard : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers seed M)
    {Y : Type*} [MeasurableSpace Y] (read : PairedHistory N a n → Y) (readm : Measurable read)
    (sourceRead : ∀ z z' : PairedHistory N a n,
      (∀ v ∈ F.frameSupport ∪ seed, pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink z'.1 z'.2 v) →
      read z = read z') :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let R := pinnedContourLayers seed
    let A k := heldFramedMaskAction β H U (R k)
    let T k := exchangeSelectedShell (H ∪ R k) (extendHeldShellFrame Finset.subset_union_left U)
    let W k z := ∏ i ∈ Finset.range k, |contourOdds (A i z)|
    let ρ k := μ.withDensity (fun z => ENNReal.ofReal (W k z))
    let common k := ρ k ⊓ (ρ k).map (T k)
    (∀ k < M,
      (ρ k).map (T k) = (ρ k).withDensity (fun z => ENNReal.ofReal (Real.exp (-A k z))) ∧
      common k = μ.withDensity (fun z => ENNReal.ofReal (W k z*min 1 (Real.exp (-A k z)))) ∧
      (common k).map read + (ρ (k+1)).map read = (ρ k).map read) ∧
    ((∑ k ∈ Finset.range M, (common k).map read) + (ρ M).map read = μ.map read) ∧
    (∑ k ∈ Finset.range M, ∫ z,W k z*min 1 (Real.exp (-A k z)) ∂μ) + (∫ z,W M z ∂μ) = 1 := by
  intro μ H U R A T W ρ common
  let V (k : ℕ) := extendHeldShellFrame (R := H ∪ R k) Finset.subset_union_left U
  let Um := F.onFrameSupport.continuous_frame.measurable
  have Vm (k : ℕ) : Measurable (V k) := extend_held_shell_frame_measurable _ U Um
  have safe (k : ℕ) (hk : k < M) (e : Tile a n) : (0,e) ∉ H ∪ R k := by
    intro h
    exact (Finset.mem_union.mp h).elim (F.frameSupport_no_parent e)
      (fun h => guard e (pinned_contour_layers_mono seed hk.le h))
  refine stationary_ordered_survivor_partition hβ M A T
    (fun k _ => (held_framed_mask_action_bm hβ H U Um (R k)).1)
    (fun k _ => exchange_selected_shell_preserving hβ _ _ (Vm k))
    (fun k _ => exchange_selected_shell_involutive _ (V k))
    ?_ ?_ read readm ?_
  · intro k hk z
    have density := selected_shell_log_density hβ (H ∪ R k) (V k) (safe k hk) z
    dsimp only at density
    rw [selected_shell_completion_action β H (R k) U (fun w _ hv => F.frameSupport_agrees w _ hv)] at density
    exact density
  · intro i k hi hk z
    exact completed_shell_action_fixed_by_later β H (R i) (R k) U
      (pinned_contour_layers_mono seed hi) (safe k hk) z
  · intro k hk z
    apply sourceRead
    intro v hv
    have held : v ∈ H ∪ R k := by
      rcases Finset.mem_union.mp hv with h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (pinned_contour_layers_mono seed (Nat.zero_le k) h)
    exact exchange_selected_shell_fixes_interior _ _ (safe k hk) z v held

/-- Complete the native source sweep on its actual chronologically
separated endpoints. Its color data come from the literal refined
routes at the same placement as the held forest. -/
theorem refined_wilson_covariance_le_completed_native_sweep {β Df Dg : ℝ} (hβ : 0 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ v X, f (repaint a X v) = f X) (gInv : ∀ v X, g (repaint a X v) = g X)
    (fOsc : ∀ X Y, |f X-f Y| ≤ Df) (gOsc : ∀ X Y, |g X-g Y| ≤ Dg)
    {B : Finset (PinnedLink Nf a nf)} (F : HeldShellForest B) (M : ℕ) :
    let source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    (∀ v ∈ source, M < v.1.val) →
    (∀ v ∈ source, ∀ w ∈ target, v.1.val+M < w.1.val) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let A := heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(∫ z,∏ k ∈ Finset.range M, |contourOdds (A (pinnedContourLayers source k) z)| ∂μ) := by
  intro source target buffer gap μ A
  obtain ⟨padded,nested,src,endp⟩ := refined_wilson_core_gap_shells sigma m t b nf Nf s u S D M
    recordSrc recordEnd buffer gap
  exact refined_wilson_covariance_le_completed_shell_sweep hβ sigma m t b direction nf Nf hn s u S D
    srcChart endChart f g fb gb fLocal gLocal fInv gInv fOsc gOsc F M
    (pinnedContourLayers source) padded nested src endp

/-- The complete sweep bounds the actual connected read by the
mass left after subtracting each cut's common submeasure. -/
theorem refined_wilson_covariance_le_completed_native_unmatched_mass {β Df Dg : ℝ} (hβ : 0 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ v X, f (repaint a X v) = f X) (gInv : ∀ v X, g (repaint a X v) = g X)
    (fOsc : ∀ X Y, |f X-f Y| ≤ Df) (gOsc : ∀ X Y, |g X-g Y| ≤ Dg)
    {B : Finset (PinnedLink Nf a nf)} (F : HeldShellForest B) (M : ℕ) :
    let source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    (∀ v ∈ source, M < v.1.val) →
    (∀ v ∈ source, ∀ w ∈ target, v.1.val+M < w.1.val) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let A k := heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (pinnedContourLayers source k)
    let W k z := ∏ i ∈ Finset.range k, |contourOdds (A i z)|
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*(1-∑ k ∈ Finset.range M, ∫ z,W k z*min 1 (Real.exp (-A k z)) ∂μ) := by
  intro source target buffer gap μ A W
  have guard (e : Tile a nf) : (0,e) ∉ pinnedContourLayers source M := by
    intro h
    obtain ⟨v,hv,_,time⟩ := pinned_contour_layers_time_witness source M (0,e) h
    have late := buffer v hv
    simp only [Fin.val_zero,zero_add] at time
    exact (not_lt_of_ge time) late
  have mass := (completed_native_sweep_common_partition hβ F source M guard
    (fun _ => ()) measurable_const (fun _ _ _ => rfl)).2.2
  have cov := refined_wilson_covariance_le_completed_native_sweep hβ sigma m t b direction nf Nf hn s u S D
    srcChart endChart recordSrc recordEnd f g fb gb fLocal gLocal fInv gInv fOsc gOsc F M buffer gap
  change _ ≤ (Df*Dg)/2*(∫ z,W M z ∂μ) at cov
  have remainder : (∫ z,W M z ∂μ) = 1-∑ k ∈ Finset.range M, ∫ z,W k z*min 1 (Real.exp (-A k z)) ∂μ := by
    change (∑ k ∈ Finset.range M, ∫ z,W k z*min 1 (Real.exp (-A k z)) ∂μ) +
      (∫ z,W M z ∂μ) = 1 at mass
    linarith only [mass]
  rwa [remainder] at cov

/-- The negative identity in the centre of the native gauge group. -/
def centralNegative : SUtwo.El :=
  Bridge.Φ ⟨(-1 : ℍ[ℝ]),by
    rw [Metric.mem_sphere,dist_zero_right,norm_neg,norm_one]⟩

theorem lift_centralNegative : (Orient.lift centralNegative : ℍ[ℝ]) = -1 := by
  unfold centralNegative
  rw [Orient.lift_Φ]

theorem centralNegative_comm (u : SUtwo.El) : centralNegative*u = u*centralNegative := by
  apply Orient.lift_inj
  rw [Orient.lift_mul,Orient.lift_mul,lift_centralNegative]
  simp

theorem centralNegative_inv : centralNegative⁻¹ = centralNegative := by
  apply Orient.lift_inj
  rw [Orient.lift_inv,lift_centralNegative]
  simp

private theorem price_centralNegative_mul (u : SUtwo.El) :
    SUtwo.price (centralNegative*u) = 2-SUtwo.price u := by
  have p := Bridge.price_Φ (Orient.lift (centralNegative*u))
  have q := Bridge.price_Φ (Orient.lift u)
  rw [Orient.Φ_lift,Orient.lift_mul,lift_centralNegative] at p
  rw [Orient.Φ_lift] at q
  simp only [neg_one_mul,Quaternion.re_neg] at p
  linarith only [p,q]

private def rowCentreSign (r : Row a n) : Thread SUtwo a n := by
  classical
  exact fun x => if x = r then centralNegative else 1

theorem repaint_native_pair_link (u : Thread SUtwo a n)
    (z : PairedHistory N a n) (v : PinnedLink N a n) :
    pinnedHistoryLink (repaintPairedHistory u z).1 (repaintPairedHistory u z).2 v =
      ((pinnedHistoryLink z.1 z.2 v).1,
        u v.2.1*(pinnedHistoryLink z.1 z.2 v).2*(u (forward a v.2.1 v.2.2))⁻¹) := by
  obtain ⟨t,e⟩ := v
  induction t using Fin.cases <;> rfl

/-- The chosen frame does not read a gauge sign at this row. -/
def rowUnseenByHeldFrame (H : Finset (PinnedLink N a n)) (r : Row a n) : Prop :=
  ∀ v ∈ H, v.2.1 ≠ r ∧ forward a v.2.1 v.2.2 ≠ r

private theorem held_frame_fixed_by_row_sign
    (H : Finset (PinnedLink N a n)) (r : Row a n) (off : rowUnseenByHeldFrame H r)
    (z : PairedHistory N a n) :
    ((joinStationaryShell H).symm (repaintPairedHistory (rowCentreSign r) z)).1 =
      ((joinStationaryShell H).symm z).1 := by
  funext v
  rw [shell_coordinate_read,shell_coordinate_read,repaint_native_pair_link]
  obtain ⟨hs,ht⟩ := off (v.1.1.succ,v.1.2) v.2
  simp only [rowCentreSign,if_neg hs,if_neg ht,one_mul,inv_one,mul_one]

private def temporalMixedPrice (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (j : Fin N) (e : Tile a n) : ℝ :=
  let x := pinnedHistoryLink p q (j.castSucc,e)
  let y := pinnedHistoryLink p q (j.succ,e)
  SUtwo.price (x.1*y.2⁻¹)+SUtwo.price (x.2*y.1⁻¹)

private theorem temporal_mixed_price_continuous (j : Fin N) (e : Tile a n) :
    Continuous (fun z : PairedHistory N a n => temporalMixedPrice z.1 z.2 j e) := by
  have node (i : Fin (N+1)) : Continuous (fun z : PairedHistory N a n =>
      pinnedHistoryLink z.1 z.2 (i,e)) := by
    induction i using Fin.cases with
    | zero =>
      exact ((continuous_apply e).comp continuous_fst.fst).prodMk
        ((continuous_apply e).comp continuous_fst.snd)
    | succ i =>
      have c := (continuous_apply i).comp (continuous_snd :
        Continuous (Prod.snd : PairedHistory N a n → Fin N → WilsonSlicePair a n))
      exact ((continuous_apply e).comp c.fst).prodMk ((continuous_apply e).comp c.snd)
  unfold temporalMixedPrice
  exact (SUtwo.continuous_price.comp ((node j.castSucc).fst.mul (node j.succ).snd.inv)).add
    (SUtwo.continuous_price.comp ((node j.castSucc).snd.mul (node j.succ).fst.inv))

private theorem framed_temporal_mixed_price_row_sign
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (e : Tile a n) (off : rowUnseenByHeldFrame H e.1)
    (nonloop : forward a e.1 e.2 ≠ e.1) (j : Fin N) (z : PairedHistory N a n) :
    let frame (w : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell H).symm w).1)⁻¹ w
    let p (w : PairedHistory N a n) := temporalMixedPrice (frame w).1 (frame w).2 j e
    p (repaintPairedHistory (rowCentreSign e.1) z) = 4-p z := by
  intro frame p
  let z' := repaintPairedHistory (rowCentreSign e.1) z
  let u := U ((joinStationaryShell H).symm z).1
  have held : U ((joinStationaryShell H).symm z').1 = u :=
    congrArg U (held_frame_fixed_by_row_sign H e.1 off z)
  have flip (s : Fin (N+1)) :
      pinnedHistoryLink (frame z').1 (frame z').2 (s,e) =
      ((pinnedHistoryLink (frame z).1 (frame z).2 (s,e)).1,
        centralNegative*(pinnedHistoryLink (frame z).1 (frame z).2 (s,e)).2) := by
    have reflected : pinnedHistoryLink z'.1 z'.2 (s,e) =
        ((pinnedHistoryLink z.1 z.2 (s,e)).1,centralNegative*(pinnedHistoryLink z.1 z.2 (s,e)).2) := by
      unfold z'
      rw [repaint_native_pair_link]
      simp only [rowCentreSign,if_neg nonloop,inv_one,mul_one,if_true]
    unfold frame
    rw [held,repaint_native_pair_link u⁻¹ z',repaint_native_pair_link u⁻¹ z,reflected]
    refine Prod.ext (by rfl) ?_
    simp only [Pi.inv_apply,inv_inv]
    rw [← mul_assoc,← centralNegative_comm (u e.1)⁻¹]
    group
  change p z' = 4-p z
  unfold p temporalMixedPrice
  rw [flip,flip]
  let x := pinnedHistoryLink (frame z).1 (frame z).2 (j.castSucc,e)
  let y := pinnedHistoryLink (frame z).1 (frame z).2 (j.succ,e)
  change SUtwo.price (x.1*(centralNegative*y.2)⁻¹) +
      SUtwo.price (centralNegative*x.2*y.1⁻¹) =
    4-(SUtwo.price (x.1*y.2⁻¹)+SUtwo.price (x.2*y.1⁻¹))
  rw [mul_inv_rev,centralNegative_inv,← mul_assoc,mul_assoc centralNegative x.2,
    ← centralNegative_comm (x.1*y.2⁻¹),price_centralNegative_mul,price_centralNegative_mul]
  ring

/-- An exposed temporal crossing has mean mixed plaquette price
exactly two, by a symmetry of the original stationary history. -/
theorem native_exposed_mixed_price_mean {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (e : Tile a n) (off : rowUnseenByHeldFrame H e.1)
    (nonloop : forward a e.1 e.2 ≠ e.1) (j : Fin N) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
    (∫ z,temporalMixedPrice (q z).1 (q z).2 j e ∂μ) = 2 := by
  intro μ q
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let p (z : PairedHistory N a n) := temporalMixedPrice (q z).1 (q z).2 j e
  have pb : BM p := bm_of_selected_shell_frame H U Um _ (temporal_mixed_price_continuous j e)
  have mp := repaint_stationary_pair_path_preserving (N := N) hβ (rowCentreSign e.1)
  have inv : (∫ z,p (repaintPairedHistory (rowCentreSign e.1) z) ∂μ) = ∫ z,p z ∂μ := by
    rw [← integral_map mp.measurable.aemeasurable pb.1.aestronglyMeasurable,mp.map_eq]
  simp_rw [show ∀ z, p (repaintPairedHistory (rowCentreSign e.1) z) = 4-p z from
    framed_temporal_mixed_price_row_sign H U e off nonloop j] at inv
  rw [integral_sub (integrable_const _) pb.int] at inv
  simp only [integral_const,probReal_univ,one_smul] at inv
  change (∫ z,p z ∂μ) = 2
  linarith only [inv]

private theorem framed_temporal_charge_mean_of_exposed {β : ℝ} (hβ : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (e : Tile a n) (off : rowUnseenByHeldFrame H e.1)
    (nonloop : forward a e.1 e.2 ≠ e.1) (j : Fin N)
    (cut : ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
    let i : PinnedInteraction N a n := .inr (j,.inl e)
    (∫ z,pinnedInteractionLogCharge β (q z).1 (q z).2 R i ∂μ) =
      β*(2-∫ z,pinnedPairPlaquettePrice z.1 z.2 i ∂μ) := by
  intro μ q i
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let mixed (z : PairedHistory N a n) := temporalMixedPrice (q z).1 (q z).2 j e
  let orig (z : PairedHistory N a n) := pinnedPairPlaquettePrice z.1 z.2 i
  have point (z : PairedHistory N a n) :
      pinnedInteractionLogCharge β (q z).1 (q z).2 R i = β*(mixed z-orig z) := by
    have frame := pinned_pair_plaquette_price_repaint (U ((joinStationaryShell H).symm z).1)⁻¹ z i
    change pinnedPairPlaquettePrice (q z).1 (q z).2 i = orig z at frame
    rw [pinned_temporal_log_charge_of_crossing β (q z).1 (q z).2 R j e cut,← frame]
    rfl
  have mb : BM mixed := bm_of_selected_shell_frame H U Um _ (temporal_mixed_price_continuous j e)
  have ob : BM orig := pinned_pair_plaquette_price_bm i
  simp_rw [point]
  rw [integral_const_mul,integral_sub mb.int ob.int,show (∫ z,mixed z ∂μ) = 2 from
    native_exposed_mixed_price_mean hβ H U Um e off nonloop j]

private theorem temporal_crossing_interaction_mem (R : Finset (PinnedLink N a n))
    (j : Fin N) (e : Tile a n)
    (cut : ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R)) :
    (.inr (j,.inl e) : PinnedInteraction N a n) ∈ pinnedCutInteractions R := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simp only [pinnedInteractionSupport]
  by_cases h : (j.castSucc,e) ∈ R
  · exact ⟨⟨_,Finset.mem_insert_self _ _,h⟩,
      ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),cut.mp h⟩⟩
  · have yes : (j.succ,e) ∈ R := by
      by_contra no
      exact h (cut.mpr no)
    exact ⟨⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),yes⟩,
      ⟨_,Finset.mem_insert_self _ _,h⟩⟩

set_option maxHeartbeats 1700000 in
/-- An unseen temporal crossing forces a linear-in-coupling term
in the signed reference-cut mean. Other interactions can reduce
the mean only by their original thermal prices. -/
theorem held_framed_reference_mean_ge_of_exposed_crossing
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (buffer : ∀ f : Tile a n, (Fin.last N,f) ∉ R)
    (j : Fin N) (e : Tile a n) (off : rowUnseenByHeldFrame H e.1)
    (nonloop : forward a e.1 e.2 ≠ e.1)
    (cross : ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    2*β - (pinnedCutInteractions R).card*(8*wilsonVacuumLocalThermalConstant a) ≤
      ∫ z,|heldFramedMaskAction β H U R z| ∂μ := by
  classical
  intro μ
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
  let qAction (i : PinnedInteraction N a n) (z : PairedHistory N a n) :=
    pinnedInteractionLogCharge β (q z).1 (q z).2 R i
  let J := pinnedCutInteractions R
  let i : PinnedInteraction N a n := .inr (j,.inl e)
  have on : i ∈ J := temporal_crossing_interaction_mem R j e cross
  let c := 8*wilsonVacuumLocalThermalConstant a
  have qB (k : PinnedInteraction N a n) : BM (qAction k) :=
    bm_of_selected_shell_frame H U Um _ (pinned_interaction_joint_log_charge_continuous β0 R k)
  have cut (k) (hk : k ∈ J) : -c ≤ ∫ z,qAction k z ∂μ := by
    have live : k ≠ .inl () := fun eq => pinned_vacuum_off_contour R (.inr buffer) (eq ▸ hk)
    let d (z : PairedHistory N a n) := pinnedPairPlaquettePrice z.1 z.2 k
    have dB : BM d := pinned_pair_plaquette_price_bm k
    have bound (z : PairedHistory N a n) : -(β*d z) ≤ qAction k z := by
      have gauge := pinned_pair_plaquette_price_repaint (U ((joinStationaryShell H).symm z).1)⁻¹ z k
      have loc := pinned_log_charge_ge_neg_original_price β0 (q z).1 (q z).2 R k live
      exact (congrArg (fun x => -(β*x)) gauge) ▸ loc
    have pay := integral_mono (μ := μ) (dB.int.const_mul β).neg (qB k).int bound
    change (∫ z,-(β*d z) ∂μ) ≤ _ at pay
    rw [integral_neg,integral_const_mul] at pay
    have fast := buffered_cut_fast_thermal hn hβ R buffer k hk
    exact (neg_le_neg fast).trans pay
  have exposed : 2*β-c ≤ ∫ z,qAction i z ∂μ := by
    have raw := framed_temporal_charge_mean_of_exposed β0 H R U Um e off nonloop j cross
    change (∫ z,qAction i z ∂μ) = β*(2-∫ z,pinnedPairPlaquettePrice z.1 z.2 i ∂μ) at raw
    have fast := buffered_cut_fast_thermal hn hβ R buffer i on
    rw [raw]
    unfold c
    linarith only [fast]
  have whole : (∫ z,heldFramedMaskAction β H U R z ∂μ) = ∑ k ∈ J,∫ z,qAction k z ∂μ :=
    integral_finsetSum J (fun k _ => (qB k).int)
  have erase : ((J.erase i).card:ℝ)+1 = (J.card:ℝ) := by
    exact_mod_cast Finset.card_erase_add_one on
  have others : -((J.erase i).card:ℝ)*c ≤ ∑ k ∈ J.erase i,∫ z,qAction k z ∂μ := by
    have h := Finset.sum_le_sum (s := J.erase i) (f := fun _ => -c)
      (fun k hk => cut k (Finset.mem_of_mem_erase hk))
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_neg,neg_mul] using h
  rw [← Finset.sum_erase_add _ _ on] at whole
  have defn := integral_mono (μ := μ) (held_framed_mask_action_bm β0 H U Um R).int
    (held_framed_mask_action_bm β0 H U Um R).int.abs (fun _ => le_abs_self _)
  nlinarith only [whole,others,exposed,congrArg (·*c) erase,defn]

/-- An ordinary moving cut that touches an unseen spatial column
has an exposed temporal interaction if its source and vacuum
slices are outside the cut. -/
theorem held_framed_reference_mean_ge_of_unseen_column
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (past : ∀ f : Tile a n, (0,f) ∉ R)
    (future : ∀ f : Tile a n, (Fin.last N,f) ∉ R)
    (e : Tile a n) (off : rowUnseenByHeldFrame H e.1)
    (hit : ∃ t : Fin (N+1), (t,e) ∈ R) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    2*β - (pinnedCutInteractions R).card*(8*wilsonVacuumLocalThermalConstant a) ≤
      ∫ z,|heldFramedMaskAction β H U R z| ∂μ := by
  classical
  intro μ
  have nonloop : forward a e.1 e.2 ≠ e.1 := by
    intro eq
    let _ : Fact (1 < n.val) := ⟨by omega⟩
    have v := congrFun eq e.2
    let d : Row a n := Pi.single e.2 1
    have one : d e.2 = 1 := by simp [d]
    change e.1 e.2+d e.2 = e.1 e.2 at v
    rw [one] at v
    exact one_ne_zero (add_left_cancel (v.trans (add_zero _).symm))
  have step : ∃ j : Fin N, ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R) := by
    by_contra not_exists
    have never (j : Fin (N+1)) : (j,e) ∉ R := by
      apply Fin.induction (motive := fun j => (j,e) ∉ R) (past e)
      intro i ih hs
      have cross : ((i.castSucc,e) ∈ R ↔ (i.succ,e) ∉ R) :=
        ⟨fun p => (ih p).elim,fun p => (p hs).elim⟩
      exact not_exists ⟨i,cross⟩
    obtain ⟨j,hj⟩ := hit
    exact never j hj
  obtain ⟨j,cross⟩ := step
  exact held_framed_reference_mean_ge_of_exposed_crossing hn hβ H R U Um future j e off nonloop cross

/-- A reference family whose full action mean is bounded for all
couplings must cover the source row of each column touched by the
cut. This applies to the same cut and the same frame across the
couplings. -/
theorem uniform_reference_mean_forces_row_cover
    (hn : 2 ≤ n.val) (H R : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (past : ∀ f : Tile a n, (0,f) ∉ R)
    (future : ∀ f : Tile a n, (Fin.last N,f) ∉ R)
    (e : Tile a n) (hit : ∃ t : Fin (N+1), (t,e) ∈ R)
    (K : ℝ) (bound : ∀ β : ℝ, 1 ≤ β →
      (∫ z,|heldFramedMaskAction β H U R z| ∂wilsonStationaryPairPathLaw β N) ≤ K) :
    ¬ rowUnseenByHeldFrame H e.1 := by
  intro unseen
  let C := (pinnedCutInteractions R).card*(8*wilsonVacuumLocalThermalConstant a)
  let β := |K|+|C|+1
  have β1 : 1 ≤ β := by dsimp [β]; linarith only [abs_nonneg K,abs_nonneg C]
  have lo := held_framed_reference_mean_ge_of_unseen_column hn β1 H R U Um past future e unseen hit
  change 2*β-C ≤ _ at lo
  have impossible := lo.trans (bound β β1)
  dsimp only [β] at impossible
  linarith only [impossible,le_abs_self K,le_abs_self C,abs_nonneg K,abs_nonneg C]

set_option maxHeartbeats 1300000 in
/-- The actual forest transport carries a static gauge to its
root. It reads the same dated parent occurrences before and
after repainting. -/
theorem HeldShellForest.transport_static_repaint
    {H : Finset (PinnedLink N a n)} (F : HeldShellForest H)
    (u : Thread SUtwo a n) (z : PairedHistory N a n) (r : Row a n) :
    let x := ((joinStationaryShell H).symm z).1
    let x' := ((joinStationaryShell H).symm (repaintPairedHistory u z)).1
    F.transport x' r = ((F.transport x r).1,u (F.rootVertex r)*(F.transport x r).2*(u r)⁻¹) := by
  intro x x'
  have read (v : {l // wilsonShellInterior H l}) :
      x' v = ((x v).1,u v.1.2.1*(x v).2*(u (forward a v.1.2.1 v.1.2.2))⁻¹) := by
    unfold x x'
    rw [shell_coordinate_read,repaint_native_pair_link,shell_coordinate_read]
  induction k : F.depth r using Nat.strong_induction_on generalizing r with
  | h m ih =>
    by_cases zero : F.depth r = 0
    · rw [HeldShellForest.transport.eq_1 F x r,HeldShellForest.transport.eq_1 F x' r,
        HeldShellForest.rootVertex.eq_1 F r,dif_pos zero,dif_pos zero,dif_pos zero]
      apply Prod.ext <;> simp
    · have ep := F.endpoints r zero
      have rt : F.rootVertex r = F.rootVertex (F.parent r) := by
        rw [HeldShellForest.rootVertex.eq_1 F r,dif_neg zero]
      have h := ih _ (k ▸ F.parent_lt r zero) (F.parent r) rfl
      rw [F.transport_parent x' r zero,F.transport_parent x r zero,h,read,rt]
      cases dir : F.forwardRead r
      · simp only [dir,Bool.false_eq_true,if_false] at ep ⊢
        rcases ep with ⟨left,right⟩
        refine Prod.ext (by rfl) ?_
        change _ * (_ * _ * _⁻¹)⁻¹ = _
        rw [← left,← right]
        simp only [Prod.snd_mul,Prod.snd_inv]
        group
      · simp only [dir,if_true] at ep ⊢
        rcases ep with ⟨left,right⟩
        refine Prod.ext (by rfl) ?_
        change _ * (_ * _ * _⁻¹) = _
        rw [← right,← left]
        simp only [Prod.snd_mul]
        group

set_option maxHeartbeats 1100000 in
/-- When the two endpoint rows share a root, the forest-relative
reads absorb every central gauge at once. In this frame a cut
link does not expose the remote row signs. -/
theorem HeldShellForest.connected_framed_link_root_gauge_invariant
    {H : Finset (PinnedLink N a n)} (F : HeldShellForest H)
    (u : Thread SUtwo a n) (central : ∀ r (g : SUtwo.El), Commute (u (F.rootVertex r)) g)
    (z : PairedHistory N a n) (e : PinnedLink N a n)
    (roots : F.rootVertex e.2.1 = F.rootVertex (forward a e.2.1 e.2.2)) :
    let w' := repaintPairedHistory u z
    let q (w : PairedHistory N a n) :=
      repaintPairedHistory (F.frame ((joinStationaryShell H).symm w).1)⁻¹ w
    pinnedHistoryLink (q w').1 (q w').2 e = pinnedHistoryLink (q z).1 (q z).2 e := by
  intro w' q
  let x := ((joinStationaryShell H).symm z).1
  let x' := ((joinStationaryShell H).symm w').1
  let v := pinnedHistoryLink z.1 z.2 e
  have gauge (r : Row a n) : F.frame x' r =
      u r * (u (F.rootVertex r))⁻¹ * F.frame x r := by
    unfold HeldShellForest.frame
    rw [F.transport_static_repaint u z r]
    change (u (F.rootVertex r)*(F.transport x r).2*(u r)⁻¹)⁻¹ * (F.transport x r).1 =
      u r * (u (F.rootVertex r))⁻¹ * ((F.transport x r).2⁻¹*(F.transport x r).1)
    calc
      _ = u r * ((F.transport x r).2)⁻¹ * (u (F.rootVertex r))⁻¹ *
          (F.transport x r).1 := by group
      _ = _ := by
        have commute := (central r ((F.transport x r).2)).inv_inv
        rw [mul_assoc (u r),← commute.eq]
        group
  unfold q
  rw [repaint_native_pair_link (F.frame x')⁻¹ w',repaint_native_pair_link (F.frame x)⁻¹ z]
  have raw := repaint_native_pair_link u z e
  change pinnedHistoryLink w'.1 w'.2 e = _ at raw
  rw [raw]
  refine Prod.ext (by rfl) ?_
  simp only [Pi.inv_apply,inv_inv]
  change (F.frame x' e.2.1)⁻¹ *
      (u e.2.1*v.2*(u (forward a e.2.1 e.2.2))⁻¹) * F.frame x' (forward a e.2.1 e.2.2) =
    (F.frame x e.2.1)⁻¹*v.2*F.frame x (forward a e.2.1 e.2.2)
  rw [gauge,gauge,← roots]
  have cancel : u (F.rootVertex e.2.1)*v.2*(u (F.rootVertex e.2.1))⁻¹ = v.2 := by
    rw [(central e.2.1 v.2).eq]
    group
  calc
    _ = (F.frame x e.2.1)⁻¹*
        (u (F.rootVertex e.2.1)*v.2*(u (F.rootVertex e.2.1))⁻¹) *
        F.frame x (forward a e.2.1 e.2.2) := by group
    _ = _ := by rw [cancel]

private theorem spatial_forward_ne_self (hn : 2 ≤ n.val) (x : Row a n) (d : Flat a) :
    forward a x d ≠ x := by
  intro eq
  let _ : Fact (1 < n.val) := ⟨by omega⟩
  have h := congrFun eq d
  let q : Row a n := Pi.single d 1
  have one : q d = 1 := by simp [q]
  change x d+q d = x d at h
  rw [one] at h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

/-- The genuine records of a single spatial slice connect all
rows. Every step retains its actual temporal occurrence. -/
theorem held_full_slice_rows_reachable (hn : 2 ≤ n.val)
    (j : Fin N) (x y : Row a n) :
    (heldShellAddressGraph (pinnedSliceContour j.succ Finset.univ)).Reachable x y := by
  classical
  let S := pinnedSliceContour j.succ (Finset.univ : Finset (Tile a n))
  let G := heldShellAddressGraph S
  have one (v : Row a n) (d : Flat a) : G.Adj v (forward a v d) :=
    ⟨(spatial_forward_ne_self hn v d).symm,(j,(v,d)),
      (mem_pinned_slice_contour _ _ _ _).mpr ⟨rfl,Finset.mem_univ _⟩,Or.inl ⟨rfl,rfl⟩⟩
  let unit (d : Flat a) : Row a n := Pi.single d 1
  have steps (v : Row a n) (d : Flat a) (k : ℕ) : G.Reachable v (v+k • unit d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc]
      exact ih.trans (one _ d).reachable
  let count (d : Flat a) : ℕ := (y d-x d).val
  have all (D : Finset (Flat a)) : G.Reachable x (x+∑ d ∈ D,count d • unit d) := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert d D hd ih =>
      rw [Finset.sum_insert hd,add_comm (count d • unit d),← add_assoc]
      exact ih.trans (steps _ d (count d))
  have finish : x+(∑ d : Flat a,count d • unit d) = y := by
    funext d
    have eq (i : Flat a) : ((count i) • unit i) d = if d = i then y d-x d else 0 := by
      by_cases hi : d = i
      · subst i
        simp [unit,count,Pi.smul_apply,nsmul_eq_mul]
      · simp [unit,Pi.smul_apply,hi]
    simp only [Pi.add_apply,Finset.sum_apply,eq]
    simp
  have complete := all Finset.univ
  rwa [finish] at complete

set_option maxHeartbeats 1300000 in
/-- Complete a rail frame with actual records from a single
earlier spatial slice. The old rooted paths are kept exactly
where they already carried a read. The new frame has one root
on the whole finite spatial slice. -/
theorem HeldShellForest.extend_with_recorded_slice
    (hn : 2 ≤ n.val) {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (root : Row a n) (roots : ∀ e ∈ R, F.rootVertex e.2.1 = root ∧
      F.rootVertex (forward a e.2.1 e.2.2) = root)
    (base : F.rootVertex root = root) (j : Fin N) :
    let S := pinnedSliceContour j.succ (Finset.univ : Finset (Tile a n))
    ∃ F' : HeldShellForest (R∪S),
      F.frameSupport ⊆ F'.frameSupport ∧
      F'.frameSupport ⊆ F.frameSupport ∪ S ∧
      (∀ r, F'.rootVertex r = root) ∧
      ∀ e ∈ R, ∀ x ∈ ({e.2.1,forward a e.2.1 e.2.2} : Finset (Row a n)),
        F'.datedSpatialPath x = F.datedSpatialPath x := by
  classical
  intro S
  let seed : HeldShellForest (R∪S) :=
    { depth := F.depth
      parent := F.parent
      link := F.link
      forwardRead := F.forwardRead
      held := fun x hx => Finset.mem_union_left _ (F.held x hx)
      parent_lt := F.parent_lt
      endpoints := F.endpoints }
  have root_eq (x : Row a n) : seed.rootVertex x = F.rootVertex x := by
    induction m : F.depth x using Nat.strong_induction_on generalizing x with
    | h k ih =>
      rw [HeldShellForest.rootVertex.eq_1 seed x,HeldShellForest.rootVertex.eq_1 F x]
      by_cases hx : F.depth x = 0
      · rw [dif_pos (show seed.depth x = 0 from hx),dif_pos hx]
      · rw [dif_neg (show seed.depth x ≠ 0 from hx),dif_neg hx]
        exact ih _ (m ▸ F.parent_lt x hx) (F.parent x) rfl
  have path_eq (x : Row a n) : seed.datedSpatialPath x = F.datedSpatialPath x := by
    induction m : F.depth x using Nat.strong_induction_on generalizing x with
    | h k ih =>
      rw [HeldShellForest.datedSpatialPath.eq_1 seed x,HeldShellForest.datedSpatialPath.eq_1 F x]
      by_cases hx : F.depth x = 0
      · rw [dif_pos (show seed.depth x = 0 from hx),dif_pos hx]
      · rw [dif_neg (show seed.depth x ≠ 0 from hx),dif_neg hx]
        rw [show seed.parent x = F.parent x from rfl,
          ih _ (m ▸ F.parent_lt x hx) (F.parent x) rfl]
  let P := insert root (R.image (fun e => e.2.1) ∪ R.image (fun e => forward a e.2.1 e.2.2))
  have first (e : PinnedLink N a n) (he : e ∈ R) : e.2.1 ∈ P :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  have second (e : PinnedLink N a n) (he : e ∈ R) : forward a e.2.1 e.2.2 ∈ P :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  have old (r : Row a n) (hr : r ∈ P) : seed.rootVertex r = root := by
    rw [root_eq]
    rcases Finset.mem_insert.mp hr with same|other
    · exact same ▸ base
    · rcases Finset.mem_union.mp other with l|p
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp l
        exact (roots e he).1
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp p
        exact (roots e he).2
  have parents (x : Row a n) (h : seed.depth x ≠ 0) : x ∈ P ∧ seed.parent x ∈ P := by
    have hd : F.depth x ≠ 0 := h
    have e := F.held x hd
    have endpoints := F.endpoints x hd
    dsimp only at endpoints
    have hs := first ((F.link x).1.succ,(F.link x).2) e
    have ht := second ((F.link x).1.succ,(F.link x).2) e
    cases flag : F.forwardRead x
    · simp only [flag,Bool.false_eq_true,if_false] at endpoints
      exact ⟨endpoints.2.symm ▸ hs,endpoints.1.symm ▸ ht⟩
    · simp only [flag,if_true] at endpoints
      exact ⟨endpoints.2.symm ▸ ht,endpoints.1.symm ▸ hs⟩
  obtain ⟨F',kept,retained,path,all⟩ := seed.extend_along_rail P S Finset.subset_union_right parents
  refine ⟨F',kept,retained,?_,?_⟩
  · intro v
    obtain ⟨p⟩ := held_full_slice_rows_reachable hn j v root
    obtain ⟨u,hu,_,_,_,_,_,same,_,_⟩ := all v p.length
      ⟨root,Finset.mem_insert_self _ _,p,le_rfl⟩
    exact same.trans (old u hu)
  · intro e he x hx
    have on : x ∈ P := by
      rcases Finset.mem_insert.mp hx with h|h
      · exact h.symm ▸ first e he
      · have h' := Finset.mem_singleton.mp h
        exact h'.symm ▸ second e he
    exact (path x on).2.1.trans (path_eq x)

/-- The readout of a rooted frame is a function of its dated
path in the original history. Two realizations of that path
choose the very same link frame at its endpoint. -/
theorem held_forest_frame_eq_of_dated_path {R S : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) (G : HeldShellForest S) (inside : N < n.val)
    (z : PairedHistory N a n) (r : Row a n)
    (root : F.rootVertex r = G.rootVertex r)
    (dates : F.datedSpatialPath r = G.datedSpatialPath r) :
    F.frame ((joinStationaryShell R).symm z).1 r =
      G.frame ((joinStationaryShell S).symm z).1 r := by
  have first := F.dated_path_evaluated inside z r
  have next := G.dated_path_evaluated inside z r
  rw [root,dates,next] at first
  have trans := congrArg Prod.snd first
  change G.transport ((joinStationaryShell S).symm z).1 r =
    F.transport ((joinStationaryShell R).symm z).1 r at trans
  unfold HeldShellForest.frame
  rw [trans]

set_option maxHeartbeats 950000 in
/-- Complete the gauge frame using a recorded slice and preserve
the original mixed-link comparison on every tube edit. The
existing full-coupling thermal charge applies to the enlarged
frame with exactly the same integrand. -/
theorem HeldShellForest.complete_frame_retains_edit_charge
    (hn : 2 ≤ n.val) (inside : N < n.val)
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (root : Row a n) (roots : ∀ e ∈ R, F.rootVertex e.2.1 = root ∧
      F.rootVertex (forward a e.2.1 e.2.2) = root)
    (base : F.rootVertex root = root) (j : Fin N) :
    let S := pinnedSliceContour j.succ (Finset.univ : Finset (Tile a n))
    ∃ F' : HeldShellForest (R∪S),
      F.frameSupport ⊆ F'.frameSupport ∧
      F'.frameSupport ⊆ F.frameSupport ∪ S ∧
      (∀ r, F'.onFrameSupport.rootVertex r = root) ∧
      (∀ D, Disjoint D S → D \ F'.frameSupport = D \ F.frameSupport) ∧
      ∀ (E : Finset (PinnedLink N a n)) (e : PinnedLink N a n), e ∈ R →
        ∀ z : PairedHistory N a n,
          framedMaskChord F'.frameSupport E F'.onFrameSupport.frame e z =
            framedMaskChord F.frameSupport E F.onFrameSupport.frame e z := by
  classical
  intro S
  obtain ⟨F',kept,retained,common,path⟩ := F.extend_with_recorded_slice hn root roots base j
  refine ⟨F',kept,retained,fun r => (F'.on_frame_support_root r).trans (common r),?_,?_⟩
  · intro D dis
    ext e
    simp only [Finset.mem_sdiff]
    constructor
    · exact fun h => ⟨h.1,fun bad => h.2 (kept bad)⟩
    · intro h
      refine ⟨h.1,fun bad => ?_⟩
      exact (Finset.mem_union.mp (retained bad)).elim h.2 (Finset.disjoint_left.mp dis h.1)
  intro E e he z
  let x := (joinStationaryShell F.frameSupport).symm z
  let y := (joinStationaryShell F'.frameSupport).symm z
  let u := F.onFrameSupport.frame x.1
  let v := F'.onFrameSupport.frame y.1
  have frame (r : Row a n) (hr : r ∈ ({e.2.1,forward a e.2.1 e.2.2} : Finset (Row a n))) :
      v r = u r := by
    have rRoot : F.rootVertex r = root := by
      rcases Finset.mem_insert.mp hr with eq|eq
      · exact (congrArg F.rootVertex eq).trans (roots e he).1
      · exact (congrArg F.rootVertex (Finset.mem_singleton.mp eq)).trans (roots e he).2
    exact held_forest_frame_eq_of_dated_path _ _ inside z r
      (by rw [F'.on_frame_support_root,F.on_frame_support_root,common,rRoot])
      (by rw [F'.on_frame_support_dated_path,F.on_frame_support_dated_path,path e he r hr])
  have start := frame e.2.1 (Finset.mem_insert_self _ _)
  have finish := frame (forward a e.2.1 e.2.2)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  by_cases edited : e ∈ E
  · unfold framedMaskChord pinnedExchangeChord
    simp only [if_pos edited,repaint_native_pair_link,Pi.inv_apply,inv_inv]
    change ‖(Orient.lift ((v e.2.1)⁻¹*(pinnedHistoryLink z.1 z.2 e).2*
        v (forward a e.2.1 e.2.2)) : ℍ[ℝ]) - _‖ =
      ‖(Orient.lift ((u e.2.1)⁻¹*(pinnedHistoryLink z.1 z.2 e).2*
        u (forward a e.2.1 e.2.2)) : ℍ[ℝ]) - _‖
    rw [start,finish]
  · simp only [framedMaskChord,if_neg edited]

/-- A frame with one root makes the entire reference action
invariant under independent central repainting of the second
replica. -/
theorem held_framed_action_invariant_under_root_central_repaint
    {H : Finset (PinnedLink N a n)} (F : HeldShellForest H)
    (root : Row a n) (common : ∀ x, F.rootVertex x = root)
    (u : Thread SUtwo a n) (central : ∀ g : SUtwo.El, Commute (u root) g)
    (z : PairedHistory N a n) (R : Finset (PinnedLink N a n)) (β : ℝ) :
    heldFramedMaskAction β H F.frame R (repaintPairedHistory u z) =
      heldFramedMaskAction β H F.frame R z := by
  let q (w : PairedHistory N a n) := repaintPairedHistory (F.frame ((joinStationaryShell H).symm w).1)⁻¹ w
  let x := q (repaintPairedHistory u z)
  let y := q z
  have reads (e : PinnedLink N a n) : pinnedHistoryLink x.1 x.2 e = pinnedHistoryLink y.1 y.2 e :=
    F.connected_framed_link_root_gauge_invariant u
      (fun r g => by rw [common r]; exact central g) z e (by rw [common,common])
  have eq : x = y := by
    refine Prod.ext ?_ ?_
    · refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
      · exact congrArg Prod.fst (reads (0,e))
      · exact congrArg Prod.snd (reads (0,e))
    · funext j
      refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
      · exact congrArg Prod.fst (reads (j.succ,e))
      · exact congrArg Prod.snd (reads (j.succ,e))
  exact congrArg (fun w : PairedHistory N a n => pinnedContourLogAction β w.1 w.2 R) eq

private theorem held_framed_action_normalizing_integral {β : ℝ} (hβ : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (dis : Disjoint R H) (free : ∀ e : Tile a n, (0,e) ∉ R) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,Real.exp (-heldFramedMaskAction β H U R z) ∂μ) = 1 := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let T := exchangeHeldFramedLinks H U R
  let A := heldFramedMaskAction β H U R
  let p (z : PairedHistory N a n) := ENNReal.ofReal (Real.exp (-A z))
  have mp := exchange_held_framed_links_preserving hβ H U Um R
  have tilt : μ.map T = μ.withDensity p :=
    stationary_involution_exchange_map hβ T A mp
      (exchange_held_framed_links_involutive H U R dis)
      (fun z => held_framed_mask_density hβ H U R dis free z)
  have pm : Measurable p := (held_framed_mask_action_bm hβ H U Um R).1.neg.exp.ennreal_ofReal
  have mass : (μ.withDensity p) Set.univ = 1 := by
    rw [← tilt,Measure.map_apply mp.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at mass
  have real := integral_toReal (μ := μ) pm.aemeasurable (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
  simp_rw [show ∀ z, (p z).toReal = Real.exp (-A z) from fun _ =>
    ENNReal.toReal_ofReal (Real.exp_nonneg _),mass,ENNReal.toReal_one] at real
  exact real

/-- The signed reference mean is sufficient for the ordinary
absolute-mean estimate. The correction is a universal constant,
from normalization of the exact Wilson likelihood. -/
theorem held_framed_action_abs_mean_le_signed {β : ℝ} (hβ : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (dis : Disjoint R H) (free : ∀ e : Tile a n, (0,e) ∉ R) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,|heldFramedMaskAction β H U R z| ∂μ) ≤
      (∫ z,heldFramedMaskAction β H U R z ∂μ)+2*Real.exp (-1) := by
  intro μ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let A := heldFramedMaskAction β H U R
  let W (z : PairedHistory N a n) := Real.exp (-A z)
  have aB := held_framed_mask_action_bm hβ H U Um R
  have wb : BM W := by
    obtain ⟨K,cap⟩ := aB.2
    refine ⟨aB.1.neg.exp,Real.exp K,fun z => ?_⟩
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (cap z))
  have point (z : PairedHistory N a n) :
      |A z| ≤ A z+(2*Real.exp (-1))*W z := by
    by_cases h : 0 ≤ A z
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (by dsimp [W]; positivity)
    · have q := Real.add_one_le_exp (-A z-1)
      rw [Real.exp_sub,div_eq_mul_inv,← Real.exp_neg] at q
      rw [abs_of_neg (lt_of_not_ge h)]
      unfold W
      linarith only [q]
  have cmp := integral_mono (μ := μ) aB.int.abs
    (aB.int.add (wb.int.const_mul (2*Real.exp (-1)))) point
  change (∫ z,|A z| ∂μ) ≤ ∫ z,A z+(2*Real.exp (-1))*W z ∂μ at cmp
  rw [integral_add aB.int (wb.int.const_mul _),integral_const_mul,
    show (∫ z,W z ∂μ) = 1 from held_framed_action_normalizing_integral hβ H R U Um dis free,mul_one] at cmp
  exact cmp

/-- The actual addresses exchanged an odd number of times. Two
uses of the same matched occurrence cancel before the action is paid. -/
def heldCutParity (R : ℕ → Finset (PinnedLink N a n)) : ℕ → Finset (PinnedLink N a n)
  | 0 => ∅
  | k+1 => heldCutParity R k ∆ R k

private theorem held_cut_parity_guards
    (H : Finset (PinnedLink N a n)) (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (dis : ∀ k < M, Disjoint (R k) H)
    (free : ∀ k < M, ∀ e : Tile a n, (0,e) ∉ R k) :
    ∀ k ≤ M, Disjoint (heldCutParity R k) H ∧ ∀ e : Tile a n, (0,e) ∉ heldCutParity R k := by
  intro k
  induction k with
  | zero => simp [heldCutParity]
  | succ k ih =>
    intro bound
    have lt := Nat.lt_of_succ_le bound
    obtain ⟨fh,fr⟩ := ih lt.le
    refine ⟨?_,fun e h => ?_⟩
    · exact (Finset.disjoint_union_left.mpr ⟨fh,dis k lt⟩).mono_left Finset.symmDiff_subset_union
    · exact (Finset.mem_symmDiff.mp h).elim (fun h => fr e h.1) (fun h => free k lt e h.1)

/-- The likelihood chain rule on the original Wilson history.
The second exchange may change the first action, so that action
is read on the actual updated history. -/
theorem held_framed_mask_action_symmDiff {β : ℝ} (hβ : 0 ≤ β)
    (H E F : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (z : PairedHistory N a n) :
    let A := heldFramedMaskAction β H U
    A (E ∆ F) z = A E (exchangeHeldFramedLinks H U F z)+A F z := by
  intro A
  let T := exchangeHeldFramedLinks H U
  let d (v : PairedHistory N a n) := wilsonHistoryDensity (wilsonDirectPairRow β) v.1 v.2
  have dis : Disjoint (E ∆ F) H :=
    (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have free (e : Tile a n) : (0,e) ∉ E ∆ F := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => ef e h.1) (fun h => ff e h.1)
  have pair : d (T (E ∆ F) z) = Real.exp (-A (E ∆ F) z)*d z :=
    held_framed_mask_density hβ H U (E ∆ F) dis free z
  have left : d (T E (T F z)) = Real.exp (-A E (T F z))*d (T F z) :=
    held_framed_mask_density hβ H U E eH ef (T F z)
  have right : d (T F z) = Real.exp (-A F z)*d z :=
    held_framed_mask_density hβ H U F fH ff z
  have join : T E (T F z) = T (E ∆ F) z := exchange_held_framed_links_symmDiff H U E F eH fH z
  rw [join,pair,right,← mul_assoc,← Real.exp_add] at left
  have eq := Real.exp_injective (mul_right_cancel₀
    (pinned_direct_history_density_pos hβ z.1 z.2).ne' left)
  linarith only [eq]

/-- A larger absolute action can reduce a centered payment by at
most this fraction of the payment already made. -/
def centeredPivotPaymentDebit (full centered : ℝ) : ℝ :=
  (1-|contourOdds centered|)*(1-Real.exp (-(max 0 (|full|-|centered|))))

private theorem contour_payment_eq_exp_abs (x : ℝ) :
    1-|contourOdds x| = 2/(1+Real.exp |x|) := by
  let r := Real.exp (-x)
  have r0 : 0 < r := Real.exp_pos _
  have denom : 0 < 1+r := by positivity
  by_cases h : 0 ≤ x
  · have hr : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
    rw [abs_of_nonneg h,contourOdds,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr) denom.le)]
    have inv : Real.exp x = r⁻¹ := by dsimp [r]; rw [← Real.exp_neg,neg_neg]
    rw [inv]
    change 1-(1-r)/(1+r) = 2/(1+r⁻¹)
    field_simp [r0.ne',denom.ne',ne_of_gt (by positivity : 0 < 1+r⁻¹)] <;> ring
  · have h' := lt_of_not_ge h
    have hr : 1 ≤ r := Real.one_le_exp (neg_nonneg.mpr h'.le)
    rw [abs_of_neg h',contourOdds,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) denom.le)]
    change 1- -((1-r)/(1+r)) = 2/(1+r)
    field_simp [denom.ne'] <;> ring

private theorem contour_odds_le_centered_add_debit (x y : ℝ) :
    |contourOdds x| ≤ |contourOdds y|+centeredPivotPaymentDebit x y := by
  let d := max 0 (|x|-|y|)
  have d0 : 0 ≤ d := le_max_left _ _
  have order : |x| ≤ |y|+d := by
    have h : |x|-|y| ≤ d := le_max_right _ _
    linarith only [h]
  have step : Real.exp |x| ≤ Real.exp d*Real.exp |y| := by
    rw [← Real.exp_add,add_comm d]
    exact Real.exp_le_exp.mpr order
  have top : 1+Real.exp |x| ≤ Real.exp d*(1+Real.exp |y|) := by
    rw [mul_add,mul_one]
    exact add_le_add (Real.one_le_exp d0) step
  have h : (1-|contourOdds y|)*Real.exp (-d) ≤ 1-|contourOdds x| := by
    rw [contour_payment_eq_exp_abs,contour_payment_eq_exp_abs,Real.exp_neg]
    have hy : 0 < 1+Real.exp |y| := by positivity
    have hd := Real.exp_pos d
    calc
      _ = 2/(Real.exp d*(1+Real.exp |y|)) := by field_simp [hy.ne',hd.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) top
  change |contourOdds x| ≤ |contourOdds y|+(1-|contourOdds y|)*(1-Real.exp (-d))
  nlinarith only [h]

private theorem continuous_centeredPivotPaymentDebit :
    Continuous (fun p : ℝ × ℝ => centeredPivotPaymentDebit p.1 p.2) := by
  unfold centeredPivotPaymentDebit
  exact (continuous_const.sub (continuous_contourOdds.comp continuous_snd).abs).mul
    (continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.max (continuous_fst.abs.sub continuous_snd.abs)).neg))

private theorem centered_pivot_payment_debit_range (x y : ℝ) :
    0 ≤ centeredPivotPaymentDebit x y ∧ centeredPivotPaymentDebit x y ≤ 1 := by
  have y1 := (abs_contourOdds_le y).trans (sub_le_self _ (Real.exp_nonneg _))
  have d0 : 0 ≤ max 0 (|x|-|y|) := le_max_left _ _
  have d1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr d0)
  exact ⟨mul_nonneg (sub_nonneg.mpr y1) (sub_nonneg.mpr d1),
    (mul_le_mul (sub_le_self _ (abs_nonneg _)) (sub_le_self _ (Real.exp_nonneg _))
      (sub_nonneg.mpr d1) zero_le_one).trans_eq (one_mul _)⟩

/-- The difference between the completed and centered actions is
the signed frame correction plus the native recut charge read on
the history after exchanging the singleton. -/
theorem completed_shell_centered_action_difference
    {β : ℝ} (hβ : 0 ≤ β) (hn : 3 ≤ n.val)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (pivot : (j.succ,e) ∉ H) (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (z : PairedHistory N a n) :
    let P : Finset (PinnedLink N a n) := {(j.succ,e)}
    let Δ := (R \ H) ∆ P
    let u := U ((joinStationaryShell H).symm z).1
    let p := pinnedHistoryLink z.1 z.2 (j.succ,e)
    let L := u e.1
    let G := u (forward a e.1 e.2)
    let centered := centeredPivotAction β j room e z
    selectedShellLogAction β (H ∪ R) (extendHeldShellFrame Finset.subset_union_left U) z - centered =
      (historyPivotUpdateAction β j room e z (L⁻¹*p.2*G) (L*p.1*G⁻¹)-centered) +
        heldFramedMaskAction β H U Δ (exchangeHeldFramedLinks H U P z) := by
  classical
  intro P Δ u p L G centered
  let Q := R \ H
  let A := heldFramedMaskAction β H U
  have remove : A R z = A Q z := by
    let q := repaintPairedHistory u⁻¹ z
    have quiet : pinnedCutInteractionsOffMatches H (R ∆ Q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,⟨v,hv,vd⟩,_⟩ := Finset.mem_filter.mp hi
      have outside := (Finset.mem_sdiff.mp hv).2
      rcases Finset.mem_symmDiff.mp vd with h|h
      · exact h.2 (Finset.mem_sdiff.mpr ⟨h.1,outside⟩)
      · exact h.2 (Finset.mem_sdiff.mp h.1).1
    exact pinned_contour_action_eq_of_off_tree_parity β q.1 q.2 H R Q (matched z) quiet
  have pH : Disjoint P H :=
    Finset.disjoint_left.mpr fun v hv hh => pivot ((Finset.mem_singleton.mp hv) ▸ hh)
  have qH : Disjoint Q H := Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2
  have dH : Disjoint Δ H :=
    (Finset.disjoint_union_left.mpr ⟨qH,pH⟩).mono_left Finset.symmDiff_subset_union
  have p0 (f : Tile a n) : (0,f) ∉ P := by
    intro h
    exact Fin.succ_ne_zero j (congrArg Prod.fst (Finset.mem_singleton.mp h)).symm
  have d0 (f : Tile a n) : (0,f) ∉ Δ := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => safe _ (Finset.mem_sdiff.mp h.1).1)
      (fun h => p0 _ h.1)
  have join := held_framed_mask_action_symmDiff hβ H Δ P U dH pH d0 p0 z
  change A (Δ ∆ P) z = A Δ (exchangeHeldFramedLinks H U P z)+A P z at join
  rw [show Δ ∆ P = Q by simp [Δ,Q]] at join
  have localAction : A P z = historyPivotUpdateAction β j room e z (L⁻¹*p.2*G) (L*p.1*G⁻¹) :=
    framed_singleton_contour_eq_pivot_update hn hβ j room e u z
  rw [selected_shell_completion_action β H R U matched]
  change A R z-centered = _+A Δ (exchangeHeldFramedLinks H U P z)
  rw [remove,join,localAction]
  ring

/-- On a strong pair, the completed shell debits the centered
payment only through the native phase and recut charges. -/
theorem completed_shell_pivot_debit_le_phase_recut
    {β η : ℝ} (hβ : 0 ≤ β) (η0 : 0 < η) (hn : 3 ≤ n.val)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (pivot : (j.succ,e) ∉ H) (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (z : PairedHistory N a n) (good : centeredPivotGood j room e z) :
    let P : Finset (PinnedLink N a n) := {(j.succ,e)}
    let Δ := (R \ H) ∆ P
    let u := U ((joinStationaryShell H).symm z).1
    let c := centeredPivotFrame j room e z
    let d := returnChord ((u e.1)⁻¹*c.2*u (forward a e.1 e.2)) c.1
    let k : ℝ := (Orient.through ((plane a 1 e.1,e.2.val) : Edge (Site n))).card
    let B := k*(1+η⁻¹)*β*d^2+2*η*centeredPivotFast β j room e z+
      |heldFramedMaskAction β H U Δ (exchangeHeldFramedLinks H U P z)|
    let A := selectedShellLogAction β (H ∪ R) (extendHeldShellFrame Finset.subset_union_left U) z
    let C := centeredPivotAction β j room e z
    centeredPivotPaymentDebit A C ≤ (1-|contourOdds C|)*(1-Real.exp (-B)) := by
  intro P Δ u c d k B A C
  have recut := completed_shell_centered_action_difference hβ hn H R U j room e pivot safe matched z
  let p := pinnedHistoryLink z.1 z.2 (j.succ,e)
  let E := historyPivotUpdateAction β j room e z
    ((u e.1)⁻¹*p.2*u (forward a e.1 e.2)) (u e.1*p.1*(u (forward a e.1 e.2))⁻¹)-C
  let D := heldFramedMaskAction β H U Δ (exchangeHeldFramedLinks H U P z)
  change A-C = E+D at recut
  have thermal := framed_pivot_action_phase_correction hn hβ η0 j room e z
    (u e.1) (u (forward a e.1 e.2)) good
  change |E| ≤ k*(1+η⁻¹)*β*d^2+2*η*centeredPivotFast β j room e z at thermal
  have bound : |A-C| ≤ B := by
    rw [recut]
    exact (abs_add_le E D).trans (add_le_add thermal le_rfl)
  have order : max 0 (|A|-|C|) ≤ B :=
    max_le ((abs_nonneg _).trans bound) ((le_abs_self _).trans
      ((abs_abs_sub_abs_le_abs_sub A C).trans bound))
  unfold centeredPivotPaymentDebit
  have accept : 0 ≤ 1-|contourOdds C| := sub_nonneg.mpr
    ((abs_contourOdds_le C).trans (sub_le_self _ (Real.exp_nonneg _)))
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg order)) _) accept

/-- When the relative cut has a constant color on each unmatched
interaction and the two staple modes align, the entire completed
action is exactly the radial centered action. -/
theorem completed_shell_action_eq_centered_on_matched_date
    {β : ℝ} (hβ : 0 ≤ β) (hn : 3 ≤ n.val)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (pivot : (j.succ,e) ∉ H) (safe : ∀ e : Tile a n, (0,e) ∉ R)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (quiet : pinnedCutInteractionsOffMatches H ((R \ H) ∆ {(j.succ,e)}) = ∅)
    (z : PairedHistory N a n)
    (align : let u := U ((joinStationaryShell H).symm z).1
      let c := centeredPivotFrame j room e z
      (u e.1)⁻¹*c.2*u (forward a e.1 e.2) = c.1) :
    selectedShellLogAction β (H ∪ R) (extendHeldShellFrame Finset.subset_union_left U) z =
      centeredPivotAction β j room e z := by
  let P : Finset (PinnedLink N a n) := {(j.succ,e)}
  let Δ := (R \ H) ∆ P
  let y := exchangeHeldFramedLinks H U P z
  let q := repaintPairedHistory (U ((joinStationaryShell H).symm y).1)⁻¹ y
  let u := U ((joinStationaryShell H).symm z).1
  have recut : heldFramedMaskAction β H U Δ y = 0 := by
    classical
    change pinnedContourLogAction β q.1 q.2 Δ = _
    have eq := pinned_contour_action_eq_of_off_tree_parity β q.1 q.2 H Δ ∅ (matched y)
      (by rw [show (∅ : Finset (PinnedLink N a n)) = ⊥ from rfl, symmDiff_bot]; exact quiet)
    rw [eq]
    simp [pinnedContourLogAction,pinnedCutInteractions]
  have phase := history_pivot_action_eq_centered_of_aligned_staples hn β j room e z
    (u e.1) (u (forward a e.1 e.2)) align
  have paid := completed_shell_centered_action_difference hβ hn H R U j room e pivot safe matched z
  dsimp only at phase paid
  change heldFramedMaskAction β H U ((R \ H) ∆ {(j.succ,e)})
    (exchangeHeldFramedLinks H U {(j.succ,e)} z) = 0 at recut
  simp only [u] at phase
  rw [phase,recut,sub_self,add_zero] at paid
  exact sub_eq_zero.mp paid

/-- Exact agreement of the three other oriented reads on each
incident face gives a complete payment at the matched cut. -/
theorem completed_shell_action_eq_zero_of_matching_detours
    {β : ℝ} (hβ : 0 ≤ β) (hn : 3 ≤ n.val)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (j : Fin N) (room : j.val+1 < N) (e : Tile a n)
    (quiet : pinnedCutInteractionsOffMatches H (R ∆ {(j.succ,e)}) = ∅)
    (z : PairedHistory N a n)
    (matched : ∀ w, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm w).1)⁻¹ w
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (detours : let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
      let X := firstHistoryMiddleWindow j room q
      let Y := firstHistoryMiddleWindow j room (swapPairedHistory q)
      ∀ p ∈ Orient.through l, ∀ r ∈ ({1,2,3} : Finset (Fin 4)),
        Orient.qread X p (Orient.pos l p+r) = Orient.qread Y p (Orient.pos l p+r)) :
    selectedShellLogAction β (H ∪ R) (extendHeldShellFrame Finset.subset_union_left U) z = 0 := by
  let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
  let l : Edge (Site n) := (plane a 1 e.1,e.2.val)
  let X := firstHistoryMiddleWindow j room q
  let Y := firstHistoryMiddleWindow j room (swapPairedHistory q)
  have staples : Orient.sq X l = Orient.sq Y l := by
    unfold Orient.sq
    apply Finset.sum_congr rfl
    intro p hp
    have same (r : Fin 4) (hr : r ∈ ({1,2,3} : Finset (Fin 4))) :
        Orient.qread X p (Orient.pos l p+r) = Orient.qread Y p (Orient.pos l p+r) :=
      detours p hp r hr
    unfold Orient.squat
    rw [same 1 (by simp),same 2 (by simp),same 3 (by simp)]
  rw [selected_shell_completion_action β H R U matched]
  change pinnedContourLogAction β q.1 q.2 R = _
  rw [pinned_contour_action_eq_of_off_tree_parity β q.1 q.2 H R {(j.succ,e)} (matched z) quiet]
  exact singleton_contour_zero_of_shared_staple hn hβ j room e q staples

/-- Each spatial column missing from the held forest contributes
its actual temporal face to a suffix recut, with only the pivot
column excepted. -/
theorem terminal_suffix_singleton_recut_has_exterior
    (H : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n) :
    Fintype.card (Tile a n) ≤
      (pinnedCutInteractionsOffMatches H (pinnedTerminalSuffix j ∆ {(j.succ,e)})).card+H.card+1 := by
  classical
  let R := pinnedTerminalSuffix (a := a) (n := n) j
  let P : Finset (PinnedLink N a n) := {(j.succ,e)}
  let bad : Finset (Tile a n) := insert e (H.image Prod.snd)
  let clean : Finset (Tile a n) := Finset.univ \ bad
  let face : Tile a n ↪ PinnedInteraction N a n :=
    ⟨fun x => .inr (j,.inl x),fun _ _ h => by simpa using h⟩
  have owned : clean.map face ⊆ pinnedCutInteractionsOffMatches H (R ∆ P) := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hl
    have outside := (Finset.mem_sdiff.mp hx).2
    have ne : x ≠ e := fun h => outside (Finset.mem_insert.mpr (Or.inl h))
    have unheld (i : Fin (N+1)) : (i,x) ∉ H := fun h =>
      outside (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd h))
    have p1 : (j.succ,x) ∉ P := by simpa [P] using ne
    have p0 : (j.castSucc,x) ∉ P := by
      intro h
      exact ne (congrArg Prod.snd (Finset.mem_singleton.mp h))
    have r1 : (j.succ,x) ∈ R := by simp [R,pinnedTerminalSuffix]
    have r0 : (j.castSucc,x) ∉ R := by simp [R,pinnedTerminalSuffix]
    have on : (j.succ,x) ∈ R ∆ P := Finset.mem_symmDiff.mpr (Or.inl ⟨r1,p1⟩)
    have off : (j.castSucc,x) ∉ R ∆ P := by simp [Finset.mem_symmDiff,r0,p0]
    change (Sum.inr (j,Sum.inl x) : PinnedInteraction N a n) ∈
      pinnedCutInteractionsOffMatches H (R ∆ P)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(j.succ,x),
      Finset.mem_sdiff.mpr ⟨by simp [pinnedInteractionSupport],unheld _⟩,on⟩,
      (j.castSucc,x),Finset.mem_sdiff.mpr ⟨by simp [pinnedInteractionSupport],unheld _⟩,off⟩
  have csub : clean.card ≤ (pinnedCutInteractionsOffMatches H (R ∆ P)).card := by
    simpa only [Finset.card_map] using Finset.card_le_card owned
  have bsub : bad.card ≤ H.card+1 :=
    (Finset.card_insert_le e (H.image Prod.snd)).trans
      (Nat.add_le_add_right Finset.card_image_le _)
  have total : clean.card+bad.card = Fintype.card (Tile a n) := by
    simpa only [clean,Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  change _ ≤ (pinnedCutInteractionsOffMatches H (R ∆ P)).card+H.card+1
  omega

/-- A held tree cannot make a whole temporal suffix a quiet
single-link recut. Its retained addresses cover at most one
spatial link per vertex, while the slice has three per vertex. -/
theorem held_forest_terminal_suffix_singleton_recut_not_quiet
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B) (j : Fin N) (e : Tile a n) :
    pinnedCutInteractionsOffMatches F.frameSupport (pinnedTerminalSuffix j ∆ {(j.succ,e)}) ≠ ∅ := by
  classical
  intro quiet
  have h := terminal_suffix_singleton_recut_has_exterior F.frameSupport j e
  have held : F.frameSupport.card ≤ Fintype.card (Row a n) := by
    unfold HeldShellForest.frameSupport
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  have positive : 0 < Fintype.card (Row a n) := Fintype.card_pos_iff.mpr ⟨0⟩
  rw [quiet,Finset.card_empty,zero_add] at h
  change Fintype.card (Row a n × Flat a) ≤ _ at h
  rw [Fintype.card_prod,card_flat] at h
  omega

/-- Compress the retained dates into a chronological schedule.
The centered decay depends on their cardinality alone. -/
theorem centered_pivot_selected_dates_survival
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (I : Finset ℕ) (j : ℕ → Fin N) (room : ∀ k, (j k).val+1 < N) (e : ℕ → Tile a n)
    (spaced : ∀ k ∈ I, ∀ i ∈ I, i < k → (j i).val+1 < (j k).val) :
    (∫ z,∏ k ∈ I,|contourOdds (centeredPivotAction β (j k) (room k) (e k) z)|
       ∂wilsonStationaryPairPathLaw β N) ≤
      Real.exp (-((centeredPivotCapFloor β)^2*(I.card:ℝ))) := by
  classical
  let M := I.card
  let f : Fin M ↪o ℕ := I.orderEmbOfFin rfl
  let atDate (k : ℕ) : ℕ := if h : k < M then f ⟨k,h⟩ else k
  let J := j ∘ atDate
  let E := e ∘ atDate
  let H (k : ℕ) : (J k).val+1 < N := room (atDate k)
  have ordered (k : ℕ) (hk : k < M) (i : ℕ) (hi : i < k) : (J i).val+1 < (J k).val := by
    have hi' := hi.trans hk
    simp only [J,Function.comp_apply,atDate,dif_pos hi',dif_pos hk]
    exact spaced _ (I.orderEmbOfFin_mem rfl ⟨k,hk⟩) _ (I.orderEmbOfFin_mem rfl ⟨i,hi'⟩) (f.strictMono hi)
  have all : Finset.univ.image (fun i : Fin M => f i) = I := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact I.orderEmbOfFin_mem rfl i
    · rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Fintype.card_fin]
  have same (z : PairedHistory N a n) :
      (∏ k ∈ Finset.range M,|contourOdds (centeredPivotAction β (J k) (H k) (E k) z)|) =
      ∏ k ∈ I,|contourOdds (centeredPivotAction β (j k) (room k) (e k) z)| := by
    rw [← Fin.prod_univ_eq_prod_range]
    symm
    rw [← all,Finset.prod_image f.injective.injOn]
    apply Finset.prod_congr rfl
    intro k _
    simp only [J,E,Function.comp_apply,atDate,dif_pos k.isLt,Fin.eta]
  have bound := centered_pivot_ordered_survival_le_without_rejection hn hβ M J H E ordered
  dsimp only at bound
  simp_rw [same] at bound
  exact bound

/-- Only genuinely matched stages are counted in the centered
bound. Every discarded factor is bounded by one on the original
history law. -/
theorem completed_shell_survival_le_matched_date_count
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (I : Finset ℕ) (within : I ⊆ Finset.range M)
    (j : ℕ → Fin N) (room : ∀ k, (j k).val+1 < N) (e : ℕ → Tile a n)
    (spaced : ∀ k ∈ I, ∀ i ∈ I, i < k → (j i).val+1 < (j k).val)
    (free : ∀ k ∈ I, ((j k).succ,e k) ∉ H)
    (safe : ∀ k ∈ I, ∀ e : Tile a n, (0,e) ∉ R k)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2)
    (quiet : ∀ k ∈ I, pinnedCutInteractionsOffMatches H ((R k \ H) ∆ {((j k).succ,e k)}) = ∅)
    (align : ∀ k ∈ I, ∀ z, let u := U ((joinStationaryShell H).symm z).1
      let c := centeredPivotFrame (j k) (room k) (e k) z
      (u (e k).1)⁻¹*c.2*u (forward a (e k).1 (e k).2) = c.1) :
    (∫ z,∏ k ∈ Finset.range M,|contourOdds (heldFramedMaskAction β H U (R k) z)|
      ∂wilsonStationaryPairPathLaw β N) ≤ Real.exp (-((centeredPivotCapFloor β)^2*(I.card:ℝ))) := by
  let β0 := zero_le_one.trans hβ
  let q k z := |contourOdds (heldFramedMaskAction β H U (R k) z)|
  let p k z := |contourOdds (centeredPivotAction β (j k) (room k) (e k) z)|
  have same (k : ℕ) (hk : k ∈ I) (z : PairedHistory N a n) : q k z = p k z := by
    have h := completed_shell_action_eq_centered_on_matched_date β0 hn H (R k) U (j k) (room k) (e k)
      (free k hk) (safe k hk) matched (quiet k hk) z (align k hk z)
    rw [selected_shell_completion_action β H (R k) U matched z] at h
    change |contourOdds (heldFramedMaskAction β H U (R k) z)| = _
    rw [h]
  have pB (J : Finset ℕ) : BM (fun z => ∏ k ∈ J,p k z) :=
    ⟨Finset.measurable_prod _ (fun k _ => (continuous_contourOdds.measurable.comp
      (centered_pivot_action_measurable hn β0 (j k) (room k) (e k))).abs),1,fun z => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => by
        rw [abs_abs]
        exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))⟩
  have qB : BM (fun z => ∏ k ∈ Finset.range M,q k z) :=
    ⟨Finset.measurable_prod _ (fun k _ => (continuous_contourOdds.measurable.comp
      (held_framed_mask_action_bm β0 H U Um (R k)).1).abs),1,fun z => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => by
        rw [abs_abs]
        exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))⟩
  let _ : IsProbabilityMeasure (wilsonStationaryPairPathLaw (a := a) (n := n) β N) :=
    wilson_stationary_pair_path_probability β0 N
  refine (integral_mono qB.int (pB I).int fun z => ?_).trans
    (centered_pivot_selected_dates_survival hn hβ I j room e spaced)
  have shrink := Finset.prod_le_prod_of_subset_of_le_one (f := fun k => q k z) within
    (fun _ _ => abs_nonneg _) (fun k _ _ =>
      (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _)))
  exact shrink.trans_eq (Finset.prod_congr rfl fun k hk => same k hk z)

/-- Full covariance on the native source sweep is bounded by the
count of certified centered dates. The certification applies to
the complete cut in the original stationary law. -/
theorem refined_wilson_covariance_le_matched_dates {β Df Dg : ℝ} (hβ : 1 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hf : 3 ≤ nf.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ v X, f (repaint a X v) = f X) (gInv : ∀ v X, g (repaint a X v) = g X)
    (fOsc : ∀ X Y, |f X-f Y| ≤ Df) (gOsc : ∀ X Y, |g X-g Y| ≤ Dg)
    {B : Finset (PinnedLink Nf a nf)} (F : HeldShellForest B) (M : ℕ)
    (I : Finset ℕ) (within : I ⊆ Finset.range M)
    (j : ℕ → Fin Nf) (room : ∀ k, (j k).val+1 < Nf) (e : ℕ → Tile a nf)
    (spaced : ∀ k ∈ I, ∀ i ∈ I, i < k → (j i).val+1 < (j k).val)
    (free : ∀ k ∈ I, ((j k).succ,e k) ∉ F.frameSupport)
    (align : ∀ k ∈ I, ∀ z, let u := F.onFrameSupport.frame ((joinStationaryShell F.frameSupport).symm z).1
      let c := centeredPivotFrame (j k) (room k) (e k) z
      (u (e k).1)⁻¹*c.2*u (forward a (e k).1 (e k).2) = c.1) :
    let source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    (∀ v ∈ source, M < v.1.val) →
    (∀ v ∈ source, ∀ w ∈ target, v.1.val+M < w.1.val) →
    (∀ k ∈ I, pinnedCutInteractionsOffMatches F.frameSupport
      ((pinnedContourLayers source k \ F.frameSupport) ∆ {((j k).succ,e k)}) = ∅) →
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*Real.exp (-((centeredPivotCapFloor β)^2*(I.card:ℝ))) := by
  intro source target buffer gap quiet
  let R := pinnedContourLayers source
  have safe (k : ℕ) (hk : k ∈ I) (p : Tile a nf) : (0,p) ∉ R k := by
    intro h
    obtain ⟨v,hv,_,time⟩ := pinned_contour_layers_time_witness source k (0,p) h
    have late := buffer v hv
    have lt := Finset.mem_range.mp (within hk)
    simp only [Fin.val_zero,zero_add] at time
    omega
  have decay := completed_shell_survival_le_matched_date_count hf hβ F.frameSupport
    F.onFrameSupport.frame F.onFrameSupport.continuous_frame.measurable R M I within j room e
    spaced free safe (fun z _ hv => F.frameSupport_agrees z _ hv) quiet align
  have cov := refined_wilson_covariance_le_completed_native_sweep (zero_le_one.trans hβ) sigma m t b
    direction nf Nf hn s u S D srcChart endChart recordSrc recordEnd f g fb gb fLocal gLocal fInv gInv
    fOsc gOsc F M buffer gap
  have Df0 : 0 ≤ Df := by simpa using fOsc (1 : Leaf SUtwo a n) 1
  have Dg0 : 0 ≤ Dg := by simpa using gOsc (1 : Leaf SUtwo a n) 1
  exact cov.trans (mul_le_mul_of_nonneg_left decay (by positivity))

/-- The actual Pisot count loses only the edited layers and the
separately identified failures of the Wilson date certificate. -/
theorem pisot_rail_tube_unedited_density_excluding_dates
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (u v : List Axis) (b : Cover)
    (balanced : PisotSpec.Subst.ab u = PisotSpec.Subst.ab v) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∀ (a : Axis) (n : Side) (N M : ℕ) (t : Cover) (H B : Finset (PinnedLink N a n)),
        nativeRailAddresses a n N t (railReferenceLinks a c w) ⊆ H →
        ∀ exceptions : Finset ℕ,
          (M:ℝ)/lambda^m-ε-(exceptions.card:ℝ)/lambda^m ≤
            (((nativeUneditedLayers H B (railTubeLayerCut B r t c w z) M \ exceptions).card:ℝ)/lambda^m) := by
  intro ε ε0
  obtain ⟨K,density⟩ := pisot_rail_tube_layer_unedited_density sigma pisot irr lengths u v b balanced r ε ε0
  refine ⟨K,fun m hm => ?_⟩
  intro w z c a n N M t H B retained exceptions
  let I := nativeUneditedLayers H B (railTubeLayerCut B r t c w z) M
  have count : (I.card:ℝ) ≤ ((I \ exceptions).card:ℝ)+(exceptions.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := I) (t := exceptions))
  have div := div_le_div_of_nonneg_right count (pow_pos (zero_lt_one.trans pisot.2.1) m).le
  rw [add_div] at div
  have base : (M:ℝ)/lambda^m-ε ≤ (I.card:ℝ)/lambda^m :=
    density m hm a n N M t H B retained
  linarith only [div,base]

private theorem ordered_survival_le_discounted_debit {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] (q : ℕ → X → ℝ) (M : ℕ)
    (qm : ∀ k < M, Measurable (q k)) (q0 : ∀ k z, 0 ≤ q k z) (q1 : ∀ k z, q k z ≤ 1)
    (δ : ℝ) (bill : ℕ → ℝ) :
    let W k z := ∏ i ∈ Finset.range k,q i z
    (∀ k < M, δ*(∫ z,W k z ∂μ) ≤ (∫ z,W k z*(1-q k z) ∂μ)+bill k) →
    (∫ z,W M z ∂μ) ≤ Real.exp (-(δ*(M:ℝ)))+
      ∑ k ∈ Finset.range M,Real.exp (-(δ*((M-1-k:ℕ):ℝ)))*bill k := by
  intro W pay
  let mass k := ∫ z,W k z ∂μ
  let α := Real.exp (-δ)
  have w0 (k : ℕ) (z : X) : 0 ≤ W k z := Finset.prod_nonneg fun i _ => q0 i z
  have wB (k : ℕ) (hk : k ≤ M) : BM (W k) :=
    ⟨Finset.measurable_prod _ (fun i hi => qm i ((Finset.mem_range.mp hi).trans_le hk)),1,fun z => by
      rw [abs_of_nonneg (w0 k z)]
      exact Finset.prod_le_one (fun i _ => q0 i z) (fun i _ => q1 i z)⟩
  have step (k : ℕ) (hk : k < M) : mass (k+1) ≤ α*mass k+bill k := by
    have drop (z : X) : W k z*(1-q k z) = W k z-W (k+1) z := by
      simp only [W,Finset.prod_range_succ,mul_sub,mul_one]
    have h := pay k hk
    simp_rw [drop] at h
    rw [integral_sub (wB k hk.le).int (wB (k+1) hk).int] at h
    have h' : mass (k+1) ≤ (1-δ)*mass k+bill k := by unfold mass at *; linarith only [h]
    have e : 1-δ ≤ α := by unfold α; linarith only [Real.add_one_le_exp (-δ)]
    exact h'.trans (add_le_add (mul_le_mul_of_nonneg_right e (integral_nonneg (w0 k))) le_rfl)
  have total (n : ℕ) (hn : n ≤ M) :
      mass n ≤ Real.exp (-(δ*(n:ℝ)))+
        ∑ k ∈ Finset.range n,Real.exp (-(δ*((n-1-k:ℕ):ℝ)))*bill k := by
    induction n with
    | zero => simp [mass,W]
    | succ n ih =>
      have head : α*Real.exp (-(δ*(n:ℝ))) = Real.exp (-(δ*((n+1:ℕ):ℝ))) := by
        unfold α
        rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      have tail :
          α*(∑ k ∈ Finset.range n,Real.exp (-(δ*((n-1-k:ℕ):ℝ)))*bill k) =
          ∑ k ∈ Finset.range n,Real.exp (-(δ*((n+1-1-k:ℕ):ℝ)))*bill k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have ht : n+1-1-k = (n-1-k)+1 := by have := Finset.mem_range.mp hk; omega
        rw [ht,← mul_assoc]
        unfold α
        rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
        congr 2
        ring
      refine (step n hn).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (Real.exp_nonneg (-δ))) le_rfl).trans_eq ?_)
      rw [mul_add,head,tail,Finset.sum_range_succ]
      simp [add_assoc]
  exact total M le_rfl

set_option maxHeartbeats 2200000 in
/-- Compare the completed shell to the centered pivot on the same
surviving histories. Only a loss of centered payment is debited, and
later cuts contract every earlier debit. -/
theorem completed_shell_survival_le_centered_pivot_with_debit
    (hn : 3 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) (M : ℕ)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (R : ℕ → Finset (PinnedLink N a n))
    (j : ℕ → Fin N) (room : ∀ k, (j k).val+1 < N) (e : ℕ → Tile a n)
    (free : ∀ k < M, ((j k).succ,e k) ∉ H)
    (fresh : ∀ k < M, ∀ i < k, ((j k).succ,e k) ∉ pinnedContourGrow (R i)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A k := heldFramedMaskAction β H U (R k)
    let C k := centeredPivotAction β (j k) (room k) (e k)
    let W k z := ∏ i ∈ Finset.range k, |contourOdds (A i z)|
    let δ := (centeredPivotCapFloor β)^2
    (∫ z,W M z ∂μ) ≤ Real.exp (-(δ*(M:ℝ)))+
      ∑ k ∈ Finset.range M,Real.exp (-(δ*((M-1-k:ℕ):ℝ))) *
        ∫ z,W k z*centeredPivotPaymentDebit (A k z) (C k z) ∂μ := by
  classical
  intro μ A C W δ
  let β0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 N
  let q k z := |contourOdds (A k z)|
  let p k z := |contourOdds (C k z)|
  let debit k z := centeredPivotPaymentDebit (A k z) (C k z)
  have am (k : ℕ) : Measurable (A k) := (held_framed_mask_action_bm β0 H U Um (R k)).1
  have cm (k : ℕ) : Measurable (C k) := centered_pivot_action_measurable hn β0 (j k) (room k) (e k)
  have oddsB {a : PairedHistory N a n → ℝ} (hm : Measurable a) :
      BM (fun z => |contourOdds (a z)|) :=
    ⟨(continuous_contourOdds.measurable.comp hm).abs,1,fun z => by
      rw [abs_abs]
      exact (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))⟩
  have qb (k) : BM (q k) := oddsB (am k)
  have pb (k) : BM (p k) := oddsB (cm k)
  have db (k) : BM (debit k) :=
    ⟨continuous_centeredPivotPaymentDebit.measurable.comp ((am k).prodMk (cm k)),1,fun z => by
      have h := centered_pivot_payment_debit_range (A k z) (C k z)
      exact (abs_of_nonneg h.1).trans_le h.2⟩
  have q0 (k) (z) : 0 ≤ q k z := abs_nonneg _
  have q1 (k) (z) : q k z ≤ 1 := (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have w0 (k) (z) : 0 ≤ W k z := Finset.prod_nonneg fun i _ => q0 i z
  have wb (k) : BM (W k) :=
    ⟨Finset.measurable_prod _ (fun i _ => (qb i).1),1,fun z => by
      rw [abs_of_nonneg (w0 k z)]
      exact Finset.prod_le_one (fun i _ => q0 i z) (fun i _ => q1 i z)⟩
  refine ordered_survival_le_discounted_debit (μ := μ) q M (fun k _ => (qb k).1)
    q0 q1 δ (fun k => ∫ z,W k z*debit k z ∂μ) ?_
  intro k hk
  have frozen (z : PairedHistory N a n) (x y : SUtwo.El) :
      W k (z.1,updateBothHistoryLinks z.2 (j k) (e k) x y) = W k z := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    let w : PairedHistory N a n := (z.1,updateBothHistoryLinks z.2 (j k) (e k) x y)
    have eq (l : PinnedLink N a n) (hl : l ≠ ((j k).succ,e k)) :
        pinnedHistoryLink w.1 w.2 l = pinnedHistoryLink z.1 z.2 l :=
      (update_both_pivot_read z (j k) (e k) x y l).trans (if_neg hl)
    let frame := U ((joinStationaryShell H).symm z).1
    have frameEq : U ((joinStationaryShell H).symm w).1 = frame := by
      apply congrArg U
      funext v
      exact eq (v.1.1.succ,v.1.2) (fun h => free k hk (h ▸ v.2))
    have same : A i w = A i z := by
      change selectedShellLogAction β (R i) (fun _ => U ((joinStationaryShell H).symm w).1) w =
        selectedShellLogAction β (R i) (fun _ => frame) z
      rw [frameEq]
      apply selected_shell_log_action_congr
      · intro v hv
        exact eq v (fun h => fresh k hk i hi' (h ▸ Finset.mem_union_left _ hv))
      · intro l hl v hv
        obtain ⟨_,⟨s,hs,on⟩,_⟩ := Finset.mem_filter.mp hl
        have reach : v ∈ pinnedContourGrow (R i) :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hv,s,hs,on⟩)
        exact eq v (fun h => fresh k hk i hi' (h ▸ reach))
    change |contourOdds (A i w)| = |contourOdds (A i z)|
    rw [same]
  have centered := centered_pivot_survivor_payment_without_rejection hn hβ (j k) (room k) (e k)
    (W k) (wb k) (w0 k) frozen
  have compare : (∫ z,W k z*(1-p k z) ∂μ) ≤
      (∫ z,W k z*(1-q k z) ∂μ)+(∫ z,W k z*debit k z ∂μ) := by
    have qI : Integrable (fun z => W k z*(1-q k z)) μ := ((wb k).mul ((BM.const 1).sub (qb k))).int
    have dI : Integrable (fun z => W k z*debit k z) μ := ((wb k).mul (db k)).int
    rw [← integral_add qI dI]
    apply integral_mono ((wb k).mul ((BM.const 1).sub (pb k))).int (qI.add dI)
    intro z
    change W k z*(1-p k z) ≤ W k z*(1-q k z)+W k z*debit k z
    have h := contour_odds_le_centered_add_debit (A k z) (C k z)
    nlinarith only [mul_le_mul_of_nonneg_left h (w0 k z)]
  exact centered.trans compare

/-- Compare the full covariance-reversing native sweep with the
centered witnesses. The physical clock guarantees that earlier
cuts retain their weights when a witness is refreshed. -/
theorem refined_wilson_covariance_le_completed_pivot_comparison {β Df Dg : ℝ} (hβ : 1 ≤ β)
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hf : 3 ≤ nf.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ v X, f (repaint a X v) = f X) (gInv : ∀ v X, g (repaint a X v) = g X)
    (fOsc : ∀ X Y, |f X-f Y| ≤ Df) (gOsc : ∀ X Y, |g X-g Y| ≤ Dg)
    {B : Finset (PinnedLink Nf a nf)} (F : HeldShellForest B) (M : ℕ)
    (j : ℕ → Fin Nf) (room : ∀ k, (j k).val+1 < Nf) (e : ℕ → Tile a nf)
    (free : ∀ k < M, ((j k).succ,e k) ∉ F.frameSupport) :
    let source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    (∀ v ∈ source, M < v.1.val) →
    (∀ v ∈ source, ∀ w ∈ target, v.1.val+M < w.1.val) →
    (∀ k < M, ∀ v ∈ source, v.1.val+M < (j k).val+1) →
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let A k := heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (pinnedContourLayers source k)
    let C k := centeredPivotAction β (j k) (room k) (e k)
    let W k z := ∏ i ∈ Finset.range k, |contourOdds (A i z)|
    let δ := (centeredPivotCapFloor β)^2
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤ (Df*Dg)/2*
      (Real.exp (-(δ*(M:ℝ)))+
        ∑ k ∈ Finset.range M,Real.exp (-(δ*((M-1-k:ℕ):ℝ))) *
          ∫ z,W k z*centeredPivotPaymentDebit (A k z) (C k z) ∂μ) := by
  intro source target buffer gap after μ A C W δ
  have fresh (k : ℕ) (hk : k < M) (i : ℕ) (hi : i < k) :
      ((j k).succ,e k) ∉ pinnedContourGrow (pinnedContourLayers source i) := by
    intro h
    have reaches := pinned_contour_layers_time_witness source (i+1) ((j k).succ,e k) h
    obtain ⟨v,hv,clock,_⟩ := reaches
    have h := after k hk v hv
    simp only [Fin.val_succ] at clock
    omega
  have decay := completed_shell_survival_le_centered_pivot_with_debit hf hβ M F.frameSupport
    F.onFrameSupport.frame F.onFrameSupport.continuous_frame.measurable (pinnedContourLayers source)
    j room e free fresh
  have cov := refined_wilson_covariance_le_completed_native_sweep (zero_le_one.trans hβ) sigma m t b
    direction nf Nf hn s u S D srcChart endChart recordSrc recordEnd f g fb gb fLocal gLocal fInv gInv
    fOsc gOsc F M buffer gap
  have Df0 : 0 ≤ Df := by simpa using fOsc (1 : Leaf SUtwo a n) 1
  have Dg0 : 0 ≤ Dg := by simpa using gOsc (1 : Leaf SUtwo a n) 1
  exact cov.trans (mul_le_mul_of_nonneg_left decay (by positivity))

set_option maxHeartbeats 950000 in
/-- Recut a common part of the native Wilson law. Its full change
of log likelihood is exactly the undivided action of the changed
addresses, integrated on the same common part. The old volume of
the exchange has cancelled. -/
theorem held_framed_action_edit_on_common_part {β : ℝ} (hβ : 0 ≤ β)
    (H E F : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    let p (z : PairedHistory N a n) := min 1 (Real.exp (-A E z))
    (∫ z,p z*|A F z-A E z| ∂μ) =
      ∫ z,p z*|A (E ∆ F) z| ∂μ := by
  intro μ A p
  let T := exchangeHeldFramedLinks H U E
  let D := E ∆ F
  have dH : Disjoint D H := (Finset.disjoint_union_left.mpr ⟨eH,fH⟩).mono_left Finset.symmDiff_subset_union
  have df (e : Tile a n) : (0,e) ∉ D := fun h =>
    (Finset.mem_symmDiff.mp h).elim (fun h => ef e h.1) (fun h => ff e h.1)
  have edit (z) : A F z-A E z = A D (T z) := by
    have h := held_framed_mask_action_symmDiff hβ H D E U dH eH df ef z
    rw [show D ∆ E = F by simp [D,symmDiff_symmDiff_self']] at h
    change A F z = A D (T z)+A E z at h
    linarith only [h]
  have reverse (z) : A E (T z) = -A E z := by
    have h := held_framed_mask_action_symmDiff hβ H E E U eH eH ef ef z
    change A (E ∆ E) z = A E (T z)+A E z at h
    have zero : A ⊥ z = 0 := by
      simp [A,heldFramedMaskAction,pinnedContourLogAction,pinnedCutInteractions]
    rw [symmDiff_self,zero] at h
    linarith only [h]
  have invariant (z) : Real.exp (-A E z)*p (T z) = p z := by
    change Real.exp (-A E z)*min 1 (Real.exp (-A E (T z))) = p z
    rw [reverse,neg_neg,mul_min_of_nonneg _ _ (Real.exp_nonneg _),mul_one,← Real.exp_add,
      neg_add_cancel,Real.exp_zero,min_comm]
  have pres := exchange_held_framed_links_preserving hβ H U Um E
  have invol := exchange_held_framed_links_involutive H U E eH
  have tilt := stationary_involution_exchange_map hβ T (A E) pres invol
    (fun z => held_framed_mask_density hβ H U E eH ef z)
  have AE := (held_framed_mask_action_bm hβ H U Um E).1
  have AD := (held_framed_mask_action_bm hβ H U Um D).1
  have pm : Measurable p := measurable_const.min AE.neg.exp
  let G := fun z : PairedHistory N a n => p (T z)*|A D z|
  have Gm : Measurable G := (pm.comp pres.measurable).mul AD.abs
  have move := integral_map (μ := μ) pres.measurable.aemeasurable
    (f := G) Gm.aestronglyMeasurable
  have rm : Measurable (fun z => ENNReal.ofReal (Real.exp (-A E z))) := AE.neg.exp.ennreal_ofReal
  rw [tilt] at move
  change (∫ y,G y ∂μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-A E z)))) =
    ∫ z,G (T z) ∂μ at move
  rw [integral_withDensity_eq_integral_toReal_smul rm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) G] at move
  have left (z) : (ENNReal.ofReal (Real.exp (-A E z))).toReal • G z = p z*|A D z| := by
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    change Real.exp (-A E z)*(p (T z)*|A D z|) = _
    rw [← mul_assoc,invariant]
  have right (z) : G (T z) = p z*|A D (T z)| := by
    change p (T (T z))*_ = _
    rw [show T (T z) = z from invol z]
  simp_rw [left,right,← edit] at move
  exact move.symm

/-- Pay the relative change after completing both exchanges. The
old common weight is retained and only the original undivided
relative action is integrated. -/
theorem selected_shell_completed_edit_on_common_part {β : ℝ} (hβ : 0 ≤ β)
    (H E F : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (matched : ∀ z, ∀ v ∈ H, let q := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
      (pinnedHistoryLink q.1 q.2 v).1 = (pinnedHistoryLink q.1 q.2 v).2) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let AE := selectedShellLogAction β (H ∪ E) (extendHeldShellFrame Finset.subset_union_left U)
    let AF := selectedShellLogAction β (H ∪ F) (extendHeldShellFrame Finset.subset_union_left U)
    let p (z : PairedHistory N a n) := min 1 (Real.exp (-AE z))
    (∫ z,p z*|AF z-AE z| ∂μ) =
      ∫ z,p z*|heldFramedMaskAction β H U (E ∆ F) z| ∂μ := by
  intro μ AE AF p
  have old := held_framed_action_edit_on_common_part hβ H E F U Um eH fH ef ff
  dsimp only [AE,AF,p]
  simp_rw [selected_shell_completion_action β H E U matched,
    selected_shell_completion_action β H F U matched]
  exact old

set_option maxHeartbeats 1000000 in
/-- A paid parent cut passes a positive fraction to its recut.
The fraction comes entirely from the Wilson action of the changed
addresses. -/
theorem held_framed_common_floor_of_raw_edit {β : ℝ} (hβ : 0 ≤ β)
    (H E F : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (eH : Disjoint E H) (fH : Disjoint F H)
    (ef : ∀ e : Tile a n, (0,e) ∉ E) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    {b C : ℝ} (b0 : 0 < b) (paid : b ≤ heldFramedMaskCommon β H U E)
    (budget : (∫ z, |heldFramedMaskAction β H U (E ∆ F) z|
      ∂wilsonStationaryPairPathLaw β N) ≤ C) :
    b*Real.exp (-(C/b)) ≤ heldFramedMaskCommon β H U F := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let A := heldFramedMaskAction β H U
  let p (R : Finset (PinnedLink N a n)) (z : PairedHistory N a n) := min 1 (Real.exp (-A R z))
  let diff (z : PairedHistory N a n) := |A F z-A E z|
  have p0 (R) (z) : 0 ≤ p R z := le_min zero_le_one (Real.exp_nonneg _)
  have pb (R) : BM (p R) :=
    ⟨measurable_const.min (held_framed_mask_action_bm hβ H U Um R).1.neg.exp,1,
      fun z => (abs_of_nonneg (p0 R z)).trans_le (min_le_left _ _)⟩
  have ab (R) : BM (A R) := held_framed_mask_action_bm hβ H U Um R
  obtain ⟨L,cap⟩ := ((ab F).sub (ab E)).2
  have db : BM diff := ⟨((ab F).1.sub (ab E).1).abs,L,fun z => by
    simpa only [diff,abs_abs] using cap z⟩
  obtain ⟨L',cap'⟩ := (ab (E ∆ F)).2
  have rb : BM (fun z => |A (E ∆ F) z|) :=
    ⟨(ab _).1.abs,L',fun z => by simpa only [abs_abs] using cap' z⟩
  have shift := held_framed_action_edit_on_common_part hβ H E F U Um eH fH ef ff
  change (∫ z,p E z*diff z ∂μ) = ∫ z,p E z*|A (E ∆ F) z| ∂μ at shift
  have bill : (∫ z,p E z*diff z ∂μ) ≤ C := by
    rw [shift]
    exact (integral_mono ((pb E).mul rb).int rb.int
      (fun z => mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _))).trans budget
  have c0 : 0 ≤ C := (integral_nonneg fun z => abs_nonneg (A (E ∆ F) z)).trans budget
  have mean : (∫ z,p E z*diff z ∂μ) ≤ (C/b)*(∫ z,p E z ∂μ) :=
    bill.trans (calc
      C = (C/b)*b := (div_mul_cancel₀ C b0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left paid (div_nonneg c0 b0.le))
  have rate := contour_paid_mass_from_mean (μ := μ) (pb E) db (p0 E) mean
  have eb : BM (fun z => Real.exp (-diff z)) :=
    ⟨db.1.neg.exp,1,fun z => (abs_of_nonneg (Real.exp_nonneg _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))⟩
  have compare (z) : p E z*Real.exp (-diff z) ≤ p F z := by
    have exp1 : Real.exp (-diff z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    have top : p E z*Real.exp (-diff z) ≤ 1 :=
      (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left _ _)).trans exp1
    have branch : p E z*Real.exp (-diff z) ≤ Real.exp (-A F z) := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        change -A E z + -|A F z-A E z| ≤ -A F z
        linarith only [le_abs_self (A F z-A E z)])
    exact le_min top branch
  change b*Real.exp (-(C/b)) ≤ ∫ z,p F z ∂μ
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left paid (Real.exp_nonneg _)).trans
    (rate.trans (integral_mono ((pb E).mul eb).int (pb F).int compare))

set_option maxHeartbeats 1100000 in
/-- An ordered family with settled earlier charges pays exactly the
signed action of its physical parity mask. No action term on a
shared address survives twice. -/
theorem held_framed_ordered_action_eq_parity {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (dis : ∀ k < M, Disjoint (R k) H)
    (free : ∀ k < M, ∀ e : Tile a n, (0,e) ∉ R k)
    (earlier : ∀ i k, i < k → k < M → ∀ z,
      heldFramedMaskAction β H U (R i) (exchangeHeldFramedLinks H U (R k) z) =
        heldFramedMaskAction β H U (R i) z)
    (z : PairedHistory N a n) :
    heldFramedMaskAction β H U (heldCutParity R M) z =
      ∑ k ∈ Finset.range M, heldFramedMaskAction β H U (R k) z := by
  have guards := held_cut_parity_guards H R M dis free
  let A := heldFramedMaskAction β H U
  let T := exchangeHeldFramedLinks H U
  have paid (k) (bound : k ≤ M) (z) :
      A (heldCutParity R k) z = ∑ i ∈ Finset.range k, A (R i) z := by
    induction k generalizing z with
    | zero => simp [A,heldCutParity,heldFramedMaskAction,pinnedContourLogAction,pinnedCutInteractions]
    | succ k ih =>
      have lt := Nat.lt_of_succ_le bound
      have hk := guards k lt.le
      have step : A (heldCutParity R k ∆ R k) z =
          A (heldCutParity R k) (T (R k) z)+A (R k) z :=
        held_framed_mask_action_symmDiff hβ H _ _ U hk.1 (dis k lt) hk.2 (free k lt) z
      rw [heldCutParity,step,ih lt.le (T (R k) z),Finset.sum_range_succ]
      apply congrArg (fun q => q + A (R k) z)
      apply Finset.sum_congr rfl
      intro i hi
      exact earlier i k (Finset.mem_range.mp hi) lt z
  exact paid M le_rfl z

/-- The signed action of the parity exchange controls the sum of
the original absolute action means. The extra cost per cut is a
universal normalization constant. -/
theorem held_framed_ordered_abs_means_le_parity_mean {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (Um : Measurable U) (R : ℕ → Finset (PinnedLink N a n)) (M : ℕ)
    (dis : ∀ k < M, Disjoint (R k) H)
    (free : ∀ k < M, ∀ e : Tile a n, (0,e) ∉ R k)
    (earlier : ∀ i k, i < k → k < M → ∀ z,
      heldFramedMaskAction β H U (R i) (exchangeHeldFramedLinks H U (R k) z) =
        heldFramedMaskAction β H U (R i) z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U
    (∑ k ∈ Finset.range M,∫ z, |A (R k) z| ∂μ) ≤
      (∫ z,A (heldCutParity R M) z ∂μ)+(M:ℝ)*(2*Real.exp (-1)) := by
  intro μ A
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have each (k) (hk : k ∈ Finset.range M) := held_framed_action_abs_mean_le_signed hβ H (R k)
    U Um (dis k (Finset.mem_range.mp hk)) (free k (Finset.mem_range.mp hk))
  have sum := Finset.sum_le_sum each
  change _ ≤ ∑ k ∈ Finset.range M, ((∫ z,A (R k) z ∂μ)+2*Real.exp (-1)) at sum
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← integral_finsetSum _ (fun k _ => (held_framed_mask_action_bm hβ H U Um (R k)).int)] at sum
  simp_rw [← held_framed_ordered_action_eq_parity hβ H U R M dis free earlier] at sum
  exact sum

private theorem xor_colors_iff {p q r s : Prop}
    (single : ¬ (¬ (p ↔ q) ∧ ¬ (r ↔ s))) :
    (((p ∧ ¬ r) ∨ (r ∧ ¬ p)) ↔ ((q ∧ ¬ s) ∨ (s ∧ ¬ q))) ↔ (p ↔ q) ∧ (r ↔ s) := by
  classical
  tauto

private theorem held_cut_parity_colors_iff
    (R : ℕ → Finset (PinnedLink N a n)) (u v : PinnedLink N a n) (M : ℕ)
    (single : ∀ i < M, ∀ j < M, ¬ (u ∈ R i ↔ v ∈ R i) → ¬ (u ∈ R j ↔ v ∈ R j) → i = j) :
    (u ∈ heldCutParity R M ↔ v ∈ heldCutParity R M) ↔ ∀ k < M, (u ∈ R k ↔ v ∈ R k) := by
  classical
  induction M with
  | zero => simp [heldCutParity]
  | succ M ih =>
    have prev := ih (fun i hi j hj => single i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
    have together : (∀ k < M+1, (u ∈ R k ↔ v ∈ R k)) ↔
        (∀ k < M, (u ∈ R k ↔ v ∈ R k)) ∧ (u ∈ R M ↔ v ∈ R M) := by
      exact ⟨fun h => ⟨fun k hk => h k (by omega),h M (by omega)⟩,
        fun ⟨h,l⟩ k hk => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (h k) (fun h => h ▸ l)⟩
    rw [together,← prev]
    have noDouble : ¬ (¬ (u ∈ heldCutParity R M ↔ v ∈ heldCutParity R M) ∧
        ¬ (u ∈ R M ↔ v ∈ R M)) := by
      intro ⟨old,fresh⟩
      apply old
      apply prev.mpr
      intro i hi
      by_contra h
      have clash := single i (Nat.lt_succ_of_lt hi) M (by omega) h fresh
      omega
    simp only [heldCutParity,Finset.mem_symmDiff]
    exact xor_colors_iff noDouble

open Classical in
/-- The full odd exchange crosses exactly the plaquettes crossed by
the native layers. Each plaquette has one owner, including faces
outside the placed rail chart. -/
theorem native_parity_straddlers_eq_union
    (H B : Finset (PinnedLink N a n)) (M : ℕ) :
    pinnedCutInteractionsOffMatches H (heldCutParity (nativeFreeLayerCut H B) M) =
      (Finset.range M).biUnion fun k => pinnedCutInteractionsOffMatches H (nativeFreeLayerCut H B k) := by
  classical
  let R := nativeFreeLayerCut H B
  let crosses (k : ℕ) := pinnedCutInteractionsOffMatches H (R k)
  have apart (i j : ℕ) (ne : i ≠ j) : Disjoint (crosses i) (crosses j) := by
    have h := native_ambient_relative_straddlers_disjoint H B (fun _ => ∅) (fun _ => ∅)
      (fun _ => Finset.Subset.rfl) i j ne
    rw [Finset.union_empty] at h
    simp only [show (∅ : Finset (PinnedLink N a n)) = ⊥ from rfl,symmDiff_bot] at h
    exact h
  have crossing (r : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n) :
      i ∈ pinnedCutInteractionsOffMatches H r ↔
        ∃ u ∈ pinnedUnmatchedSupport H i, ∃ v ∈ pinnedUnmatchedSupport H i, ¬ (u ∈ r ↔ v ∈ r) := by
    constructor
    · intro h
      obtain ⟨_,⟨u,hu,yes⟩,v,hv,no⟩ := Finset.mem_filter.mp h
      exact ⟨u,hu,v,hv,fun p => no (p.mp yes)⟩
    · rintro ⟨u,hu,v,hv,ne⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      by_cases p : u ∈ r
      · exact ⟨⟨u,hu,p⟩,v,hv,fun q => ne (iff_of_true p q)⟩
      · exact ⟨⟨v,hv,by_contra fun q => ne (iff_of_false p q)⟩,u,hu,p⟩
  have colors (i : PinnedInteraction N a n) (u v : PinnedLink N a n)
      (hu : u ∈ pinnedUnmatchedSupport H i) (hv : v ∈ pinnedUnmatchedSupport H i) :
      (u ∈ heldCutParity R M ↔ v ∈ heldCutParity R M) ↔ ∀ k < M, (u ∈ R k ↔ v ∈ R k) := by
    apply held_cut_parity_colors_iff
    intro p _ q _ hp hq
    by_contra ne
    exact Finset.disjoint_left.mp (apart p q ne)
      ((crossing (R p) i).mpr ⟨u,hu,v,hv,hp⟩) ((crossing (R q) i).mpr ⟨u,hu,v,hv,hq⟩)
  ext i
  change i ∈ pinnedCutInteractionsOffMatches H (heldCutParity R M) ↔ i ∈ (Finset.range M).biUnion crosses
  rw [crossing,Finset.mem_biUnion]
  constructor
  · rintro ⟨u,hu,v,hv,mixed⟩
    have date : ∃ k < M, ¬ (u ∈ R k ↔ v ∈ R k) := by
      by_contra none
      push Not at none
      exact mixed ((colors i u v hu hv).mpr none)
    obtain ⟨k,hk,h⟩ := date
    exact ⟨k,Finset.mem_range.mpr hk,(crossing (R k) i).mpr ⟨u,hu,v,hv,h⟩⟩
  · rintro ⟨k,hk,h⟩
    obtain ⟨u,hu,v,hv,mixed⟩ := (crossing (R k) i).mp h
    exact ⟨u,hu,v,hv,fun same => mixed ((colors i u v hu hv).mp same k (Finset.mem_range.mp hk))⟩

/-- A sweep pays its total absolute action on the original law. Keeping
the final surviving weight in every payment gives the same budget for
the complete cuts, without a comparison to single-link exchanges. -/
theorem ordered_odds_survival_le_of_total_action {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] (A : ℕ → X → ℝ) (M : ℕ)
    (ab : ∀ k < M, BM (A k)) {C : ℝ}
    (budget : (∑ k ∈ Finset.range M,∫ z,|A k z| ∂μ) ≤ C*(M:ℝ))
    (T : ℝ) :
    let W (r : ℕ) (z : X) := ∏ k ∈ Finset.range r,|contourOdds (A k z)|
    (1+(M:ℝ)*Real.exp (-T)*(1+T))*(∫ z,W M z ∂μ) ≤
      1+(M:ℝ)*Real.exp (-T)*C := by
  intro W
  let q (k : ℕ) (z : X) := |contourOdds (A k z)|
  let v (z : X) := W M z
  let s := ∫ z,v z ∂μ
  let loss (k : ℕ) (z : X) := v z*(1-q k z)
  have q1 (k : ℕ) (z : X) : q k z ≤ 1 :=
    (abs_contourOdds_le _).trans (sub_le_self _ (Real.exp_nonneg _))
  have w0 (r : ℕ) (z : X) : 0 ≤ W r z := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have w1 (r : ℕ) (z : X) : W r z ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => q1 k z)
  have step (k : ℕ) (z : X) : W (k+1) z = W k z*q k z := Finset.prod_range_succ _ _
  have mono (z : X) : Antitone (fun k => W k z) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [step]
    exact mul_le_of_le_one_right (w0 k z) (q1 k z)
  have qm (k : ℕ) (hk : k < M) : Measurable (q k) :=
    (continuous_contourOdds.measurable.comp (ab k hk).1).abs
  have vb : BM v := ⟨Finset.measurable_prod _ (fun k hk => qm k (Finset.mem_range.mp hk)),
    1,fun z => (abs_of_nonneg (w0 M z)).trans_le (w1 M z)⟩
  have lb (k : ℕ) (hk : k < M) : BM (loss k) :=
    vb.mul ⟨measurable_const.sub (qm k hk),1,fun z => by
      rw [abs_of_nonneg (sub_nonneg.mpr (q1 k z))]
      exact sub_le_self _ (abs_nonneg _)⟩
  have drop (z : X) : (∑ k ∈ Finset.range M,loss k z) ≤ 1-v z := by
    have telescopes : (∑ k ∈ Finset.range M,(W k z-W (k+1) z)) = 1-v z := by
      have h := congrArg Neg.neg (Finset.sum_range_sub (fun k => W k z) M)
      rw [← Finset.sum_neg_distrib] at h
      simpa only [v,W,neg_sub,Finset.range_zero,Finset.prod_empty] using h
    rw [← telescopes]
    refine Finset.sum_le_sum fun k hk => ?_
    dsimp only [loss,v]
    have h := mul_le_mul_of_nonneg_right (mono z (Finset.mem_range.mp hk).le) (sub_nonneg.mpr (q1 k z))
    simpa only [step,mul_sub,mul_one] using h
  have pay (k : ℕ) (hk : k ∈ Finset.range M) :
      Real.exp (-T)*((1+T)*s-(∫ z,|A k z| ∂μ)) ≤ ∫ z,loss k z ∂μ := by
    have ai : Integrable (fun z => |A k z|) μ := (ab k (Finset.mem_range.mp hk)).int.abs
    have tangent (z : X) :
        Real.exp (-T)*((1+T)*v z-|A k z|) ≤ loss k z := by
      have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (T-|A k z|))
        (Real.exp_nonneg (-T))
      rw [← Real.exp_add, show (T-|A k z|)+ -T = -|A k z| by ring] at e
      have r : (1+T-|A k z|)*Real.exp (-T) ≤ 1-q k z := by
        linarith only [e,abs_contourOdds_le (A k z)]
      have h := mul_le_mul_of_nonneg_right r (w0 M z)
      have h' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg (A k z)) (w1 M z))
        (Real.exp_nonneg (-T))
      change Real.exp (-T)*(v z*|A k z|) ≤ _ at h'
      rw [mul_comm (1-q k z)] at h
      change _ ≤ loss k z at h
      nlinarith only [h,h']
    have h := integral_mono (((vb.int.const_mul (1+T)).sub ai).const_mul (Real.exp (-T)))
      (lb k (Finset.mem_range.mp hk)).int tangent
    change (∫ z,Real.exp (-T)*((1+T)*v z-|A k z|) ∂μ) ≤ _ at h
    rw [integral_const_mul,integral_sub (vb.int.const_mul (1+T)) ai,integral_const_mul] at h
    exact h
  have total := Finset.sum_le_sum pay
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at total
  have telescoped := integral_mono (μ := μ)
    (integrable_finsetSum _ (fun k hk => (lb k (Finset.mem_range.mp hk)).int))
    ((integrable_const (1:ℝ)).sub vb.int) drop
  change (∫ z,∑ k ∈ Finset.range M,loss k z ∂μ) ≤ ∫ z,1-v z ∂μ at telescoped
  rw [integral_finsetSum _ (fun k hk => (lb k (Finset.mem_range.mp hk)).int),
    integral_sub (integrable_const (1:ℝ)) vb.int,integral_const,probReal_univ,one_smul] at telescoped
  change _ ≤ 1-s at telescoped
  have cmp := mul_le_mul_of_nonneg_left budget (Real.exp_nonneg (-T))
  change (1+(M:ℝ)*Real.exp (-T)*(1+T))*s ≤ _
  nlinarith only [total,telescoped,cmp]

/-- In the native growing sweep all later exchanges leave the earlier
charges fixed. The entire signed action of the odd exchange therefore
pays the survival estimate on the complete plaquette configuration. -/
theorem native_survival_le_of_signed_parity_budget {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (source : Finset (PinnedLink N a n)) (M : ℕ)
    (safe : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers source M)
    {C : ℝ} (T : ℝ) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let R := nativeFreeLayerCut H source
    let A := heldFramedMaskAction β H U
    (∫ z,A (heldCutParity R M) z ∂μ) ≤ C*(M:ℝ) →
    (1+(M:ℝ)*Real.exp (-T)*(1+T))*
      (∫ z,∏ k ∈ Finset.range M,|contourOdds (A (R k) z)| ∂μ) ≤
      1+(M:ℝ)*Real.exp (-T)*(C+2*Real.exp (-1)) := by
  intro μ H U R A budget
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have dis (k : ℕ) : Disjoint (R k) H :=
    Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2
  have free (k : ℕ) (hk : k < M) (e : Tile a n) : (0,e) ∉ R k := fun hv =>
    safe e (pinned_contour_layers_mono source hk.le (Finset.mem_sdiff.mp hv).1)
  have earlier (i k : ℕ) (hi : i < k) (hk : k < M) (z : PairedHistory N a n) :
      A (R i) (exchangeHeldFramedLinks H U (R k) z) = A (R i) z :=
    held_framed_layer_action_fixed_by_later_cut H source (R k) U hi Finset.Subset.rfl
      (free k hk) (dis k) z (F.frameSupport_agrees z)
  let Um := F.onFrameSupport.continuous_frame.measurable
  have total := held_framed_ordered_abs_means_le_parity_mean hβ H U Um R M
    (fun k _ => dis k) free earlier
  have bill := total.trans (add_le_add budget le_rfl)
  rw [mul_comm (M:ℝ) (2*Real.exp (-1)), ← add_mul] at bill
  exact ordered_odds_survival_le_of_total_action (μ := μ) (fun k => A (R k)) M
    (fun k _ => held_framed_mask_action_bm hβ H U Um (R k)) bill T

/-- An explicit survival bound with the exact number of native stages.
The mean cost of the full odd exchange may grow sublogarithmically. -/
theorem native_survival_le_logarithmic_of_signed_parity_budget {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (source : Finset (PinnedLink N a n)) {M : ℕ} (many : 0 < M)
    (safe : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers source M)
    {C : ℝ} :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let H := F.frameSupport
    let R := nativeFreeLayerCut H source
    let A := heldFramedMaskAction β H F.onFrameSupport.frame
    (∫ z,A (heldCutParity R M) z ∂μ) ≤ C*(M:ℝ) →
    (∫ z,∏ k ∈ Finset.range M,|contourOdds (A (R k) z)| ∂μ) ≤
      (1+C+2*Real.exp (-1))/(2+Real.log (M:ℝ)) := by
  intro μ H R A budget
  have pos : (0:ℝ) < M := Nat.cast_pos.mpr many
  have atLeastOne : (1:ℝ) ≤ M := by exact_mod_cast many
  have rate : (M:ℝ)*Real.exp (-Real.log (M:ℝ)) = 1 := by
    rw [Real.exp_neg,Real.exp_log pos,mul_inv_cancel₀ pos.ne']
  have ln := Real.log_nonneg atLeastOne
  have bound := native_survival_le_of_signed_parity_budget hβ F source M safe (Real.log (M:ℝ)) budget
  simp only [rate,one_mul] at bound
  apply (le_div_iff₀ (by positivity)).mpr
  change (∫ z,∏ k ∈ Finset.range M,|contourOdds (A (R k) z)| ∂μ)*(2+Real.log (M:ℝ)) ≤ _
  rw [mul_comm]
  convert bound using 1 <;> ring

/-- Apply the single parity budget to the physical refined readouts,
with the same placed terminal core and the same stationary history. -/
theorem refined_wilson_covariance_le_signed_parity_budget
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X)
    {anchor : Finset (PinnedLink Nf a nf)} (K : HeldShellForest anchor)
    {M : ℕ} (many : 0 < M) {β : ℝ} (hβ : 0 ≤ β) {C : ℝ} :
    let terminal := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    (∀ r ∈ terminal, M < r.1.val ∧ r.1.val+M < Nf) →
    (∀ l ∈ source, ∀ r ∈ terminal, l.1.val+M < r.1.val) →
    let H := K.frameSupport
    let A := heldFramedMaskAction β H K.onFrameSupport.frame
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    (∫ z,A (heldCutParity (nativeFreeLayerCut H terminal) M) z ∂μ) ≤ C*(M:ℝ) →
    |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
      (Df*Dg)/2*((1+C+2*Real.exp (-1))/(2+Real.log (M:ℝ))) := by
  intro terminal source window sep H A μ budget
  have safe (e : Tile a nf) : (0,e) ∉ pinnedContourLayers terminal M := by
    intro hx
    obtain ⟨v,hv,_,early⟩ := pinned_contour_layers_time_witness terminal M (0,e) hx
    have h := (window v hv).1
    simp only [Fin.val_zero,zero_add] at early
    omega
  have paid := native_survival_le_logarithmic_of_signed_parity_budget hβ K terminal many safe budget
  have actual := refined_wilson_covariance_le_native_layer_survival sigma m t b direction nf Nf hn
    s u S D srcChart endChart recordSrc recordEnd f g fb gb Df0 fosc gosc fLocal gLocal fInv gInv
    K M hβ window sep
  have Dg0 : 0 ≤ Dg := by simpa using gosc (1 : Leaf SUtwo a n) 1
  refine actual.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [nativeRepairSurvivor,one_mul] using paid

/-- The two physical ends of a recorded chart can be charged in
one action. The time window makes their straddling plaquettes
disjoint, so either exchange preserves the other end's action. -/
theorem held_framed_mask_action_fixed_by_separated_end
    (β : ℝ) (H E F : Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n)
    (fH : Disjoint F H) (ff : ∀ e : Tile a n, (0,e) ∉ F)
    (apart : ∀ x ∈ E, ∀ y ∈ F, x.1.val+1 < y.1.val ∨ y.1.val+1 < x.1.val)
    (z : PairedHistory N a n) :
    heldFramedMaskAction β H U E (exchangeHeldFramedLinks H U F z) =
      heldFramedMaskAction β H U E z := by
  classical
  let u := U ((joinStationaryShell H).symm z).1
  let p := repaintPairedHistory u⁻¹ z
  let y := exchangeHeldFramedLinks H U F z
  have cut : Disjoint (pinnedCutInteractions E) (pinnedCutInteractions F) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,⟨x,hx,hE⟩,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,⟨v,hv,hF⟩,_⟩ := Finset.mem_filter.mp hj
    rcases apart x hE v hF with h|h
    · exact (not_le_of_gt h) (pinned_interaction_time_le_succ hv hx)
    · exact (not_le_of_gt h) (pinned_interaction_time_le_succ hx hv)
  have safe : Disjoint F (pinnedDisagreement N p.1) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,e⟩ hF hp
    have pin : t = 0 := ((Finset.mem_filter.mp hp).2).1
    exact ff e (pin ▸ hF)
  have shape : repaintPairedHistory u⁻¹ y = (p.1,exchangePinnedHistory F p.2) :=
    exchange_held_framed_links_in_frame H U F fH z
  change heldFramedMaskAction β H U E y = _
  unfold heldFramedMaskAction
  rw [show U ((joinStationaryShell H).symm y).1 = u from exchange_held_framed_links_frame H U F z,shape]
  exact pinned_contour_log_action_other_exchange β p.1 p.2 E F safe cut

set_option maxHeartbeats 900000 in
open PisotSpec.Subst in
/-- Apply the common Pisot rail to both ends of the original Wilson
chart. Their complete signed charges have one undivided budget,
even though the active interactions can extend outside the chart. -/
theorem pisot_refined_chart_paired_end_action
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          ∀ L R : Finset (PinnedLink N a n), L ⊆ Chart \ F.frameSupport →
            R ⊆ Chart \ F.frameSupport →
            (∀ x ∈ L, ∀ y ∈ R, x.1.val+1 < y.1.val) →
            ∀ {β : ℝ}, 1 ≤ β →
              let A := heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              (∀ z, A (L ∆ R) z = A L z+A R z) ∧
                (∫ z,|A L z+A R z| ∂μ) ≤ ε*lambda^m := by
  intro ε ε0
  obtain ⟨depth,placed⟩ := pisot_refined_chart_sparse_undivided_action sigma pisot irreducible lengths a E
    ε ε0
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨t,limit,native⟩ := placed m hm
  refine ⟨t,limit,fun n N hn large recorded => ?_⟩
  intro Chart
  obtain ⟨B,F,ports,budget⟩ := native n N hn large recorded
  refine ⟨B,F,fun L R left right sep β hβ => ?_⟩
  intro A μ
  let H := F.frameSupport
  let U := F.onFrameSupport.frame
  have outside (S : Finset (PinnedLink N a n)) (h : S ⊆ Chart \ H) : Disjoint S H :=
    Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp (h hv)).2
  have noParent (S : Finset (PinnedLink N a n)) (h : S ⊆ Chart \ H) (e : Tile a n) :
      (0,e) ∉ S := fun he => Nat.lt_irrefl _ (ports _ (Finset.mem_sdiff.mp (h he)).1).1
  have parity : L ∆ R ⊆ Chart \ H := Finset.symmDiff_subset_union.trans (Finset.union_subset left right)
  have compose (z : PairedHistory N a n) : A (L ∆ R) z = A L z+A R z := by
    calc
      A (L ∆ R) z = A L (exchangeHeldFramedLinks H U R z)+A R z :=
        held_framed_mask_action_symmDiff (zero_le_one.trans hβ) H L R U
          (outside L left) (outside R right) (noParent L left) (noParent R right) z
      _ = A L z+A R z := congrArg (· + A R z)
        (held_framed_mask_action_fixed_by_separated_end β H L R U (outside R right)
          (noParent R right) (fun x hx y hy => Or.inl (sep x hx y hy)) z)
  refine ⟨compose,?_⟩
  simp_rw [← compose]
  exact budget (L ∆ R) (parity.trans Finset.sdiff_subset) (outside _ parity) hβ

set_option maxHeartbeats 1400000 in
open PisotSpec.Subst in
/-- Recut the native sweep along a complete refined Pisot chart.
Each new address lies in the next native layer and is charged once.
On the common part of each original cut the total change of the
undivided Wilson action is sub-Perron. -/
theorem pisot_refined_chart_native_recut_cost
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          ∀ (seed : Finset (PinnedLink N a n)) (M : ℕ),
            (∀ e : Tile a n, (0,e) ∉ pinnedContourLayers seed M) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              let H := F.frameSupport
              let A := heldFramedMaskAction β H F.onFrameSupport.frame
              let L k := nativeFreeLayerCut H seed k
              let R k := (pinnedContourLayers seed k ∪ (pinnedContourLayers seed (k+1) ∩ Chart)) \ H
              (∑ k ∈ Finset.range M, ∫ z,min 1 (Real.exp (-A (L k) z))*
                |A (R k) z-A (L k) z| ∂μ) ≤ ε*lambda^m := by
  classical
  intro ε ε0
  obtain ⟨depth,placed⟩ := pisot_refined_chart_sparse_disjoint_action sigma pisot irreducible lengths a E ε ε0
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨t,limit,native⟩ := placed m hm
  refine ⟨t,limit,fun n N hn large recorded => ?_⟩
  intro Chart
  obtain ⟨B,F,_,pay⟩ := native n N hn large recorded
  refine ⟨B,F,?_⟩
  intro seed M safe β hβ μ H A L R
  let U := F.onFrameSupport.frame
  let Δ k := L k ∆ R k
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability (zero_le_one.trans hβ) N
  have included (k) : L k ⊆ R k := by
    intro e he
    obtain ⟨hm,hh⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hm,hh⟩
  have region (k) (e) (he : e ∈ Δ k) :
      e ∈ Chart ∧ e ∈ pinnedContourLayers seed (k+1) ∧ e ∉ pinnedContourLayers seed k ∧ e ∉ H := by
    have pair := (Finset.mem_symmDiff.mp he).resolve_left (fun h => h.2 (included k h.1))
    obtain ⟨side,off⟩ := Finset.mem_sdiff.mp pair.1
    have notBefore : e ∉ pinnedContourLayers seed k := fun h => pair.2 (Finset.mem_sdiff.mpr ⟨h,off⟩)
    obtain ⟨hi,hc⟩ := Finset.mem_inter.mp ((Finset.mem_union.mp side).resolve_left notBefore)
    exact ⟨hc,hi,notBefore,off⟩
  have apart (j k : ℕ) (ne : j ≠ k) : Disjoint (Δ j) (Δ k) := by
    have ordered (v w : ℕ) (h : v < w) : Disjoint (Δ v) (Δ w) := by
      apply Finset.disjoint_left.mpr
      intro e hv hw
      exact (region w e hw).2.2.1
        (pinned_contour_layers_mono seed (Nat.succ_le_of_lt h) (region v e hv).2.1)
    rcases lt_or_gt_of_ne ne with h|h
    · exact ordered j k h
    · exact (ordered k j h).symm
  have budget := pay Δ M (fun k _ e he => (region k e he).1)
    (fun k _ => Finset.disjoint_left.mpr fun e he => (region k e he).2.2.2)
    (fun j _ k _ => apart j k) hβ
  refine (Finset.sum_le_sum ?_).trans budget
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have lp : ∀ e : Tile a n, (0,e) ∉ L k := fun e h =>
    safe e (pinned_contour_layers_mono seed hk'.le (Finset.mem_sdiff.mp h).1)
  have rp : ∀ e : Tile a n, (0,e) ∉ R k := fun e h => by
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h).1 with old|new
    · exact safe e (pinned_contour_layers_mono seed hk'.le old)
    · exact safe e (pinned_contour_layers_mono seed (Nat.succ_le_of_lt hk') (Finset.mem_inter.mp new).1)
  have lH : Disjoint (L k) H := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have rH : Disjoint (R k) H := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  let p (z : PairedHistory N a n) := min 1 (Real.exp (-A (L k) z))
  have Um := F.onFrameSupport.continuous_frame.measurable
  have core := held_framed_action_edit_on_common_part (zero_le_one.trans hβ)
    H (L k) (R k) U Um lH rH lp rp
  change (∫ z,p z*|A (R k) z-A (L k) z| ∂μ) = ∫ z,p z*|A (Δ k) z| ∂μ at core
  change (∫ z,p z*|A (R k) z-A (L k) z| ∂μ) ≤ ∫ z,|A (Δ k) z| ∂μ
  rw [core]
  have Ap := (held_framed_mask_action_bm (zero_le_one.trans hβ) H U Um (L k)).1
  have pb : BM p := ⟨measurable_const.min Ap.neg.exp,1,fun z => by
    rw [abs_of_nonneg (le_min zero_le_one (Real.exp_nonneg _))]
    exact min_le_left _ _⟩
  have adb := held_framed_mask_action_bm (zero_le_one.trans hβ) H U Um (Δ k)
  obtain ⟨C,cap⟩ := adb.2
  have absb : BM (fun z => |A (Δ k) z|) :=
    ⟨adb.1.abs,C,fun z => by simpa only [abs_abs] using cap z⟩
  exact integral_mono (pb.mul absb).int absb.int fun z =>
    mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)

/-- Recut the actual complete exchanges using the refined chart.
Both exchanges use the same exterior convention and the same
recorded frame. The change of their full likelihood on the old
common part has the original sub-Perron budget. -/
theorem pisot_refined_complete_exterior_recut_cost
    (sigma : PisotSpec.Subst 4) {lambda : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly lambda)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec lambda ell) (a : Axis) (E : Finset (Edge Cover)) :
    ∀ ε : ℝ, 0 < ε → ∃ depth, ∀ m ≥ depth,
      ∃ (t : Cover) (limit : ℕ), ∀ (n : Side) (N : ℕ),
        2 ≤ n.val → limit ≤ N → N < n.val →
        let Chart := nativeRailAddresses a n N t (pisotRefinedCoverEdges sigma m E)
        ∃ (B : Finset (PinnedLink N a n)) (F : HeldShellForest B),
          ∀ (seed : Finset (PinnedLink N a n)) (M : ℕ),
            (∀ e : Tile a n, (0,e) ∉ pinnedContourLayers seed M) →
            ∀ {β : ℝ}, 1 ≤ β →
              let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
              let H := F.frameSupport
              let U := F.onFrameSupport.frame
              let L k := nativeFreeLayerCut H seed k
              let R k := (pinnedContourLayers seed k ∪ (pinnedContourLayers seed (k+1) ∩ Chart)) \ H
              let complete (S : Finset (PinnedLink N a n)) := selectedShellLogAction β (H ∪ S)
                (extendHeldShellFrame Finset.subset_union_left U)
              (∑ k ∈ Finset.range M, ∫ z,min 1 (Real.exp (-complete (L k) z))*
                |complete (R k) z-complete (L k) z| ∂μ) ≤ ε*lambda^m := by
  intro ε ε0
  obtain ⟨depth,place⟩ := pisot_refined_chart_native_recut_cost sigma pisot irreducible lengths a E ε ε0
  refine ⟨depth,fun m hm => ?_⟩
  obtain ⟨t,limit,atScale⟩ := place m hm
  refine ⟨t,limit,fun n N hn large inside => ?_⟩
  intro Chart
  obtain ⟨B,F,pay⟩ := atScale n N hn large inside
  refine ⟨B,F,fun seed M safe β hβ => ?_⟩
  intro μ H U L R complete
  have hold (z : PairedHistory N a n) (v) (hv : v ∈ H) := F.frameSupport_agrees z v hv
  have old (k) (z) := selected_shell_completion_action β H (L k) U hold z
  have new (k) (z) := selected_shell_completion_action β H (R k) U hold z
  change (∑ k ∈ Finset.range M,
    ∫ z,min 1 (Real.exp (-selectedShellLogAction β (H ∪ L k)
      (extendHeldShellFrame Finset.subset_union_left U) z))*
      |selectedShellLogAction β (H ∪ R k) (extendHeldShellFrame Finset.subset_union_left U) z-
       selectedShellLogAction β (H ∪ L k) (extendHeldShellFrame Finset.subset_union_left U) z| ∂μ) ≤ _
  simp_rw [old,new]
  exact pay seed M safe hβ

set_option maxHeartbeats 1050000 in
/-- Complete the common reference frame at one recorded slice
before the sweep. Every native and repaired exchange mask stays
the same, and every original tube edit retains its thermal
charge. -/
theorem complete_native_repair_frame_before_sweep
    (hn : 2 ≤ n.val) (inside : N < n.val)
    {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (root : Row a n) (roots : ∀ e ∈ R, F.rootVertex e.2.1 = root ∧
      F.rootVertex (forward a e.2.1 e.2.2) = root)
    (base : F.rootVertex root = root)
    (j : Fin N) (B : Finset (PinnedLink N a n)) (C : ℕ → Finset (PinnedLink N a n))
    (M : ℕ) (earlier : ∀ v ∈ B, j.succ.val+M < v.1.val)
    (high : ∀ k < M, C k ⊆ pinnedContourLayers B (k+1)) :
    let S := pinnedSliceContour j.succ (Finset.univ : Finset (Tile a n))
    ∃ F' : HeldShellForest (R∪S),
      F.frameSupport ⊆ F'.frameSupport ∧
      (∀ r, F'.onFrameSupport.rootVertex r = root) ∧
      (∀ k < M, nativeFreeLayerCut F'.frameSupport B k = nativeFreeLayerCut F.frameSupport B k ∧
        C k \ F'.frameSupport = C k \ F.frameSupport) ∧
      ∀ (E : Finset (PinnedLink N a n)) (e : PinnedLink N a n), e ∈ R →
        ∀ z : PairedHistory N a n,
          framedMaskChord F'.frameSupport E F'.onFrameSupport.frame e z =
            framedMaskChord F.frameSupport E F.onFrameSupport.frame e z := by
  intro S
  obtain ⟨F',kept,_,same,edit,paid⟩ := F.complete_frame_retains_edit_charge hn inside root roots base j
  have disj : Disjoint (pinnedContourLayers B M) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨v,hv,_,latest⟩ := pinned_contour_layers_time_witness B M x hx
    have place := (mem_pinned_slice_contour _ _ _ _).mp hs
    have time := earlier v hv
    rw [place.1] at latest
    omega
  refine ⟨F',kept,same,?_,paid⟩
  intro k hk
  exact ⟨edit _ (disj.mono_left (pinned_contour_layers_mono B hk.le)),
    edit _ (disj.mono_left ((high k hk).trans (pinned_contour_layers_mono B (Nat.succ_le_of_lt hk))))⟩

/-- After completing the frame, arbitrary spatial repainting of
the second sheet acts on the reference only through the gauge
value at the common root. -/
theorem held_framed_action_repaint_reduces_to_root
    {H : Finset (PinnedLink N a n)} (F : HeldShellForest H)
    (root : Row a n) (common : ∀ x, F.rootVertex x = root)
    (u : Thread SUtwo a n) (z : PairedHistory N a n) (R : Finset (PinnedLink N a n)) (β : ℝ) :
    heldFramedMaskAction β H F.frame R (repaintPairedHistory u z) =
      heldFramedMaskAction β H F.frame R (repaintPairedHistory (fun _ => u root) z) := by
  let const : Thread SUtwo a n := fun _ => u root
  let fixed : Thread SUtwo a n := u * const⁻¹
  have split : repaintPairedHistory fixed (repaintPairedHistory const z) = repaintPairedHistory u z := by
    have mul : fixed*const = u := inv_mul_cancel_right u const
    apply Prod.ext
    · simp [repaintPairedHistory,pinnedStripRepaintPair,repaint_split,mul]
    · funext j
      simp [repaintPairedHistory,pinnedStripRepaint,pinnedStripRepaintPair,repaint_split,mul]
  have fixedRoot : fixed root = 1 := mul_inv_cancel _
  have central (g : SUtwo.El) : Commute (fixed root) g := by
    rw [fixedRoot]
    exact Commute.one_left g
  rw [← split]
  exact held_framed_action_invariant_under_root_central_repaint F root common fixed central
    (repaintPairedHistory const z) R β

set_option maxHeartbeats 1150000 in
/-- The paid single collar contracts covariance with the whole
recorded future. The future observable can read all appended slices
jointly, and the bound is independent of their number. -/
theorem wilson_single_stencil_future_covariance_le
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (f : Leaf SUtwo a n → ℝ) (fb : BM f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ v X, f (repaint a X v) = f X)
    (M : ℕ) (g : (Fin M → Leaf SUtwo a n) → ℝ) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg) :
    let law := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := law.map pairedHistoryFirst
    let F (z : Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)) := f (z.2 (anchor.castAdd M))
    let G (z : Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)) := g (fun i => z.2 (i.natAdd N))
    |(∫ z,F z*G z ∂single)-(∫ z,F z ∂single)*(∫ z,G z ∂single)| ≤
      (Df*Dg)/2*(1-Real.exp (-stencilEndThermalBound a S.card w)) := by
  classical
  intro law single F G
  let E : Finset (PinnedLink (N+M) a n) := pinnedStencilStrip S s (s+w)
  let j := anchor.castAdd M
  let hβ0 := zero_le_one.trans hβ
  obtain ⟨U,Um,_,paid,orient⟩ :=
    wilson_single_stencil_common_carries_full_future hn hβ S padded buffer short anchor left right f
      localRead invariant M
  have parent (e : Tile a n) : (0,e) ∉ E := fun h =>
    Nat.not_lt_zero _ (mem_pinned_stencil_strip.mp h).1.1
  let read (z : PairedHistory (N+M) a n) :=
    (F (pairedHistoryFirst z)-F (pairedHistorySecond z))*
      (G (pairedHistoryFirst z)-G (pairedHistorySecond z))
  have goodF : BM F := Replica.bm_comp fb ((measurable_pi_apply j).comp measurable_snd)
  have goodG : BM G := Replica.bm_comp gb (measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (i.natAdd N)).comp measurable_snd)
  have rb : BM read :=
    ((Replica.bm_comp goodF measurable_paired_history_first).sub
      (Replica.bm_comp goodF measurable_paired_history_second)).mul
      ((Replica.bm_comp goodG measurable_paired_history_first).sub
        (Replica.bm_comp goodG measurable_paired_history_second))
  have cap (z) : |read z| ≤ Df*Dg := by
    unfold read
    rw [abs_mul]
    exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0
  have odd (z : PairedHistory (N+M) a n) :
      read (exchangeSelectedFramedEnds E U z) = -read z := by
    let y := exchangeSelectedFramedEnds E U z
    obtain ⟨past,future⟩ := orient z
    have f₁ : F (pairedHistoryFirst y) = F (pairedHistorySecond z) := congrArg Prod.fst past
    have f₂ : F (pairedHistorySecond y) = F (pairedHistoryFirst z) := congrArg Prod.snd past
    have g₁ : G (pairedHistoryFirst y) = G (pairedHistoryFirst z) :=
      congrArg g (funext fun i => congrArg Prod.fst (future i))
    have g₂ : G (pairedHistorySecond y) = G (pairedHistorySecond z) :=
      congrArg g (funext fun i => congrArg Prod.snd (future i))
    change read y = -read z
    unfold read
    rw [f₁,f₂,g₁,g₂]
    ring
  have decay := native_framed_ends_odd_integral_le_unmatched hβ0 E U Um parent read rb cap odd
  have eq := wilson_stationary_pair_single_history_covariance hβ0 F G goodF goodG
  change (∫ z,read z ∂law) = _ at eq
  change |∫ z,read z ∂law| ≤ Df*Dg*(1-(nativeFramedEndsCommon β E U).real Set.univ) at decay
  rw [eq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at decay
  have Dg0 : 0 ≤ Dg := (abs_nonneg _).trans (gosc (fun _ => 1) (fun _ => 1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left paid 1)
    (div_nonneg (mul_nonneg Df0 Dg0) (by norm_num)))
  linarith only [decay]


private theorem wilson_pair_history_mark_mass {β : ℝ} (hβ : 0 ≤ β)
    (I J : Set (Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)))
    (Im : MeasurableSet I) (Jm : MeasurableSet J) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let single := μ.map pairedHistoryFirst
    μ.real (pairedHistoryFirst ⁻¹' I ∩ pairedHistorySecond ⁻¹' J) =
      single.real I*single.real J := by
  intro μ single
  let X := Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)
  let P (K : Set X) := K.indicator (fun _ => (1:ℝ))
  have bm (K : Set X) (Km : MeasurableSet K) : BM (P K) := ⟨measurable_const.indicator Km,1,
    fun z => by by_cases h : z ∈ K <;> simp [P,h]⟩
  let B := pairedHistoryFirst ⁻¹' I ∩ pairedHistorySecond ⁻¹' J
  have Bm : MeasurableSet B :=
    (measurable_paired_history_first Im).inter (measurable_paired_history_second Jm)
  have prod (z : PairedHistory N a n) :
      P I (pairedHistoryFirst z)*P J (pairedHistorySecond z) = B.indicator (fun _ => (1:ℝ)) z := by
    by_cases h : pairedHistoryFirst z ∈ I <;> by_cases j : pairedHistorySecond z ∈ J <;>
      simp [P,B,h,j]
  have two K (Km : MeasurableSet K) : (∫ z,P K (pairedHistoryFirst z) ∂μ) = single.real K := by
    rw [← integral_map measurable_paired_history_first.aemeasurable (bm K Km).1.aestronglyMeasurable]
    change (∫ z,K.indicator (fun _ => (1:ℝ)) z ∂single) = _
    rw [integral_indicator Km,integral_const,measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter,smul_eq_mul,mul_one]
  have mass := wilson_stationary_pair_history_product_mean hβ (P I) (P J) (bm I Im) (bm J Jm)
  simp_rw [prod] at mass
  change (∫ z,B.indicator (fun _ => (1:ℝ)) z ∂μ) = _ at mass
  rw [integral_indicator Bm,integral_const,measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter,smul_eq_mul,mul_one,two I Im,two J Jm] at mass
  exact mass

private theorem wilson_pair_history_restrict_first {β : ℝ} (hβ : 0 ≤ β)
    (I J : Set (Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)))
    (Im : MeasurableSet I) (Jm : MeasurableSet J) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let single := μ.map pairedHistoryFirst
    (μ.restrict (pairedHistoryFirst ⁻¹' I ∩ pairedHistorySecond ⁻¹' J)).map pairedHistoryFirst =
      single J • single.restrict I := by
  intro μ single
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let _ : IsFiniteMeasure single := Measure.isFiniteMeasure_map μ pairedHistoryFirst
  ext C Cm
  rw [Measure.map_apply measurable_paired_history_first Cm,
    Measure.restrict_apply (measurable_paired_history_first Cm),Measure.smul_apply,
    Measure.restrict_apply Cm,smul_eq_mul]
  have sets : pairedHistoryFirst ⁻¹' C ∩ (pairedHistoryFirst ⁻¹' I ∩ pairedHistorySecond ⁻¹' J) =
      pairedHistoryFirst ⁻¹' (C ∩ I) ∩ pairedHistorySecond ⁻¹' J := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_preimage]
    tauto
  rw [sets]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ne_of_lt (ENNReal.mul_lt_top (measure_lt_top single _) (measure_lt_top single _)))).mp
  rw [ENNReal.toReal_mul,mul_comm]
  exact wilson_pair_history_mark_mass hβ (C ∩ I) J (Cm.inter Im) Jm

set_option maxHeartbeats 1200000 in
/-- The paid collar gives a common measure between the actual
future laws of two opposite positive-mass source branches.
The original single-sheet marginal supplies both branch masses. -/
theorem wilson_single_stencil_common_future_of_opposite_labels
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (f : Leaf SUtwo a n → ℝ) (fm : Measurable f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ v X, f (repaint a X v) = f X)
    (M : ℕ) (labels : Set ℝ) (marked : MeasurableSet labels) :
    let X := Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := μ.map pairedHistoryFirst
    let A : Set X := {z | f (z.2 (anchor.castAdd M)) ∈ labels}
    let p := single.real A
    let q := single.real Aᶜ
    let suffix (z : X) (i : Fin M) := z.2 (i.natAdd N)
    0 < p → 0 < q →
    ∃ common : Measure (Fin M → Leaf SUtwo a n),
      common ≤ single Aᶜ • (single.restrict A).map suffix ∧
      common ≤ single A • (single.restrict Aᶜ).map suffix ∧
      (p*q)*Real.exp (-(stencilEndThermalBound a S.card w/(p*q))) ≤ common.real Set.univ := by
  classical
  intro X μ single A p q suffix p0 q0
  let h0 := zero_le_one.trans hβ
  let I := pairedHistoryFirst ⁻¹' A ∩ pairedHistorySecond ⁻¹' Aᶜ
  let J := pairedHistoryFirst ⁻¹' Aᶜ ∩ pairedHistorySecond ⁻¹' A
  let read := suffix ∘ (pairedHistoryFirst (N := N+M) (a := a) (n := n))
  let E : Finset (PinnedLink (N+M) a n) := pinnedStencilStrip S s (s+w)
  have Am : MeasurableSet A := (fm.comp ((measurable_pi_apply (anchor.castAdd M)).comp measurable_snd)) marked
  have Im : MeasurableSet I := (measurable_paired_history_first Am).inter (measurable_paired_history_second Am.compl)
  have Jm : MeasurableSet J := (measurable_paired_history_first Am.compl).inter (measurable_paired_history_second Am)
  have sm : Measurable suffix :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply (i.natAdd N)).comp measurable_snd
  obtain ⟨U,Um,budget,_,orient⟩ := wilson_single_stencil_common_carries_full_future hn hβ S padded buffer short
    anchor left right f localRead invariant M
  have guard (e : Tile a n) : (0,e) ∉ E := fun h => Nat.not_lt_zero _ (mem_pinned_stencil_strip.mp h).1.1
  let T := exchangeSelectedFramedEnds E U
  have opposite : T ⁻¹' J = I := by
    ext z
    have eq := (orient z).1
    change (f ((T z).2 (anchor.castAdd M)).1 ∉ labels ∧
      f ((T z).2 (anchor.castAdd M)).2 ∈ labels) ↔
      f (z.2 (anchor.castAdd M)).1 ∈ labels ∧ f (z.2 (anchor.castAdd M)).2 ∉ labels
    have first := congrArg Prod.fst eq
    have second := congrArg Prod.snd eq
    dsimp only at first second
    rw [first,second,and_comm]
  have held (z) : read (T z) = read z := funext fun i => congrArg Prod.fst ((orient z).2 i)
  have mass : μ.real I = p*q := wilson_pair_history_mark_mass h0 A Aᶜ Am Am.compl
  obtain ⟨ν,hI,hJ,floor⟩ := native_framed_ends_common_on_opposite_source_marks h0 E U Um guard I J Im Jm
    opposite read (sm.comp measurable_paired_history_first) held (mul_pos p0 q0) mass.ge budget
  have first := wilson_pair_history_restrict_first h0 A Aᶜ Am Am.compl
  have second := wilson_pair_history_restrict_first h0 Aᶜ A Am.compl Am
  change (μ.restrict I).map pairedHistoryFirst = single Aᶜ • single.restrict A at first
  change (μ.restrict J).map pairedHistoryFirst = single A • single.restrict Aᶜ at second
  change ν ≤ (μ.restrict I).map read at hI
  change ν ≤ (μ.restrict J).map read at hJ
  rw [show read = suffix ∘ pairedHistoryFirst from rfl,
    ← Measure.map_map sm measurable_paired_history_first,first,Measure.map_smul] at hI
  rw [show read = suffix ∘ pairedHistoryFirst from rfl,
    ← Measure.map_map sm measurable_paired_history_first,second,Measure.map_smul] at hJ
  exact ⟨ν,hI,hJ,floor⟩

set_option maxHeartbeats 850000 in
/-- Normalizing each source branch gives a cutoff-uniform common
fraction for two positive-mass labels of one fixed native stencil.
Its payment survives every additional future draw. -/
theorem wilson_single_stencil_conditional_future_overlap
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (f : Leaf SUtwo a n → ℝ) (fm : Measurable f)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (invariant : ∀ v X, f (repaint a X v) = f X)
    (M : ℕ) (labels : Set ℝ) (marked : MeasurableSet labels) :
    let X := Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := μ.map pairedHistoryFirst
    let A : Set X := {z | f (z.2 (anchor.castAdd M)) ∈ labels}
    let p := single.real A
    let q := single.real Aᶜ
    let suffix (z : X) (i : Fin M) := z.2 (i.natAdd N)
    0 < p → 0 < q →
    ∃ common : Measure (Fin M → Leaf SUtwo a n),
      common ≤ (single A)⁻¹ • (single.restrict A).map suffix ∧
      common ≤ (single Aᶜ)⁻¹ • (single.restrict Aᶜ).map suffix ∧
      Real.exp (-(stencilEndThermalBound a S.card w/(p*q))) ≤ common.real Set.univ := by
  intro X μ single A p q suffix p0 q0
  obtain ⟨ν,hleft,hright,floor⟩ := wilson_single_stencil_common_future_of_opposite_labels hn hβ
    S padded buffer short anchor left right f fm localRead invariant M labels marked p0 q0
  let P := single A
  let Q := single Aᶜ
  let r := P*Q
  have P0 : P ≠ 0 := (ENNReal.toReal_pos_iff.mp p0).1.ne'
  have Q0 : Q ≠ 0 := (ENNReal.toReal_pos_iff.mp q0).1.ne'
  have Pt : P ≠ ∞ := (ENNReal.toReal_pos_iff.mp p0).2.ne
  have Qt : Q ≠ ∞ := (ENNReal.toReal_pos_iff.mp q0).2.ne
  have inverse : r⁻¹ = P⁻¹*Q⁻¹ := ENNReal.mul_inv (Or.inl P0) (Or.inl Pt)
  have leftScalar : r⁻¹*Q = P⁻¹ := by
    rw [inverse,mul_assoc,ENNReal.inv_mul_cancel Q0 Qt,mul_one]
  have rightScalar : r⁻¹*P = Q⁻¹ := by
    rw [inverse,mul_comm P⁻¹ Q⁻¹,mul_assoc,ENNReal.inv_mul_cancel P0 Pt,mul_one]
  have scale {α β : Measure (Fin M → Leaf SUtwo a n)} (h : α ≤ β) : r⁻¹ • α ≤ r⁻¹ • β := by
    intro E
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h E) zero_le
  refine ⟨r⁻¹ • ν,?_,?_,?_⟩
  · exact (scale hleft).trans_eq (by
      change (r⁻¹ • (Q • (single.restrict A).map suffix)) = _
      rw [smul_smul,leftScalar])
  · exact (scale hright).trans_eq (by
      change (r⁻¹ • (P • (single.restrict Aᶜ).map suffix)) = _
      rw [smul_smul,rightScalar])
  · rw [Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
    have value : r.toReal = p*q := ENNReal.toReal_mul
    rw [value,inv_mul_eq_div]
    exact (le_div_iff₀ (mul_pos p0 q0)).mpr (by
      change _ ≤ ν.real Set.univ
      rwa [mul_comm])


set_option maxHeartbeats 1150000 in
private theorem wilson_pair_history_weighted_first {β : ℝ} (hβ : 0 ≤ β)
    (f g : (Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) → ℝ)
    (fb : BM f) (gb : BM g) (f0 : ∀ z, 0 ≤ f z) (g0 : ∀ z, 0 ≤ g z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let single := μ.map pairedHistoryFirst
    let W (z : PairedHistory N a n) := f (pairedHistoryFirst z)*g (pairedHistorySecond z)
    (μ.withDensity (fun z => ENNReal.ofReal (W z))).map pairedHistoryFirst =
      ENNReal.ofReal (∫ z, g z ∂single) • single.withDensity (fun z => ENNReal.ofReal (f z)) := by
  intro μ single W
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let _ : IsProbabilityMeasure single := Measure.isProbabilityMeasure_map
    measurable_paired_history_first.aemeasurable
  have Wb : BM W := (Replica.bm_comp fb measurable_paired_history_first).mul
    (Replica.bm_comp gb measurable_paired_history_second)
  have W0 (z) : 0 ≤ W z := mul_nonneg (f0 _) (g0 _)
  ext C Cm
  rw [Measure.map_apply measurable_paired_history_first Cm,
    withDensity_apply _ (measurable_paired_history_first Cm),Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ Cm,
    ← ofReal_integral_eq_lintegral_ofReal Wb.int.restrict (Eventually.of_forall W0),
    ← ofReal_integral_eq_lintegral_ofReal fb.int.restrict (Eventually.of_forall f0),
    ← ENNReal.ofReal_mul (integral_nonneg g0)]
  let P := C.indicator f
  have pb : BM P := by
    obtain ⟨D,hD⟩ := fb.2
    refine ⟨fb.1.indicator Cm,max 0 D,?_⟩
    intro z
    change |C.indicator f z| ≤ max 0 D
    by_cases h : z ∈ C
    · rw [Set.indicator_of_mem h]
      exact (hD z).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem h,abs_zero]
      exact le_max_left _ _
  have prod (z : PairedHistory N a n) :
      P (pairedHistoryFirst z)*g (pairedHistorySecond z) =
        (pairedHistoryFirst ⁻¹' C).indicator W z := by
    by_cases h : pairedHistoryFirst z ∈ C <;> simp [P,W,h]
  have mass := wilson_stationary_pair_history_product_mean hβ P g pb gb
  simp_rw [prod] at mass
  change (∫ z,(pairedHistoryFirst ⁻¹' C).indicator W z ∂μ) =
    (∫ z,P (pairedHistoryFirst z) ∂μ)*(∫ z,g (pairedHistoryFirst z) ∂μ) at mass
  rw [integral_indicator (measurable_paired_history_first Cm),
    ← integral_map measurable_paired_history_first.aemeasurable pb.1.aestronglyMeasurable,
    ← integral_map measurable_paired_history_first.aemeasurable gb.1.aestronglyMeasurable] at mass
  change _ = (∫ z,C.indicator f z ∂single)*(∫ z,g z ∂single) at mass
  rw [integral_indicator Cm,mul_comm] at mass
  rw [mass]

set_option maxHeartbeats 1450000 in
/-- The shared future child carries the actual residual densities,
including fractional retained weights. Two weights of the same
gauge-invariant stencil are exchanged by one physical end frame. -/
theorem wilson_single_stencil_weighted_future_common
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (flocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (glocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → g X = g Y)
    (finv : ∀ v X, f (repaint a X v) = f X)
    (ginv : ∀ v X, g (repaint a X v) = g X)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x)
    (f1 : ∀ x, f x ≤ 1) (g1 : ∀ x, g x ≤ 1) (M : ℕ) :
    let X := Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := μ.map pairedHistoryFirst
    let F (z : X) := f (z.2 (anchor.castAdd M))
    let G (z : X) := g (z.2 (anchor.castAdd M))
    let p := ∫ z,F z ∂single
    let q := ∫ z,G z ∂single
    let suffix (z : X) (i : Fin M) := z.2 (i.natAdd N)
    0 < p → 0 < q →
    ∃ common : Measure (Fin M → Leaf SUtwo a n),
      common ≤ ENNReal.ofReal q • (single.withDensity (fun z => ENNReal.ofReal (F z))).map suffix ∧
      common ≤ ENNReal.ofReal p • (single.withDensity (fun z => ENNReal.ofReal (G z))).map suffix ∧
      (p*q)*Real.exp (-(stencilEndThermalBound a S.card w/(p*q))) ≤ common.real Set.univ := by
  intro X μ single F G p q suffix p0 q0
  let h0 := zero_le_one.trans hβ
  let read := suffix ∘ (pairedHistoryFirst (N := N+M) (a := a) (n := n))
  let E : Finset (PinnedLink (N+M) a n) := pinnedStencilStrip S s (s+w)
  let j := anchor.castAdd M
  let W (z : PairedHistory (N+M) a n) := F (pairedHistoryFirst z)*G (pairedHistorySecond z)
  let V (z : PairedHistory (N+M) a n) := G (pairedHistoryFirst z)*F (pairedHistorySecond z)
  have FB : BM F := Replica.bm_comp fb ((measurable_pi_apply j).comp measurable_snd)
  have GB : BM G := Replica.bm_comp gb ((measurable_pi_apply j).comp measurable_snd)
  have sm : Measurable suffix :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply (i.natAdd N)).comp measurable_snd
  obtain ⟨U,Um,budget,_,orient⟩ := wilson_single_stencil_common_carries_every_read hn hβ S padded buffer short
    anchor left right M
  have guard (e : Tile a n) : (0,e) ∉ E := fun h => Nat.not_lt_zero _ (mem_pinned_stencil_strip.mp h).1.1
  let T := exchangeSelectedFramedEnds E U
  have opposite (z : PairedHistory (N+M) a n) : V (T z) = W z := by
    have first : G (pairedHistoryFirst (T z)) = G (pairedHistorySecond z) :=
      congrArg Prod.fst ((orient z).1 g glocal ginv)
    have second : F (pairedHistorySecond (T z)) = F (pairedHistoryFirst z) :=
      congrArg Prod.snd ((orient z).1 f flocal finv)
    unfold V W
    rw [first,second,mul_comm]
  have held (z) : read (T z) = read z := funext fun i => congrArg Prod.fst ((orient z).2 i)
  have mass : (∫ z,min (W z) (V (T z)) ∂μ) = p*q := by
    simp_rw [opposite,min_self]
    have eq := wilson_stationary_pair_history_product_mean h0 F G FB GB
    change (∫ z,W z ∂μ) =
      (∫ z,F (pairedHistoryFirst z) ∂μ)*(∫ z,G (pairedHistoryFirst z) ∂μ) at eq
    rw [← integral_map measurable_paired_history_first.aemeasurable FB.1.aestronglyMeasurable,
      ← integral_map measurable_paired_history_first.aemeasurable GB.1.aestronglyMeasurable] at eq
    exact eq
  have Wm : Measurable W :=
    (FB.1.comp measurable_paired_history_first).mul (GB.1.comp measurable_paired_history_second)
  have Vm : Measurable V :=
    (GB.1.comp measurable_paired_history_first).mul (FB.1.comp measurable_paired_history_second)
  obtain ⟨ν,hI,hJ,floor⟩ := native_framed_ends_common_of_source_weights h0 E U Um guard W V Wm Vm
    (fun z => mul_nonneg (f0 _) (g0 _)) (fun z => mul_nonneg (g0 _) (f0 _))
    (fun z => (mul_le_of_le_one_right (f0 _) (g1 _)).trans (f1 _))
    read (sm.comp measurable_paired_history_first) held (mul_pos p0 q0) mass.ge budget
  have first : (μ.withDensity (fun z => ENNReal.ofReal (W z))).map pairedHistoryFirst =
      ENNReal.ofReal q • single.withDensity (fun z => ENNReal.ofReal (F z)) :=
    wilson_pair_history_weighted_first h0 F G FB GB (fun _ => f0 _) (fun _ => g0 _)
  have second : (μ.withDensity (fun z => ENNReal.ofReal (V z))).map pairedHistoryFirst =
      ENNReal.ofReal p • single.withDensity (fun z => ENNReal.ofReal (G z)) :=
    wilson_pair_history_weighted_first h0 G F GB FB (fun _ => g0 _) (fun _ => f0 _)
  rw [show read = suffix ∘ pairedHistoryFirst from rfl,
    ← Measure.map_map sm measurable_paired_history_first,first,Measure.map_smul] at hI
  rw [show read = suffix ∘ pairedHistoryFirst from rfl,
    ← Measure.map_map sm measurable_paired_history_first,second,Measure.map_smul] at hJ
  exact ⟨ν,hI,hJ,floor⟩


private theorem common_mass_after_branch_change {X : Type*} [MeasurableSpace X]
    (ν P Q L R : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure L] [IsFiniteMeasure R]
    (left : ν ≤ P+L) (right : ν ≤ Q+R) :
    ν.real Set.univ ≤ (P ⊓ Q).real Set.univ + L.real Set.univ + R.real Set.univ := by
  have cut : ν Set.univ - (L Set.univ + R Set.univ) ≤ (P ⊓ Q) Set.univ := by
    rw [Measure.inf_apply MeasurableSet.univ]
    apply le_sInf
    rintro e ⟨V,rfl⟩
    simp only [Set.inter_univ]
    apply (tsub_le_iff_right).mpr
    calc
      ν Set.univ ≤ ν V + ν Vᶜ := by simpa only [Set.union_compl_self] using measure_union_le V Vᶜ (μ := ν)
      _ ≤ (P+L) V+(Q+R) Vᶜ := add_le_add (left V) (right Vᶜ)
      _ = P V+Q Vᶜ+(L V+R Vᶜ) := by rw [Measure.add_apply,Measure.add_apply]; ac_rfl
      _ ≤ P V+Q Vᶜ+(L Set.univ+R Set.univ) :=
        add_le_add le_rfl (add_le_add (measure_mono (Set.subset_univ _)) (measure_mono (Set.subset_univ _)))
  have below : P ⊓ Q ≤ P := inf_le_left
  have top : (P ⊓ Q) Set.univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P _) (below Set.univ)
  have ne : (P ⊓ Q) Set.univ+(L Set.univ+R Set.univ) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨top,ENNReal.add_ne_top.mpr ⟨measure_ne_top L _,measure_ne_top R _⟩⟩
  have bound := ENNReal.toReal_mono ne ((tsub_le_iff_right).mp cut)
  rw [ENNReal.toReal_add top (ENNReal.add_ne_top.mpr ⟨measure_ne_top L _,measure_ne_top R _⟩),
    ENNReal.toReal_add (measure_ne_top L _) (measure_ne_top R _)] at bound
  simpa only [Measure.real,add_assoc] using bound

set_option maxHeartbeats 850000 in
private theorem projected_weight_common_after_approximation {X Y : Type*}
    [MeasurableSpace X] [Nonempty X] [MeasurableSpace Y]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (read : X → Y) (rm : Measurable read)
    (f g u v : X → ℝ) (fb : BM f) (gb : BM g) (ub : BM u) (vb : BM v)
    (fbnd : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gbnd : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (ubnd : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (vbnd : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (ν : Measure Y) :
    let law (h : X → ℝ) := (ρ.withDensity (fun z => ENNReal.ofReal (h z))).map read
    ν ≤ law f → ν ≤ law g → ∀ {b : ℝ}, b ≤ ν.real Set.univ →
    b - ((∫ z, |f z-u z| ∂ρ)+(∫ z, |g z-v z| ∂ρ)) ≤ (law u ⊓ law v).real Set.univ := by
  intro law hf hg b paid
  have finite (h) (h1 : ∀ x, h x ≤ 1) : IsFiniteMeasure (law h) := by
    have le : ρ.withDensity (fun z => ENNReal.ofReal (h z)) ≤ ρ.withDensity 1 :=
      withDensity_mono (Eventually.of_forall fun z => by
        change ENNReal.ofReal (h z) ≤ 1
        exact (ENNReal.ofReal_le_ofReal (h1 _)).trans_eq ENNReal.ofReal_one)
    have sub : ρ.withDensity (fun z => ENNReal.ofReal (h z)) ≤ ρ := by
      simpa only [withDensity_one] using le
    let _ := isFiniteMeasure_of_le ρ sub
    exact Measure.isFiniteMeasure_map _ read
  let A := law (fun x => |f x-u x|)
  let B := law (fun x => |g x-v x|)
  have absCap (a b : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
      |a-b| ≤ 1 := abs_le.mpr ⟨by linarith only [a0,b1],by linarith only [b0,a1]⟩
  let _ : IsFiniteMeasure A := finite _ (fun x => absCap _ _ (fbnd x).1 (fbnd x).2 (ubnd x).1 (ubnd x).2)
  let _ : IsFiniteMeasure B := finite _ (fun x => absCap _ _ (gbnd x).1 (gbnd x).2 (vbnd x).1 (vbnd x).2)
  let _ : IsFiniteMeasure (law u) := finite u (fun x => (ubnd x).2)
  have compare (a b : X → ℝ) (ab : BM a) (bb : BM b) (b0 : ∀ x, 0 ≤ b x) :
      law a ≤ law b + law (fun x => |a x-b x|) := by
    have em : Measurable (fun z => ENNReal.ofReal (|a z-b z|)) := (ab.1.sub bb.1).abs.ennreal_ofReal
    unfold law
    rw [← Measure.map_add _ _ rm,← withDensity_add_right _ em]
    refine Measure.map_mono (withDensity_mono (Eventually.of_forall fun z => ?_)) rm
    change ENNReal.ofReal (a z) ≤ ENNReal.ofReal (b z) + ENNReal.ofReal (|a z-b z|)
    rw [← ENNReal.ofReal_add (b0 _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (a z-b z)])
  have mass (a b : X → ℝ) (ab : BM a) (bb : BM b) :
      (law (fun z => |a z-b z|)).real Set.univ = ∫ z, |a z-b z| ∂ρ := by
    have em : Measurable (fun z => ENNReal.ofReal (|a z-b z|)) := (ab.1.sub bb.1).abs.ennreal_ofReal
    unfold law Measure.real
    rw [Measure.map_apply rm MeasurableSet.univ,Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← integral_toReal em.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  have complete := common_mass_after_branch_change ν (law u) (law v) A B
    (hf.trans (compare f u fb ub (fun x => (ubnd x).1)))
    (hg.trans (compare g v gb vb (fun x => (vbnd x).1)))
  rw [show A.real Set.univ = ∫ z,|f z-u z| ∂ρ from mass f u fb ub,
    show B.real Set.univ = ∫ z,|g z-v z| ∂ρ from mass g v gb vb] at complete
  linarith only [paid,complete]

set_option maxHeartbeats 1000000 in
/-- A common local Wilson child survives approximation of the two
actual parent remainders. The error is paid at the parent, in its
original stationary measure. The entire appended physical law
inherits the same budget. -/
theorem wilson_single_stencil_residual_future_overlap
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (f g u v : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g) (ub : BM u) (vb : BM v)
    (flocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (glocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → g X = g Y)
    (finv : ∀ h X, f (repaint a X h) = f X)
    (ginv : ∀ h X, g (repaint a X h) = g X)
    (fbnd : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gbnd : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (ubnd : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (vbnd : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (M : ℕ) :
    let X := Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := μ.map pairedHistoryFirst
    let source (h : Leaf SUtwo a n → ℝ) (z : X) := h (z.2 (anchor.castAdd M))
    let suffix (z : X) (i : Fin M) := z.2 (i.natAdd N)
    let law (h : Leaf SUtwo a n → ℝ) := (single.withDensity (fun z => ENNReal.ofReal (source h z))).map suffix
    let p := ∫ z,source f z ∂single
    let q := ∫ z,source g z ∂single
    let loss := (∫ z, |source f z-source u z| ∂single)+(∫ z, |source g z-source v z| ∂single)
    0 < p → 0 < q →
    (p*q)*Real.exp (-(stencilEndThermalBound a S.card w/(p*q))) - loss ≤ (law u ⊓ law v).real Set.univ := by
  intro X μ single source suffix law p q loss p0 q0
  let h0 := zero_le_one.trans hβ
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability h0 (N+M)
  let _ : IsProbabilityMeasure single := Measure.isProbabilityMeasure_map measurable_paired_history_first.aemeasurable
  have sb (h) (hb : BM h) : BM (source h) :=
    Replica.bm_comp hb ((measurable_pi_apply (anchor.castAdd M)).comp measurable_snd)
  have sm : Measurable suffix :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply (i.natAdd N)).comp measurable_snd
  have one (h) (hb : BM h) (h1 : ∀ x, h x ≤ 1) : (∫ z,source h z ∂single) ≤ 1 := by
    have q := integral_mono (μ := single) (sb h hb).int (integrable_const (1:ℝ)) (fun z => h1 _)
    simpa using q
  have ofReal_le (c : ℝ) (c1 : c ≤ 1) (D : Measure (Fin M → Leaf SUtwo a n)) :
      ENNReal.ofReal c • D ≤ D := by
    intro V
    rw [Measure.smul_apply,smul_eq_mul]
    have cmp := ENNReal.ofReal_le_ofReal c1
    rw [ENNReal.ofReal_one] at cmp
    simpa only [one_mul] using mul_le_mul_of_nonneg_right cmp (zero_le : 0 ≤ D V)
  obtain ⟨ν,hl,hr,paid⟩ := wilson_single_stencil_weighted_future_common hn hβ S padded buffer short
    anchor left right f g fb gb flocal glocal finv ginv (fun x => (fbnd x).1) (fun x => (gbnd x).1)
    (fun x => (fbnd x).2) (fun x => (gbnd x).2) M p0 q0
  change ν ≤ ENNReal.ofReal q • law f at hl
  change ν ≤ ENNReal.ofReal p • law g at hr
  change (p*q)*Real.exp (-(stencilEndThermalBound a S.card w/(p*q))) ≤ ν.real Set.univ at paid
  have hlf : ν ≤ law f := hl.trans (ofReal_le q (one g gb (fun x => (gbnd x).2)) _)
  have hrg : ν ≤ law g := hr.trans (ofReal_le p (one f fb (fun x => (fbnd x).2)) _)
  exact projected_weight_common_after_approximation single suffix sm
    (source f) (source g) (source u) (source v) (sb f fb) (sb g gb) (sb u ub) (sb v vb)
    (fun z => fbnd _) (fun z => gbnd _) (fun z => ubnd _) (fun z => vbnd _)
    ν hlf hrg paid

set_option maxHeartbeats 1000000 in
/-- The occupied native parent slice of the continuation has the
stationary Wilson vacuum law. This identifies the retained weights
and their approximation errors before any new children are drawn. -/
theorem wilson_single_history_anchor_vacuum_mean {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin N) {f : Leaf SUtwo a n → ℝ} (fb : BM f) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let single := μ.map pairedHistoryFirst
    let ν := trans n SUtwo a
    (∫ z,f (z.2 j) ∂single) = vac ν (top ν (heatR a β)) f := by
  intro μ single ν
  let h := top ν (heatR a β)
  let k (x y : Leaf SUtwo a n) := Slice.weight a β x y 1
  let eigenvalue := lam ν (heatR a β)
  let L := rowDensity ν k h
  let D := groundTwoSliceDensity ν k eigenvalue h
  let Z := ∫ x,h x^2 ∂ν
  let G := temporal_kernel_ground (a := a) (n := n) hβ
  let B := temporal_kernel_bounds (a := a) (n := n) hβ
  have symm (x y : Leaf SUtwo a n) : k x y = k y x := by
    simpa only [inv_one] using (Slice.weight_reflect a β x y 1).symm
  have F : BM (fun z : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n) => f (z.2 j)) :=
    Replica.bm_comp fb ((measurable_pi_apply j).comp measurable_snd)
  have step := wilson_stationary_pair_path_adjacent_first_mean hβ j (Replica.bm_comp fb measurable_snd)
  change (∫ z,f (z.2 j).1 ∂μ) = ∫ p,D p*f p.2 ∂ν.prod ν at step
  rw [integral_map measurable_paired_history_first.aemeasurable F.1.aestronglyMeasurable]
  change (∫ z,f (z.2 j).1 ∂μ) = _
  rw [step]
  have kb : BM (Function.uncurry k) := ⟨B.meas.measurable,1,fun p =>
    abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (B.pos.trans_le (B.low _ _)).le,B.high _ _⟩⟩
  have db : BM D := G.two_slice_density_bm kb
  have eq (x y : Leaf SUtwo a n) : D (x,y)*f y = (h x^2/Z)*(L x y*f y) := by
    have eigen : op ν k h x = eigenvalue * h x := G.eigen x
    have ev : eigenvalue ≠ 0 := G.lam_pos.ne'
    have hp : h x ≠ 0 := (G.weight.pos x).ne'
    have zp : Z ≠ 0 := G.sq_int_pos.ne'
    unfold D L groundTwoSliceDensity rowDensity
    rw [eigen]
    change h x*k x y*h y/(eigenvalue*Z)*f y = (h x^2/Z)*(k x y*h y/(eigenvalue*h x)*f y)
    field_simp [ev,hp,zp]
  rw [integral_prod _ ((db.mul (Replica.bm_comp fb measurable_snd)).int (μ := ν.prod ν))]
  change (∫ x, ∫ y,D (x,y)*f y ∂ν ∂ν) = _
  have row (x) : (∫ y,L x y*f y ∂ν) = ratio ν k h f x := integral_rowDensity_mul h f x
  simp_rw [eq,integral_const_mul,row]
  have station : vac ν h (ratio ν k h f) = vac ν h f := by
    unfold vac
    exact congrArg (fun m => m/Z) (G.stationary B symm fb)
  rw [← station]
  unfold vac
  change (∫ x,h x^2 / Z * ratio ν k h f x ∂ν) =
    (∫ x,h x^2*ratio ν k h f x ∂ν)/Z
  simp_rw [div_mul_eq_mul_div,integral_div]


set_option maxHeartbeats 1150000 in
/-- Pay a shared child for the two actual averaged pinned residual
branches. The two approximation errors are measured in the Wilson
vacuum at the parent. Every later row keeps the same payment. -/
theorem gauge_leaf_pinned_remainders_future_overlap_of_local
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (flocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (glocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → g X = g Y)
    (finv : ∀ h X, f (repaint a X h) = f X)
    (ginv : ∀ h X, g (repaint a X h) = g X)
    (fbnd : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gbnd : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (depth M : ℕ) (keep : GaugeLeaf a n × GaugeLeaf a n → ℝ)
    (kb : BM keep) (k0 : ∀ p, 0 ≤ keep p) (k1 : ∀ p, keep p ≤ 1) :
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let θ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let H := gaugeLeafGround (a := a) (n := n) (zero_le_one.trans hβ)
    let u := averagedPinnedSelector θ k H depth keep ∘ gaugeLeaf
    let v := averagedPinnedSelector θ k H depth (keep ∘ Prod.swap) ∘ gaugeLeaf
    let X := Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := μ.map pairedHistoryFirst
    let suffix (z : X) (i : Fin M) := z.2 (i.natAdd N)
    let law (r : Leaf SUtwo a n → ℝ) :=
      (single.withDensity (fun z : X => ENNReal.ofReal (r (z.2 (anchor.castAdd M))))).map suffix
    let p := vac ν h f
    let q := vac ν h g
    let loss := vac ν h (fun z => |f z-u z|)+vac ν h (fun z => |g z-v z|)
    0 < p → 0 < q →
    (p*q)*Real.exp (-(stencilEndThermalBound a S.card w/(p*q))) - loss ≤ (law u ⊓ law v).real Set.univ := by
  intro ν h θ k H u v X μ single suffix law p q loss p0 q0
  let h0 := zero_le_one.trans hβ
  let G := gauge_leaf_ground_normalized (a := a) (n := n) h0
  let B := gauge_leaf_heat_bounds (a := a) (n := n) h0
  have leftRange := G.averaged_pinned_selector B (gauge_leaf_heat_symm β) depth kb k0 k1
  have rightRange := G.averaged_pinned_selector B (gauge_leaf_heat_symm β) depth
    (Replica.bm_comp kb measurable_swap) (fun p => k0 p.swap) (fun p => k1 p.swap)
  have leafM := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have ub : BM u := Replica.bm_comp leftRange.1 leafM
  have vb : BM v := Replica.bm_comp rightRange.1 leafM
  have ua (z) : 0 ≤ u z ∧ u z ≤ 1 := leftRange.2 (gaugeLeaf z)
  have va (z) : 0 ≤ v z ∧ v z ≤ 1 := rightRange.2 (gaugeLeaf z)
  have errors (r t : Leaf SUtwo a n → ℝ) (rb : BM r) (tb : BM t) :
      BM (fun z => |r z-t z|) := by
    obtain ⟨C,cap⟩ := (rb.sub tb).2
    exact ⟨(rb.1.sub tb.1).abs,C,by simpa only [abs_abs] using cap⟩
  have result := wilson_single_stencil_residual_future_overlap hn hβ S padded buffer short anchor left right
    f g u v fb gb ub vb flocal glocal finv ginv fbnd gbnd ua va M
  dsimp only at result
  rw [wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd M) fb,
    wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd M) gb,
    wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd M) (errors f u fb ub),
    wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd M) (errors g v gb vb)] at result
  exact result p0 q0


private theorem signed_parts_distance (x y : ℝ) :
    |max x 0-max y 0|+|max (-x) 0-max (-y) 0| = |x-y| := by
  rcases le_total x 0 with a|a <;> rcases le_total y 0 with b|b
  · rw [max_eq_right a,max_eq_right b,max_eq_left (neg_nonneg.mpr a),
      max_eq_left (neg_nonneg.mpr b),sub_self,abs_zero,zero_add,
      show -x- -y = -(x-y) by ring,abs_neg]
  · rw [max_eq_right a,max_eq_left b,max_eq_left (neg_nonneg.mpr a),
      max_eq_right (neg_nonpos.mpr b),zero_sub,sub_zero,abs_neg y,
      abs_of_nonneg b,abs_of_nonneg (neg_nonneg.mpr a),abs_of_nonpos (sub_nonpos.mpr (a.trans b))]
    ring
  · rw [max_eq_left a,max_eq_right b,max_eq_right (neg_nonpos.mpr a),
      max_eq_left (neg_nonneg.mpr b),sub_zero,zero_sub,neg_neg,
      abs_of_nonneg a,abs_of_nonpos b,abs_of_nonneg (sub_nonneg.mpr (b.trans a))]
    ring
  · rw [max_eq_left a,max_eq_left b,max_eq_right (neg_nonpos.mpr a),
      max_eq_right (neg_nonpos.mpr b),sub_self,abs_zero,add_zero]

private theorem signed_positive_part_bm {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (fb : BM f) (cap : ∀ z, |f z| ≤ 1) : BM (fun z => max (f z) 0) :=
  ⟨fb.1.max measurable_const,1,fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (cap z)) zero_le_one⟩

set_option maxHeartbeats 1050000 in
/-- Deleting the shared parent density leaves only its signed
distinction. A local approximation to that distinction pays both
surviving children with one vacuum L1 error. -/
theorem wilson_single_stencil_signed_remainder_gain
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (f d : Leaf SUtwo a n → ℝ) (fb : BM f) (db : BM d)
    (fcap : ∀ x, |f x| ≤ 1) (dcap : ∀ x, |d x| ≤ 1)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (finv : ∀ h X, f (repaint a X h) = f X) (M : ℕ) :
    let ν := trans n SUtwo a
    let h := top ν (heatR a β)
    let X := Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := μ.map pairedHistoryFirst
    let suffix (z : X) (i : Fin M) := z.2 (i.natAdd N)
    let law (r : Leaf SUtwo a n → ℝ) :=
      (single.withDensity (fun z : X => ENNReal.ofReal (r (z.2 (anchor.castAdd M))))).map suffix
    let p := vac ν h (fun z => max (f z) 0)
    let q := vac ν h (fun z => max (-f z) 0)
    0 < p → 0 < q →
    (p*q)*Real.exp (-(stencilEndThermalBound a S.card w/(p*q))) - vac ν h (fun z => |f z-d z|) ≤
      (law (fun z => max (d z) 0) ⊓ law (fun z => max (-d z) 0)).real Set.univ := by
  intro ν h X μ single suffix law p q p0 q0
  let h0 := zero_le_one.trans hβ
  let fp (z : Leaf SUtwo a n) := max (f z) 0
  let fn (z : Leaf SUtwo a n) := max (-f z) 0
  let dp (z : Leaf SUtwo a n) := max (d z) 0
  let dn (z : Leaf SUtwo a n) := max (-d z) 0
  have fb' : BM (fun z => -f z) := by simpa only [zero_sub] using (BM.const 0).sub fb
  have db' : BM (fun z => -d z) := by simpa only [zero_sub] using (BM.const 0).sub db
  have fpb : BM fp := signed_positive_part_bm fb fcap
  have fnb : BM fn := signed_positive_part_bm fb' (fun z => (abs_neg _).le.trans (fcap z))
  have dpb : BM dp := signed_positive_part_bm db dcap
  have dnb : BM dn := signed_positive_part_bm db' (fun z => (abs_neg _).le.trans (dcap z))
  have bounds (r : Leaf SUtwo a n → ℝ) (cap : ∀ z, |r z| ≤ 1) (z) :
      0 ≤ max (r z) 0 ∧ max (r z) 0 ≤ 1 :=
    ⟨le_max_right _ _,max_le ((le_abs_self _).trans (cap z)) zero_le_one⟩
  have err (r t : Leaf SUtwo a n → ℝ) (rb : BM r) (tb : BM t) :
      BM (fun z => |r z-t z|) := by
    obtain ⟨C,hC⟩ := (rb.sub tb).2
    exact ⟨(rb.1.sub tb.1).abs,C,by simpa only [abs_abs] using hC⟩
  have pp := fun (X Y : Leaf SUtwo a n) eq =>
    congrArg (fun a : ℝ => max a 0) (localRead X Y eq)
  have pn := fun (X Y : Leaf SUtwo a n) eq =>
    congrArg (fun a : ℝ => max (-a) 0) (localRead X Y eq)
  have ip := fun u X => congrArg (fun a : ℝ => max a 0) (finv u X)
  have inn := fun u X => congrArg (fun a : ℝ => max (-a) 0) (finv u X)
  have result := wilson_single_stencil_residual_future_overlap hn hβ S padded buffer short anchor left right
    fp fn dp dn fpb fnb dpb dnb pp pn ip inn (bounds f fcap) (bounds _ (fun z =>
      (abs_neg _).le.trans (fcap z))) (bounds d dcap) (bounds _ (fun z =>
      (abs_neg _).le.trans (dcap z))) M
  dsimp only at result
  change 0 < (∫ z,fp (z.2 (anchor.castAdd M)) ∂single) →
    0 < (∫ z,fn (z.2 (anchor.castAdd M)) ∂single) → _ at result
  rw [wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd M) fpb,
    wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd M) fnb,
    wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd M) (err fp dp fpb dpb),
    wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd M) (err fn dn fnb dnb)] at result
  have split :
      vac ν h (fun z => |fp z-dp z|)+vac ν h (fun z => |fn z-dn z|) =
        vac ν h (fun z => |f z-d z|) := by
    unfold vac
    rw [← add_div,← integral_add
      (((temporal_kernel_ground h0).sq_bm.mul (err fp dp fpb dpb)).int (μ := ν))
      (((temporal_kernel_ground h0).sq_bm.mul (err fn dn fnb dnb)).int (μ := ν))]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    change h z^2*|fp z-dp z|+h z^2*|fn z-dn z| = h z^2*|f z-d z|
    rw [← mul_add,show |fp z-dp z|+|fn z-dn z| = |f z-d z| from signed_parts_distance (f z) (d z)]
  have gain := result p0 q0
  change p*q*Real.exp (-(stencilEndThermalBound a S.card w/(p*q))) -
    (vac ν h (fun z => |fp z-dp z|)+vac ν h (fun z => |fn z-dn z|)) ≤ _ at gain
  rw [split] at gain
  exact gain


private theorem gauge_leaf_vacuum_pullback_mean {β : ℝ} (hβ : 0 ≤ β)
    (f : GaugeLeaf a n → ℝ) (fb : BM f) :
    let ν := trans n SUtwo a
    let θ := gaugeLeafHaar a n
    vac ν (top ν (heatR a β)) (f ∘ gaugeLeaf) =
      vac θ (gaugeLeafGround (a := a) (n := n) hβ) f := by
  intro ν θ
  let H := gaugeLeafGround (a := a) (n := n) hβ
  let G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  let h := top ν (heatR a β)
  have leafM := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have lift (z : Leaf SUtwo a n) : H (gaugeLeaf z) = h z := gauge_leaf_ground_lift hβ z
  have part : (∫ x,H x^2*f x ∂θ) = ∫ z,h z^2*f (gaugeLeaf z) ∂ν := by
    change (∫ x,H x^2*f x ∂ν.map gaugeLeaf) = _
    rw [integral_map leafM.aemeasurable (G.sq_bm.mul fb).1.aestronglyMeasurable]
    change (∫ z,H (gaugeLeaf z)^2*f (gaugeLeaf z) ∂ν) = _
    simp_rw [lift]
  have total : (∫ x,H x^2 ∂θ) = ∫ z,h z^2 ∂ν := by
    change (∫ x,H x^2 ∂ν.map gaugeLeaf) = _
    rw [integral_map leafM.aemeasurable G.sq_bm.1.aestronglyMeasurable]
    change (∫ z,H (gaugeLeaf z)^2 ∂ν) = _
    simp_rw [lift]
  change (∫ z,h z^2*f (gaugeLeaf z) ∂ν)/(∫ z,h z^2 ∂ν) =
    (∫ x,H x^2*f x ∂θ)/(∫ x,H x^2 ∂θ)
  rw [part,total]

set_option maxHeartbeats 1800000 in
/-- A local signed parent can be used again on the actual later
pinned remainders. An even block either spends vacuum norm or
keeps the signed selector within the square root of that loss.
The latter pays the genuine future child through the same stencil. -/
theorem gauge_leaf_pinned_signed_future_gain_or_vacuum_loss
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (j M : ℕ) (keep : GaugeLeaf a n × GaugeLeaf a n → ℝ)
    (kb : BM keep) (k0 : ∀ p, 0 ≤ keep p) (k1 : ∀ p, keep p ≤ 1)
    (localKeep : ∀ x x' y y' : Leaf SUtwo a n,
      (∀ e ∈ S, x e = x' e) → (∀ e ∈ S, y e = y' e) →
      keep (gaugeLeaf x,gaugeLeaf y) = keep (gaugeLeaf x',gaugeLeaf y')) :
    let θ := gaugeLeafHaar a n
    let H := gaugeLeafGround (a := a) (n := n) (zero_le_one.trans hβ)
    let k := gaugeLeafHeat (a := a) (n := n) β
    let F := averagedPinnedSignedParent (wilsonVacuumLaw θ H) keep
    let evolved := ((ratio θ k H)^[2*(j+1)]) F
    let d (x : Leaf SUtwo a n) :=
      averagedPinnedSelector θ k H (2*j+1) keep (gaugeLeaf x) -
        averagedPinnedSelector θ k H (2*j+1) (keep ∘ Prod.swap) (gaugeLeaf x)
    let X := Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := μ.map pairedHistoryFirst
    let suffix (z : X) (i : Fin M) := z.2 (i.natAdd N)
    let law (r : Leaf SUtwo a n → ℝ) :=
      (single.withDensity (fun z : X => ENNReal.ofReal (r (z.2 (anchor.castAdd M))))).map suffix
    let p := vac θ H (fun z => max (F z) 0)
    let q := vac θ H (fun z => max (-F z) 0)
    let δ := p*q*Real.exp (-(stencilEndThermalBound a S.card w/(p*q)))
    let spent := vac θ H (fun z => F z^2)-vac θ H (fun z => evolved z^2)
    0 < p → 0 < q →
    (δ/2)^2 ≤ spent ∨ δ/2 ≤ (law (fun z => max (d z) 0) ⊓ law (fun z => max (-d z) 0)).real Set.univ := by
  intro θ H k F evolved d X μ single suffix law p q δ spent p0 q0
  let h0 := zero_le_one.trans hβ
  let G := gauge_leaf_ground_normalized (a := a) (n := n) h0
  let B := gauge_leaf_heat_bounds (a := a) (n := n) h0
  let ν := wilsonVacuumLaw θ H
  let _ : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  let f := F ∘ (gaugeLeaf (a := a) (n := n))
  have Fb : BM F := averaged_pinned_signed_parent_bm (ν := ν) kb
  have leafM := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have fb : BM f := Replica.bm_comp Fb leafM
  have cap (x : GaugeLeaf a n) : |F x| ≤ 1 := by
    have q (y : GaugeLeaf a n) : |keep (x,y)-keep (y,x)| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [k0 (x,y),k1 (y,x)],by linarith only [k1 (x,y),k0 (y,x)]⟩
    have qB : BM (fun y => keep (x,y)-keep (y,x)) :=
      (Replica.bm_comp kb (measurable_const.prodMk measurable_id)).sub
        (Replica.bm_comp kb (measurable_id.prodMk measurable_const))
    have estimate := integral_mono (μ := ν) qB.int.abs (integrable_const (1:ℝ)) q
    exact abs_integral_le_integral_abs.trans (by simpa only [integral_const,probReal_univ,one_smul] using estimate)
  have fLocal (x y : Leaf SUtwo a n) (agree : ∀ e ∈ S, x e = y e) : f x = f y := by
    change (∫ i,keep (gaugeLeaf x,i)-keep (i,gaugeLeaf x) ∂ν) =
      ∫ i,keep (gaugeLeaf y,i)-keep (i,gaugeLeaf y) ∂ν
    apply integral_congr_ae
    filter_upwards with i
    obtain ⟨z,rfl⟩ := Quotient.mk_surjective i
    change keep (gaugeLeaf x,gaugeLeaf z)-keep (gaugeLeaf z,gaugeLeaf x) =
      keep (gaugeLeaf y,gaugeLeaf z)-keep (gaugeLeaf z,gaugeLeaf y)
    rw [localKeep x y z z agree (fun _ _ => rfl),localKeep z z x y (fun _ _ => rfl) agree]
  have invariant (u : Thread SUtwo a n) (x : Leaf SUtwo a n) : f (repaint a x u) = f x :=
    congrArg F (Quotient.sound ⟨u,rfl⟩)
  have leftRange := G.averaged_pinned_selector B (gauge_leaf_heat_symm β) (2*j+1) kb k0 k1
  have rightRange := G.averaged_pinned_selector B (gauge_leaf_heat_symm β) (2*j+1)
    (Replica.bm_comp kb measurable_swap) (fun p => k0 p.swap) (fun p => k1 p.swap)
  let D (z : GaugeLeaf a n) := averagedPinnedSelector θ k H (2*j+1) keep z -
    averagedPinnedSelector θ k H (2*j+1) (keep ∘ Prod.swap) z
  have Db : BM D := leftRange.1.sub rightRange.1
  have db : BM d := Replica.bm_comp Db leafM
  have dcap (z) : |d z| ≤ 1 := by
    obtain ⟨l0,l1⟩ := leftRange.2 (gaugeLeaf z)
    obtain ⟨r0,r1⟩ := rightRange.2 (gaugeLeaf z)
    change |averagedPinnedSelector (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround h0)
      (2*j+1) keep (gaugeLeaf z) - averagedPinnedSelector (gaugeLeafHaar a n) (gaugeLeafHeat β)
      (gaugeLeafGround h0) (2*j+1) (fun z => keep z.swap) (gaugeLeaf z)| ≤ 1
    exact abs_le.mpr ⟨by linarith only [l0,r1],by linarith only [l1,r0]⟩
  have live := G.averaged_pinned_signed_iterate_ae B (gauge_leaf_heat_symm β) (2*j+1) kb k0 k1
  have dim : 2*j+1+1 = 2*(j+1) := by omega
  change D =ᵐ[ν] ((ratio θ k H)^[2*j+1+1]) F at live
  rw [dim] at live
  have moved : (∫ z,|F z-D z| ∂ν) = ∫ z,|F z-evolved z| ∂ν := by
    apply integral_congr_ae
    filter_upwards [live] with z hz
    exact congrArg (fun y => |F z-y|) hz
  have drift := G.even_block_vacuum_drift B (gauge_leaf_heat_symm β) Fb (j+1)
  change (∫ z,|F z-evolved z| ∂ν)^2 ≤ spent at drift
  rw [← moved] at drift
  have errorBound : vac (trans n SUtwo a) (top (trans n SUtwo a) (heatR a β)) (fun z => |f z-d z|) ≤
      Real.sqrt spent := by
    have signedB := Fb.sub Db
    obtain ⟨C,cb⟩ := signedB.2
    have absB : BM (fun z => |F z-D z|) :=
      ⟨signedB.1.abs,C,fun z => by simpa only [abs_abs] using cb z⟩
    have equal := gauge_leaf_vacuum_pullback_mean h0 (fun z => |F z-D z|) absB
    change vac (trans n SUtwo a) (top (trans n SUtwo a) (heatR a β)) (fun z => |f z-d z|) =
      vac θ H (fun z => |F z-D z|) at equal
    rw [equal,← G.wilson_vacuum_integral absB]
    exact Real.le_sqrt_of_sq_le drift
  have gain := wilson_single_stencil_signed_remainder_gain hn hβ S padded buffer short anchor left right
    f d fb db (fun z => cap (gaugeLeaf z)) dcap fLocal invariant M
  dsimp only at gain
  have fpos : BM (fun z => max (F z) 0) := signed_positive_part_bm Fb cap
  have negFb : BM (fun z => -F z) := by simpa only [zero_sub] using (BM.const 0).sub Fb
  have fneg : BM (fun z => max (-F z) 0) := signed_positive_part_bm negFb (fun z => (abs_neg _).le.trans (cap z))
  have pos := gauge_leaf_vacuum_pullback_mean h0 (fun z => max (F z) 0) fpos
  have neg := gauge_leaf_vacuum_pullback_mean h0 (fun z => max (-F z) 0) fneg
  change vac (trans n SUtwo a) (top (trans n SUtwo a) (heatR a β)) (fun z => max (f z) 0) = p at pos
  change vac (trans n SUtwo a) (top (trans n SUtwo a) (heatR a β)) (fun z => max (-f z) 0) = q at neg
  rw [pos,neg] at gain
  have bound := gain p0 q0
  change δ - vac (trans n SUtwo a) (top (trans n SUtwo a) (heatR a β)) (fun z => |f z-d z|) ≤ _ at bound
  by_cases large : (δ/2)^2 ≤ spent
  · exact Or.inl large
  · have δ0 : 0 ≤ δ := mul_nonneg (mul_nonneg p0.le q0.le) (Real.exp_nonneg _)
    have sqrt : Real.sqrt spent ≤ δ/2 :=
      (Real.sqrt_le_iff.mpr ⟨div_nonneg δ0 (by norm_num), (lt_of_not_ge large).le⟩)
    exact Or.inr (by linarith only [errorBound,bound,sqrt])


private theorem signed_parts_mass_of_centered {X : Type*} [MeasurableSpace X] [Nonempty X]
    (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ}
    (fb : BM f) (cap : ∀ z, |f z| ≤ 1) (centered : (∫ z,f z ∂ν) = 0) :
    (∫ z,f z^2 ∂ν)/2 ≤ ∫ z,max (f z) 0 ∂ν ∧
    (∫ z,f z^2 ∂ν)/2 ≤ ∫ z,max (-f z) 0 ∂ν := by
  let p (z : X) := max (f z) 0
  let q (z : X) := max (-f z) 0
  have fp : BM p := signed_positive_part_bm fb cap
  have neg : BM (fun z => -f z) := by simpa only [zero_sub] using (BM.const 0).sub fb
  have fq : BM q := signed_positive_part_bm neg (fun z => (abs_neg _).le.trans (cap z))
  have diff (z) : p z-q z = f z := by
    unfold p q
    rcases le_total (f z) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  have bal : (∫ z,p z ∂ν) - (∫ z,q z ∂ν) = 0 := by
    rw [← integral_sub fp.int fq.int]
    simpa only [diff] using centered
  have sq (z) : f z^2 ≤ p z+q z := by
    have abs := cap z
    have h : f z^2 ≤ |f z| := by
      rw [← sq_abs]
      nlinarith only [mul_le_of_le_one_right (abs_nonneg (f z)) abs]
    refine h.trans_eq ?_
    unfold p q
    rcases le_total (f z) 0 with a|a
    · rw [abs_of_nonpos a,max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_add]
    · rw [abs_of_nonneg a,max_eq_left a,max_eq_right (neg_nonpos.mpr a),add_zero]
  have sum := integral_mono (μ := ν) (by simpa only [pow_two] using (fb.mul fb).int)
    (fp.int.add fq.int) sq
  change _ ≤ ∫ z,p z+q z ∂ν at sum
  rw [integral_add fp.int fq.int] at sum
  constructor <;> linarith only [bal,sum]

set_option maxHeartbeats 1450000 in
/-- Every local source is either below the chosen vacuum signal
threshold, spends a definite norm in the block, or supplies a
shared future child with an explicit positive floor. -/
theorem gauge_leaf_pinned_local_parent_block_dichotomy
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s) (buffer : s+w < N)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (anchor : Fin N) (left : s < anchor.succ.val) (right : anchor.succ.val ≤ s+w)
    (j M : ℕ) (keep : GaugeLeaf a n × GaugeLeaf a n → ℝ)
    (kb : BM keep) (k0 : ∀ p, 0 ≤ keep p) (k1 : ∀ p, keep p ≤ 1)
    {η : ℝ} (η0 : 0 < η)
    (localKeep : ∀ x x' y y' : Leaf SUtwo a n,
      (∀ e ∈ S, x e = x' e) → (∀ e ∈ S, y e = y' e) →
      keep (gaugeLeaf x,gaugeLeaf y) = keep (gaugeLeaf x',gaugeLeaf y')) :
    let θ := gaugeLeafHaar a n
    let H := gaugeLeafGround (a := a) (n := n) (zero_le_one.trans hβ)
    let k := gaugeLeafHeat (a := a) (n := n) β
    let F := averagedPinnedSignedParent (wilsonVacuumLaw θ H) keep
    let evolved := ((ratio θ k H)^[2*(j+1)]) F
    let d (x : Leaf SUtwo a n) :=
      averagedPinnedSelector θ k H (2*j+1) keep (gaugeLeaf x) -
        averagedPinnedSelector θ k H (2*j+1) (keep ∘ Prod.swap) (gaugeLeaf x)
    let X := Leaf SUtwo a n × (Fin (N+M) → Leaf SUtwo a n)
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β (N+M)
    let single := μ.map pairedHistoryFirst
    let suffix (z : X) (i : Fin M) := z.2 (i.natAdd N)
    let law (r : Leaf SUtwo a n → ℝ) :=
      (single.withDensity (fun z : X => ENNReal.ofReal (r (z.2 (anchor.castAdd M))))).map suffix
    let signal := vac θ H (fun z => F z^2)
    let floor := (η^2/4)*Real.exp (-(stencilEndThermalBound a S.card w/(η^2/4)))
    let spent := signal-vac θ H (fun z => evolved z^2)
    signal < η ∨ (floor/2)^2 ≤ spent ∨
      floor/2 ≤ (law (fun z => max (d z) 0) ⊓ law (fun z => max (-d z) 0)).real Set.univ := by
  intro θ H k F evolved d X μ single suffix law signal floor spent
  by_cases small : signal < η
  · exact Or.inl small
  · have retained : η ≤ signal := le_of_not_gt small
    let h0 := zero_le_one.trans hβ
    let G := gauge_leaf_ground_normalized (a := a) (n := n) h0
    let ν := wilsonVacuumLaw θ H
    let _ : IsProbabilityMeasure ν := G.wilson_vacuum_probability
    let p := vac θ H (fun z => max (F z) 0)
    let q := vac θ H (fun z => max (-F z) 0)
    let δ := p*q*Real.exp (-(stencilEndThermalBound a S.card w/(p*q)))
    have Fb : BM F := averaged_pinned_signed_parent_bm (ν := ν) kb
    have cap (x : GaugeLeaf a n) : |F x| ≤ 1 := by
      have q (y : GaugeLeaf a n) : |keep (x,y)-keep (y,x)| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [k0 (x,y),k1 (y,x)],by linarith only [k1 (x,y),k0 (y,x)]⟩
      have qB : BM (fun y => keep (x,y)-keep (y,x)) :=
        (Replica.bm_comp kb (measurable_const.prodMk measurable_id)).sub
          (Replica.bm_comp kb (measurable_id.prodMk measurable_const))
      have estimate := integral_mono (μ := ν) qB.int.abs (integrable_const (1:ℝ)) q
      exact abs_integral_le_integral_abs.trans (by simpa only [integral_const,probReal_univ,one_smul] using estimate)
    have mean : (∫ z,F z ∂ν) = 0 := averaged_pinned_signed_parent_mean_zero kb
    obtain ⟨lp,lq⟩ := signed_parts_mass_of_centered ν Fb cap mean
    have fpos := signed_positive_part_bm Fb cap
    have negFb : BM (fun z => -F z) := by simpa only [zero_sub] using (BM.const 0).sub Fb
    have fneg := signed_positive_part_bm negFb (fun z => (abs_neg _).le.trans (cap z))
    have sqb : BM (fun z => F z^2) := by simpa only [pow_two] using Fb.mul Fb
    rw [G.wilson_vacuum_integral sqb,G.wilson_vacuum_integral fpos] at lp
    rw [G.wilson_vacuum_integral sqb,G.wilson_vacuum_integral fneg] at lq
    have hp : η/2 ≤ p := (div_le_div_of_nonneg_right retained (by norm_num)).trans lp
    have hq : η/2 ≤ q := (div_le_div_of_nonneg_right retained (by norm_num)).trans lq
    have p0 := (half_pos η0).trans_le hp
    have q0 := (half_pos η0).trans_le hq
    have area : η^2/4 ≤ p*q := by
      calc
        _ = (η/2)*(η/2) := by ring
        _ ≤ _ := mul_le_mul hp hq (half_pos η0).le p0.le
    have thermal0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
      unfold wilsonVacuumLocalThermalConstant
      exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    have cost0 : 0 ≤ stencilEndThermalBound a S.card w := by
      unfold stencilEndThermalBound
      positivity
    have smaller : floor ≤ δ := by
      unfold floor δ
      refine mul_le_mul area (Real.exp_le_exp.mpr (neg_le_neg
        (div_le_div_of_nonneg_left cost0 (by positivity) area))) (Real.exp_nonneg _) (mul_nonneg p0.le q0.le)
    have advance := gauge_leaf_pinned_signed_future_gain_or_vacuum_loss hn hβ S padded buffer short
      anchor left right j M keep kb k0 k1 localKeep p0 q0
    have nonneg : 0 ≤ floor := by unfold floor; positivity
    have half := div_le_div_of_nonneg_right smaller (by norm_num : (0:ℝ) ≤ 2)
    exact Or.inr (advance.imp (fun h => (pow_le_pow_left₀ (div_nonneg nonneg (by norm_num)) half 2).trans h)
      (fun h => half.trans h))


set_option maxHeartbeats 1300000 in
/-- A retained weight on the actual projected prefix can be
carried to a terminal gauge read by the original row transfer.
The formula includes the full native Wilson history and every
intermediate draw. -/
theorem wilson_pinned_prefix_weighted_gauge_terminal {β : ℝ} (hβ : 0 ≤ β)
    (L M : ℕ) (p : WilsonSlicePair a n)
    (keep : (Fin L → GaugeLeaf a n × GaugeLeaf a n) → ℝ) (kb : BM keep)
    (f : GaugeLeaf a n → ℝ) (fb : BM f) :
    let ν := (trans n SUtwo a).prod (trans n SUtwo a)
    let θ := gaugeLeafHaar a n
    let P := ratio θ (gaugeLeafHeat (a := a) (n := n) β) (gaugeLeafGround hβ)
    let π := Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf
    let initialCut : Fin L → Fin (L+M) := Fin.castLE (Nat.le_add_right L M)
    (∫ q : Fin (L+M) → WilsonSlicePair a n,
      wilsonHistoryDensity (wilsonDirectPairRow β) p q *
        keep (fun i => π (q (initialCut i)))*f (π (wilsonHistoryEnd p q)).1
      ∂Measure.pi (fun _ => ν)) =
    ∫ q : Fin L → WilsonSlicePair a n,
      wilsonHistoryDensity (wilsonDirectPairRow β) p q *
        keep (fun i => π (q i))*((P^[M]) f) (π (wilsonHistoryEnd p q)).1
      ∂Measure.pi (fun _ => ν) := by
  intro ν θ P π initialCut
  let Q := GaugeLeaf a n × GaugeLeaf a n
  let J := gaugeLeafPairRow (a := a) (n := n) hβ
  let h := gaugeLeafGround (a := a) (n := n) hβ
  let k := gaugeLeafHeat (a := a) (n := n) β
  let H := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  let B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have endM (x : Q) (b : ℕ) :
      Measurable (wilsonHistoryEnd (N := b) x) := by
    cases b with
    | zero => exact measurable_const
    | succ b => exact measurable_pi_apply (Fin.last b)
  have shape {b : ℕ} (q : Fin b → WilsonSlicePair a n) :
      wilsonHistoryEnd (π p) (fun i => π (q i)) = π (wilsonHistoryEnd p q) := by cases b <;> rfl
  have evolve (r : ℕ) {u : GaugeLeaf a n → ℝ} (ub : BM u) : BM ((P^[r]) u) := by
    induction r with
    | zero => exact ub
    | succ r ih => rw [Function.iterate_succ_apply']; exact B.ratio_bm H.weight ih
  let f' := (P^[M]) f
  let marked (q : Fin (L+M) → Q) := keep (q ∘ initialCut)*f (wilsonHistoryEnd (π p) q).1
  let weighted (q : Fin L → Q) := keep q*f' (wilsonHistoryEnd (π p) q).1
  have cutM : Measurable (fun q : Fin (L+M) → Q => q ∘ initialCut) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (initialCut i)
  have mb : BM marked := (Replica.bm_comp kb cutM).mul (Replica.bm_comp fb
    (measurable_fst.comp (endM (π p) (L+M))))
  have wb : BM weighted := kb.mul (Replica.bm_comp (evolve M fb)
    (measurable_fst.comp (endM (π p) L)))
  have long := gauge_leaf_pinned_history_integral hβ (L+M) p marked mb
  have short := gauge_leaf_pinned_history_integral hβ L p weighted wb
  have eqLong (q : Fin (L+M) → WilsonSlicePair a n) :
      marked (fun i => π (q i)) = keep (fun i => π (q (initialCut i)))*f (π (wilsonHistoryEnd p q)).1 := by
    unfold marked
    rw [shape]
    rfl
  have eqShort (q : Fin L → WilsonSlicePair a n) :
      weighted (fun i => π (q i)) = keep (fun i => π (q i))*f' (π (wilsonHistoryEnd p q)).1 := by
    unfold weighted
    rw [shape]
  let R (g : Q → ℝ) (x : Q) := ∫ y,J x y*g y ∂θ.prod θ
  have onFirst (g : GaugeLeaf a n → ℝ) :
      R (fun x => g x.1) = fun x => P g x.1 := by
    funext x
    have line : (∫ y : Q,(rowDensity θ k h x.1 y.1*g y.1)*rowDensity θ k h x.2 y.2 ∂θ.prod θ) =
        (∫ y,rowDensity θ k h x.1 y*g y ∂θ)*(∫ y,rowDensity θ k h x.2 y ∂θ) :=
      integral_prod_mul (μ := θ) (ν := θ) (fun y => rowDensity θ k h x.1 y*g y)
        (rowDensity θ k h x.2)
    calc
      _ = (∫ y : Q,(rowDensity θ k h x.1 y.1*g y.1)*rowDensity θ k h x.2 y.2 ∂θ.prod θ) := by
        apply integral_congr_ae
        filter_upwards with y
        unfold J gaugeLeafPairRow
        ring
      _ = _ := by rw [line,B.rowDensity_one H.weight, mul_one, integral_rowDensity_mul]
  have iter (r : ℕ) : (R^[r]) (fun x => f x.1) = fun x => (P^[r]) f x.1 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',ih,onFirst]
      simp only [Function.iterate_succ_apply']
  have middle : (∫ q : Fin (L+M) → Q, wilsonHistoryDensity J (π p) q * marked q
      ∂Measure.pi (fun _ => θ.prod θ)) =
      ∫ q : Fin L → Q, wilsonHistoryDensity J (π p) q * weighted q
        ∂Measure.pi (fun _ => θ.prod θ) := by
    unfold marked weighted
    simp only [← mul_assoc]
    rw [wilson_history_prefix_terminal_integral (θ.prod θ) J (gauge_leaf_pair_row_bm hβ) L M (π p)
      keep kb (fun z => f z.1) (Replica.bm_comp fb measurable_fst)]
    change (∫ q : Fin L → Q, wilsonHistoryDensity J (π p) q*keep q*
      ((R^[M]) (fun z => f z.1)) (wilsonHistoryEnd (π p) q) ∂Measure.pi (fun _ => θ.prod θ)) = _
    rw [iter]
  refine Eq.trans ?_ (long.trans (middle.trans (short.symm.trans ?_)))
  · apply integral_congr_ae
    filter_upwards with q
    rw [eqLong]
    ring
  · apply integral_congr_ae
    filter_upwards with q
    rw [eqShort]
    ring

/-- A common child of the two signed branches forces a change in
every future read. Split the common mass by the sign of that read
and charge each half to the branch with the opposite source sign. -/
theorem signed_branch_common_le_read_change {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {read : X → Y} (rm : Measurable read) {f : X → ℝ} {g : Y → ℝ}
    (fb : BM f) (gb : BM g) (cap : ∀ x, |f x| ≤ 1) :
    let L := (ρ.withDensity (fun x => ENNReal.ofReal (max (f x) 0))).map read
    let R := (ρ.withDensity (fun x => ENNReal.ofReal (max (-f x) 0))).map read
    (L ⊓ R).real Set.univ ≤ ∫ x, |f x-g (read x)| ∂ρ := by
  intro L R
  let C := L ⊓ R
  let A := {y | 0 ≤ g y}
  have Am : MeasurableSet A := measurableSet_le measurable_const gb.1
  have nb : BM (fun x => -f x) := by simpa only [zero_sub] using (BM.const 0).sub fb
  have FP : BM (fun x => max (f x) 0) := signed_positive_part_bm fb cap
  have FN : BM (fun x => max (-f x) 0) :=
    signed_positive_part_bm nb (fun x => (abs_neg _).le.trans (cap x))
  have finite {u : X → ℝ} (u1 : ∀ x, u x ≤ 1) :
      IsFiniteMeasure ((ρ.withDensity fun x => ENNReal.ofReal (u x)).map read) := by
    have h' : (ρ.withDensity fun x => ENNReal.ofReal (u x)) ≤ ρ.withDensity 1 := by
      exact withDensity_mono (Eventually.of_forall fun x => (ENNReal.ofReal_le_ofReal (u1 x)).trans_eq
        ENNReal.ofReal_one)
    have h : (ρ.withDensity fun x => ENNReal.ofReal (u x)) ≤ ρ := by simpa only [withDensity_one] using h'
    let _ := isFiniteMeasure_of_le ρ h
    exact Measure.isFiniteMeasure_map _ read
  let _ : IsFiniteMeasure L := finite (fun x => max_le (le_abs_self _ |>.trans (cap x)) zero_le_one)
  let _ : IsFiniteMeasure R := finite (fun x => max_le (neg_le_abs _ |>.trans (cap x)) zero_le_one)
  have cl : C ≤ L := inf_le_left
  have cr : C ≤ R := inf_le_right
  let _ : IsFiniteMeasure C := isFiniteMeasure_of_le L cl
  have split : C.real Set.univ = C.real A + C.real Aᶜ := by
    unfold Measure.real
    rw [← ENNReal.toReal_add (measure_ne_top C A) (measure_ne_top C Aᶜ),
      ← measure_union disjoint_compl_right Am.compl,Set.union_compl_self]
  have bound : C.real Set.univ ≤ R.real A + L.real Aᶜ := by
    rw [split]
    exact add_le_add (ENNReal.toReal_mono (measure_ne_top R _) (cr A))
      (ENNReal.toReal_mono (measure_ne_top L _) (cl Aᶜ))
  have integral_cut {u : X → ℝ} (ub : BM u) (u0 : ∀ x, 0 ≤ u x)
      (B : Set Y) (Bm : MeasurableSet B) :
      ((ρ.withDensity fun x => ENNReal.ofReal (u x)).map read).real B =
        ∫ x,(read ⁻¹' B).indicator u x ∂ρ := by
    unfold Measure.real
    rw [Measure.map_apply rm Bm,withDensity_apply _ (rm Bm),
      ← ofReal_integral_eq_lintegral_ofReal ub.int.restrict (Eventually.of_forall u0),
      ENNReal.toReal_ofReal (integral_nonneg u0),integral_indicator (rm Bm)]
  let u := (read ⁻¹' A).indicator (fun x => max (-f x) 0)
  let v := (read ⁻¹' Aᶜ).indicator (fun x => max (f x) 0)
  have ub : Integrable u ρ := FN.int.indicator (rm Am)
  have vb : Integrable v ρ := FP.int.indicator (rm Am.compl)
  have err := fb.sub (Replica.bm_comp gb rm)
  have dom (x : X) : u x+v x ≤ |f x-g (read x)| := by
    by_cases h : read x ∈ A
    · change 0 ≤ g (read x) at h
      have mem : x ∈ read ⁻¹' A := h
      have out : x ∉ read ⁻¹' Aᶜ := fun k => k mem
      dsimp only [u,v]
      rw [Set.indicator_of_mem mem,Set.indicator_of_notMem out,add_zero]
      exact max_le (by linarith only [h,neg_le_abs (f x-g (read x))]) (abs_nonneg _)
    · have out : x ∉ read ⁻¹' A := h
      have mem : x ∈ read ⁻¹' Aᶜ := h
      change ¬ 0 ≤ g (read x) at h
      dsimp only [u,v]
      rw [Set.indicator_of_notMem out,Set.indicator_of_mem mem,zero_add]
      exact max_le (by linarith only [lt_of_not_ge h,le_abs_self (f x-g (read x))]) (abs_nonneg _)
  change _ ≤ ((ρ.withDensity fun x => ENNReal.ofReal (max (-f x) 0)).map read).real A +
    ((ρ.withDensity fun x => ENNReal.ofReal (max (f x) 0)).map read).real Aᶜ at bound
  rw [integral_cut FN (fun _ => le_max_right _ _) A Am,
    integral_cut FP (fun _ => le_max_right _ _) Aᶜ Am.compl,← integral_add ub vb] at bound
  exact bound.trans (integral_mono (ub.add vb) err.int.abs dom)

set_option maxHeartbeats 1000000 in
/-- The recorded source and terminal reads have exactly the
vacuum pairing at their intervening number of Wilson ticks. -/
theorem wilson_stationary_anchor_terminal_gauge_pairing {β : ℝ} (hβ : 0 ≤ β)
    (L M : ℕ) (f g : GaugeLeaf a n → ℝ) (fb : BM f) (gb : BM g) :
    let T := L+1+M
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β T
    let single := μ.map pairedHistoryFirst
    let θ := gaugeLeafHaar a n
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let P := ratio θ (gaugeLeafHeat (a := a) (n := n) β) h
    (∫ z : Leaf SUtwo a n × (Fin T → Leaf SUtwo a n),
      f (gaugeLeaf (z.2 ((Fin.last L).castAdd M)))*g (gaugeLeaf (wilsonHistoryEnd z.1 z.2)) ∂single) =
    vac θ h (fun x => f x*((P^[M]) g) x) := by
  intro T μ single θ h P
  let Y := Leaf SUtwo a n
  let Q := GaugeLeaf a n × GaugeLeaf a n
  let ν := trans n SUtwo a
  let G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  let B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  let j : Fin T := (Fin.last L).castAdd M
  let keep (q : Fin (L+1) → Q) := f (q (Fin.last L)).1
  let F (x : GaugeLeaf a n) := f x*((P^[M]) g) x
  have kb : BM keep := Replica.bm_comp fb (measurable_fst.comp (measurable_pi_apply (Fin.last L)))
  have evolve (m : ℕ) : BM ((P^[m]) g) := by
    induction m with
    | zero => exact gb
    | succ m ih => rw [Function.iterate_succ_apply']; exact B.ratio_bm G.weight ih
  have Fb : BM F := fb.mul (evolve M)
  have leafM := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have endM (k : ℕ) : Measurable (fun z : Y × (Fin k → Y) => wilsonHistoryEnd z.1 z.2) := by
    cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply (Fin.last k)).comp measurable_snd
  have firstM : Measurable (fun z : Y × (Fin T → Y) => gaugeLeaf (z.2 j)) :=
    leafM.comp ((measurable_pi_apply j).comp measurable_snd)
  have ω : BM (fun z : Y × (Fin T → Y) => f (gaugeLeaf (z.2 j))*g (gaugeLeaf (wilsonHistoryEnd z.1 z.2))) :=
    (Replica.bm_comp fb firstM).mul (Replica.bm_comp gb (leafM.comp (endM T)))
  have endpoint {k : ℕ} (p : WilsonSlicePair a n) (q : Fin k → WilsonSlicePair a n) :
      wilsonHistoryEnd p.1 (fun i => (q i).1) = (wilsonHistoryEnd p q).1 := by cases k <;> rfl
  let Fraw := F ∘ (gaugeLeaf (a := a) (n := n))
  have FrawB : BM Fraw := Replica.bm_comp Fb leafM
  have terminal := wilson_single_history_anchor_vacuum_mean hβ (Fin.last L) FrawB
  have base := gauge_leaf_vacuum_pullback_mean hβ F Fb
  let μShort := wilsonStationaryPairPathLaw (a := a) (n := n) β (L+1)
  let ψ (z : Y × (Fin (L+1) → Y)) := Fraw (z.2 (Fin.last L))
  have ψb : BM ψ := Replica.bm_comp FrawB ((measurable_pi_apply (Fin.last L)).comp measurable_snd)
  have mapped : (∫ z,ψ z ∂μShort.map pairedHistoryFirst) = ∫ z,ψ (pairedHistoryFirst z) ∂μShort :=
    integral_map measurable_paired_history_first.aemeasurable ψb.1.aestronglyMeasurable
  rw [← base,← terminal]
  change _ = ∫ z,ψ z ∂μShort.map pairedHistoryFirst
  rw [integral_map measurable_paired_history_first.aemeasurable ω.1.aestronglyMeasurable,mapped]
  rw [wilson_stationary_pair_path_integral hβ (Replica.bm_comp ω measurable_paired_history_first),
    wilson_stationary_pair_path_integral hβ (Replica.bm_comp ψb measurable_paired_history_first)]
  apply integral_congr_ae
  filter_upwards with p
  change (∫ q : Fin T → WilsonSlicePair a n, wilsonHistoryDensity (wilsonDirectPairRow β) p q *
    (f (gaugeLeaf (q j).1)*g (gaugeLeaf (wilsonHistoryEnd p.1 (fun i => (q i).1))))
    ∂Measure.pi (fun _ => ν.prod ν)) =
    ∫ q : Fin (L+1) → WilsonSlicePair a n, wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      F (gaugeLeaf (q (Fin.last L)).1) ∂Measure.pi (fun _ => ν.prod ν)
  simp_rw [endpoint,← mul_assoc]
  have eq := wilson_pinned_prefix_weighted_gauge_terminal hβ (L+1) M p keep kb g gb
  let c : Fin (L+1) → Fin T := Fin.castLE (Nat.le_add_right (L+1) M)
  have cj : c (Fin.last L) = j := Fin.ext rfl
  change (∫ q : Fin T → WilsonSlicePair a n, wilsonHistoryDensity (wilsonDirectPairRow β) p q *
    f (gaugeLeaf (q (c (Fin.last L))).1)*g (gaugeLeaf (wilsonHistoryEnd p q).1)
    ∂Measure.pi (fun _ => ν.prod ν)) =
    (∫ q : Fin (L+1) → WilsonSlicePair a n, wilsonHistoryDensity (wilsonDirectPairRow β) p q *
    f (gaugeLeaf (q (Fin.last L)).1)*((P^[M]) g) (gaugeLeaf (q (Fin.last L)).1)
    ∂Measure.pi (fun _ => ν.prod ν)) at eq
  rw [cj] at eq
  simpa only [F,mul_assoc] using eq

set_option maxHeartbeats 1400000 in
/-- A paid common child forces definite vacuum norm loss on the
native row. The same lower bound works at every even lag that
leaves room for the original collar. -/
theorem wilson_single_stencil_vacuum_norm_drop
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β)
    (S : Finset (Tile a n)) {s w : ℕ} (padded : 0 < s)
    (short : 2*stencilEndCapacity a S.card w+1 < n.val)
    (L j : ℕ) (left : s < L+1) (right : L+1 ≤ s+w) (buffer : s+w < L+1+(2*j+1))
    (f : GaugeLeaf a n → ℝ) (fb : BM f) (cap : ∀ x, |f x| ≤ 1)
    (localRead : ∀ x y : Leaf SUtwo a n, (∀ e ∈ S, x e = y e) → f (gaugeLeaf x) = f (gaugeLeaf y)) :
    let h0 := zero_le_one.trans hβ
    let θ := gaugeLeafHaar a n
    let h := gaugeLeafGround (a := a) (n := n) h0
    let P := ratio θ (gaugeLeafHeat (a := a) (n := n) β) h
    let p := vac θ h (fun x => max (f x) 0)
    let q := vac θ h (fun x => max (-f x) 0)
    let δ := p*q*Real.exp (-(stencilEndThermalBound a S.card w/(p*q)))
    0 < p → 0 < q → δ^2/2 ≤ vac θ h (fun x => f x^2)-vac θ h (fun x => ((P^[j+1]) f x)^2) := by
  intro h0 θ h P p q δ p0 q0
  let N₀ := L+1+(2*j+1)
  let T := N₀+1
  let Y := Leaf SUtwo a n
  let X := Y × (Fin T → Y)
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β T
  let ρ := μ.map pairedHistoryFirst
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability h0 T
  let _ : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_paired_history_first.aemeasurable
  let ν := trans n SUtwo a
  let hraw := top ν (heatR a β)
  let fraw := f ∘ (gaugeLeaf (a := a) (n := n))
  let anchor : Fin N₀ := (Fin.last L).castAdd (2*j+1)
  let read (z : X) (i : Fin 1) := z.2 (i.natAdd N₀)
  let F (z : X) := fraw (z.2 (anchor.castAdd 1))
  let g (u : Fin 1 → Y) := fraw (u 0)
  let U (z : X) := g (read z)
  have leafM := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have rb : BM fraw := Replica.bm_comp fb leafM
  have Fbm : BM F := Replica.bm_comp rb ((measurable_pi_apply (anchor.castAdd 1)).comp measurable_snd)
  have gb : BM g := Replica.bm_comp rb (measurable_pi_apply 0)
  have readM : Measurable read := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (i.natAdd N₀)).comp measurable_snd
  have Ub : BM U := Replica.bm_comp gb readM
  have finv (u : Thread SUtwo a n) (x : Y) : fraw (repaint a x u) = fraw x :=
    congrArg f (Quotient.sound ⟨u,rfl⟩)
  have pRaw := gauge_leaf_vacuum_pullback_mean h0 (fun x => max (f x) 0) (signed_positive_part_bm fb cap)
  have nb : BM (fun x => -f x) := by simpa only [zero_sub] using (BM.const 0).sub fb
  have qRaw := gauge_leaf_vacuum_pullback_mean h0 (fun x => max (-f x) 0)
    (signed_positive_part_bm nb (fun x => (abs_neg _).le.trans (cap x)))
  change vac ν hraw (fun x => max (fraw x) 0) = p at pRaw
  change vac ν hraw (fun x => max (-fraw x) 0) = q at qRaw
  have paid := wilson_single_stencil_signed_remainder_gain hn hβ S padded buffer short anchor left right
      fraw fraw rb rb (fun x => cap (gaugeLeaf x)) (fun x => cap (gaugeLeaf x)) localRead finv 1
  dsimp only at paid
  rw [pRaw,qRaw] at paid
  have zero : vac ν hraw (fun x => |fraw x-fraw x|) = 0 := by simp [vac]
  have gain := paid p0 q0
  rw [zero,sub_zero] at gain
  have jump := signed_branch_common_le_read_change (ρ := ρ) readM Fbm gb (fun z => cap (gaugeLeaf (z.2 (anchor.castAdd 1))))
  have δ0 : 0 ≤ δ := mul_nonneg (mul_nonneg p0.le q0.le) (Real.exp_nonneg _)
  let c := ∫ z,|F z-U z| ∂ρ
  have dc : δ ≤ c := gain.trans jump
  have squareBound : δ^2 ≤ ∫ z,(F z-U z)^2 ∂ρ := by
    have err := Fbm.sub Ub
    obtain ⟨D,hD⟩ := err.2
    have absB : BM (fun z => |F z-U z|) := ⟨err.1.abs,D,fun z => by simpa only [abs_abs] using hD z⟩
    have sum : 0 ≤ ∫ z,(|F z-U z|-δ)^2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
    have expand (z : X) : (|F z-U z|-δ)^2 = ((F z-U z)^2-2*δ*|F z-U z|)+δ^2 := by
      rw [sub_sq,sq_abs]
      ring
    simp_rw [expand] at sum
    have intSq : Integrable (fun z => (F z-U z)^2) ρ := by simpa only [pow_two] using (err.mul err).int
    rw [integral_add (f := fun z => (F z-U z)^2-2*δ*|F z-U z|)
        (intSq.sub (absB.int.const_mul (2*δ))) (integrable_const _),
      integral_sub (f := fun z => (F z-U z)^2) (g := fun z => 2*δ*|F z-U z|)
        intSq (absB.int.const_mul (2*δ)),integral_const_mul,
      integral_const,probReal_univ,one_smul] at sum
    change 0 ≤ (∫ z,(F z-U z)^2 ∂ρ)-2*δ*c+δ^2 at sum
    nlinarith only [sum,mul_nonneg δ0 (sub_nonneg.mpr dc)]
  have fbSq : BM (fun x => f x^2) := by simpa only [pow_two] using fb.mul fb
  have rbSq : BM (fun x => fraw x^2) := by simpa only [pow_two] using rb.mul rb
  have moment := gauge_leaf_vacuum_pullback_mean h0 (fun x => f x^2) fbSq
  have sourceMoment : (∫ z,F z^2 ∂ρ) = vac θ h (fun x => f x^2) :=
    (wilson_single_history_anchor_vacuum_mean h0 (anchor.castAdd 1) rbSq).trans moment
  have finish : (∫ z,U z^2 ∂ρ) = vac θ h (fun x => f x^2) :=
    (wilson_single_history_anchor_vacuum_mean h0 (Fin.last N₀) rbSq).trans moment
  let k := gaugeLeafHeat (a := a) (n := n) β
  let G := gauge_leaf_ground_normalized (a := a) (n := n) h0
  let B := gauge_leaf_heat_bounds (a := a) (n := n) h0
  let Q := ratio θ (kpow θ k j) h
  have Qb : BM (Q f) := (B.kpow_bounds j).ratio_bm (G.kpow_ground B j).weight fb
  have half : Q f = (P^[j+1]) f := G.kpow_ratio_eq_iterate B fb j
  have twice : ((P^[2*(j+1)]) f) = Q (Q f) := by
    rw [show 2*(j+1) = (j+1)+(j+1) by omega,Function.iterate_add_apply,← half,
      ← G.kpow_ratio_eq_iterate B Qb j]
  have middle : (∫ z,F z*U z ∂ρ) = vac θ h (fun x => ((P^[j+1]) f x)^2) := by
    have e := wilson_stationary_anchor_terminal_gauge_pairing h0 L (2*(j+1)) f f fb fb
    change (∫ z,F z*U z ∂ρ) = vac θ h (fun x => f x*((P^[2*(j+1)]) f x)) at e
    rw [e,twice, G.vacuum_block_pairing B (gauge_leaf_heat_symm β) j fb Qb]
    change (vac θ h fun z => Q f z*Q f z) = _
    rw [half]
    simp only [pow_two]
  have ex (z : X) : (F z-U z)^2 = (F z^2+U z^2)-2*(F z*U z) := by ring
  have Fsq : Integrable (fun z => F z^2) ρ := by simpa only [pow_two] using (Fbm.mul Fbm).int
  have Usq : Integrable (fun z => U z^2) ρ := by simpa only [pow_two] using (Ub.mul Ub).int
  simp_rw [ex] at squareBound
  rw [integral_sub (f := fun z => F z^2+U z^2) (g := fun z => 2*(F z*U z))
      (Fsq.add Usq) ((Fbm.mul Ub).int.const_mul 2),integral_add Fsq Usq,
    integral_const_mul,sourceMoment,finish,middle] at squareBound
  linarith only [squareBound]

/-- A centered local read with a retained vacuum signal has a
positive one-tick loss, uniformly in the coupling and volume
once the original stencil fits. -/
theorem wilson_single_stencil_one_tick_loss_of_signal
    (hn : 2 ≤ n.val) {β : ℝ} (hβ : 1 ≤ β) (S : Finset (Tile a n))
    (short : 2*stencilEndCapacity a S.card 1+1 < n.val)
    (f : GaugeLeaf a n → ℝ) (fb : BM f) (cap : ∀ x, |f x| ≤ 1)
    (localRead : ∀ x y : Leaf SUtwo a n, (∀ e ∈ S, x e = y e) → f (gaugeLeaf x) = f (gaugeLeaf y))
    {η : ℝ} (η0 : 0 < η) :
    let h0 := zero_le_one.trans hβ
    let θ := gaugeLeafHaar a n
    let h := gaugeLeafGround (a := a) (n := n) h0
    let P := ratio θ (gaugeLeafHeat (a := a) (n := n) β) h
    let C := stencilEndThermalBound a S.card 1
    let floor := (η^2/4)*Real.exp (-(C/(η^2/4)))
    vac θ h f = 0 → η ≤ vac θ h (fun x => f x^2) →
    floor^2/2 ≤ vac θ h (fun x => f x^2)-vac θ h (fun x => (P f x)^2) := by
  intro h0 θ h P C floor centered signal
  let G := gauge_leaf_ground_normalized (a := a) (n := n) h0
  let ν := wilsonVacuumLaw θ h
  let _ : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  let p := vac θ h (fun x => max (f x) 0)
  let q := vac θ h (fun x => max (-f x) 0)
  let δ := p*q*Real.exp (-(C/(p*q)))
  have fbSq : BM (fun x => f x^2) := by simpa only [pow_two] using fb.mul fb
  have fp := signed_positive_part_bm fb cap
  have nb : BM (fun x => -f x) := by simpa only [zero_sub] using (BM.const 0).sub fb
  have fq := signed_positive_part_bm nb (fun x => (abs_neg _).le.trans (cap x))
  have mean : (∫ z,f z ∂ν) = 0 := (G.wilson_vacuum_integral fb).trans centered
  obtain ⟨hp,hq⟩ := signed_parts_mass_of_centered ν fb cap mean
  rw [G.wilson_vacuum_integral fbSq,G.wilson_vacuum_integral fp] at hp
  rw [G.wilson_vacuum_integral fbSq,G.wilson_vacuum_integral fq] at hq
  have halfSignal := div_le_div_of_nonneg_right signal (by norm_num : (0:ℝ) ≤ 2)
  have pFloor : η/2 ≤ p := halfSignal.trans hp
  have qFloor : η/2 ≤ q := halfSignal.trans hq
  have p0 := (half_pos η0).trans_le pFloor
  have q0 := (half_pos η0).trans_le qFloor
  have small : η^2/4 ≤ p*q := by
    calc
      _ = (η/2)*(η/2) := by ring
      _ ≤ _ := mul_le_mul pFloor qFloor (half_pos η0).le p0.le
  have C0 : 0 ≤ C := by
    have thermal0 : 0 ≤ wilsonVacuumLocalThermalConstant a := by
      unfold wilsonVacuumLocalThermalConstant
      exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    unfold C stencilEndThermalBound
    positivity
  have floorLe : floor ≤ δ := by
    unfold floor δ
    exact mul_le_mul small (Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_left C0 (by positivity) small))) (Real.exp_nonneg _) (mul_nonneg p0.le q0.le)
  have floor0 : 0 ≤ floor := by unfold floor; positivity
  have drop := wilson_single_stencil_vacuum_norm_drop hn hβ S (s := 1) (w := 1) (by decide) short 1 0
    (by decide) (by decide) (by decide) f fb cap localRead p0 q0
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ floor0 floorLe 2) (by norm_num)).trans drop

end

end Foundations.Substitutions.WilsonTick


namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- A matched occurrence has zero framed chord. -/
theorem pinned_exchange_chord_eq_zero_of_matched (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (v : PinnedLink N a n)
    (h : (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2) :
    pinnedExchangeChord p q v = 0 := by
  unfold pinnedExchangeChord
  rw [h,sub_self,norm_zero]

private theorem small_face_member_mem_support_left (j : Fin N) (f : SmallFace a n) (k : Fin 4) :
    ((j.castSucc,smallFaceMember f k) : PinnedLink N a n) ∈
      pinnedInteractionSupport (.inr (j,.inr (.inl f))) := by
  apply Finset.mem_image.mpr
  refine ⟨_,?_,rfl⟩
  change smallFaceMember f k ∈
    ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),
      (forward a f.1 f.2.val.2,f.2.val.1),(f.1,f.2.val.2)} : Finset (Tile a n))
  fin_cases k <;> simp [smallFaceMember]

private theorem small_face_member_mem_support_right (j : Fin N) (f : SmallFace a n) (k : Fin 4) :
    ((j.succ,smallFaceMember f k) : PinnedLink N a n) ∈
      pinnedInteractionSupport (.inr (j,.inr (.inr f))) := by
  apply Finset.mem_image.mpr
  refine ⟨_,?_,rfl⟩
  change smallFaceMember f k ∈
    ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),
      (forward a f.1 f.2.val.2,f.2.val.1),(f.1,f.2.val.2)} : Finset (Tile a n))
  fin_cases k <;> simp [smallFaceMember]

/-- The grouped charge of a split plaquette, with the two side sums of
actual chords. Two sides that are each covered by chords pay at most the
sum of squared chords of the members. -/
private theorem split_face_charge_le (β : ℝ) (hβ : 0 ≤ β) (inR : Fin 4 → Prop)
    [DecidablePred inR] (d : Fin 4 → ℝ) (d0 : ∀ k, 0 ≤ d k) :
    (β/2)*((∑ k : Fin 4, if inR k then d k else 0)*(∑ k : Fin 4, if inR k then 0 else d k)) ≤
      β*∑ k : Fin 4, d k^2 := by
  set x := ∑ k : Fin 4, if inR k then d k else 0
  set y := ∑ k : Fin 4, if inR k then 0 else d k
  have x0 : 0 ≤ x := Finset.sum_nonneg fun k _ => by split_ifs <;> simp [d0 k]
  have y0 : 0 ≤ y := Finset.sum_nonneg fun k _ => by split_ifs <;> simp [d0 k]
  have total : x+y = ∑ k : Fin 4, d k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have cs : (∑ k : Fin 4, d k)^2 ≤ 4*∑ k : Fin 4, d k^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := d)
    simpa using h
  have prod : x*y ≤ (x+y)^2/4 := by nlinarith [sq_nonneg (x-y)]
  have s0 : 0 ≤ ∑ k : Fin 4, d k^2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [total] at prod
  nlinarith [mul_le_mul_of_nonneg_left prod (div_nonneg hβ (by norm_num : (0:ℝ) ≤ 2))]

/-- **Coverage of one cut by actual defects.** Every straddling
interaction whose unmatched members lie on one side has zero grouped
charge, including those split only by held links. Every remaining
straddler pays at most the squared chords of its own members. -/
theorem pinned_thermal_budget_le_off_match_chords {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2)
    (vacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions R) :
    pinnedContourThermalBudget β p q R ≤
      β*∑ i ∈ pinnedCutInteractionsOffMatches H R,
        pinnedInteractionMemberSum (fun v => pinnedExchangeChord p q v^2) i := by
  classical
  let d := pinnedExchangeChord p q
  have d0 (v) : 0 ≤ d v := norm_nonneg _
  have dz (v) (hv : v ∈ H) : d v = 0 := pinned_exchange_chord_eq_zero_of_matched p q v (matched v hv)
  let term : PinnedInteraction N a n → ℝ := fun i =>
    match i with
    | .inl _ => pinnedInteractionLogCharge β p q R i
    | .inr (j,.inl e) => β*(d (j.castSucc,e)*d (j.succ,e))
    | .inr (j,.inr (.inl f)) => (β/2)*((∑ k : Fin 4, if (j.castSucc,smallFaceMember f k) ∈ R then
        d (j.castSucc,smallFaceMember f k) else 0)*(∑ k : Fin 4,
        if (j.castSucc,smallFaceMember f k) ∈ R then 0 else d (j.castSucc,smallFaceMember f k)))
    | .inr (j,.inr (.inr f)) => (β/2)*((∑ k : Fin 4, if (j.succ,smallFaceMember f k) ∈ R then
        d (j.succ,smallFaceMember f k) else 0)*(∑ k : Fin 4,
        if (j.succ,smallFaceMember f k) ∈ R then 0 else d (j.succ,smallFaceMember f k)))
  have budget : pinnedContourThermalBudget β p q R = ∑ i ∈ pinnedCutInteractions R, term i := by
    unfold pinnedContourThermalBudget
    apply Finset.sum_congr rfl
    intro i _
    rcases i with _ | ⟨j,e|f|f⟩ <;> rfl
  -- membership facts on the unmatched support
  have unm (i : PinnedInteraction N a n) (v) (hv : v ∈ pinnedInteractionSupport i) (hH : v ∉ H) :
      v ∈ pinnedUnmatchedSupport H i := Finset.mem_sdiff.mpr ⟨hv,hH⟩
  have zero (i) (hi : i ∈ pinnedCutInteractions R) (off : i ∉ pinnedCutInteractionsOffMatches H R) :
      term i = 0 := by
    have mono : (∀ x ∈ pinnedUnmatchedSupport H i, x ∉ R) ∨ (∀ y ∈ pinnedUnmatchedSupport H i, y ∈ R) := by
      by_contra h
      push Not at h
      obtain ⟨⟨x,hx,xin⟩,⟨y,hy,yout⟩⟩ := h
      exact off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx,xin⟩,y,hy,yout⟩)
    rcases i with _ | ⟨j,e|f|f⟩
    · exact (vacuum hi).elim
    · obtain ⟨_,⟨u,hu,uin⟩,w,hw,wout⟩ := Finset.mem_filter.mp hi
      have supp (v) (hv : v ∈ pinnedInteractionSupport (.inr (j,.inl e) : PinnedInteraction N a n)) :
          v = (j.castSucc,e) ∨ v = (j.succ,e) := by simpa [pinnedInteractionSupport] using hv
      have s0 : ((j.castSucc,e) : PinnedLink N a n) ∈ pinnedInteractionSupport (.inr (j,.inl e)) := by
        simp [pinnedInteractionSupport]
      have s1 : ((j.succ,e) : PinnedLink N a n) ∈ pinnedInteractionSupport (.inr (j,.inl e)) := by
        simp [pinnedInteractionSupport]
      show β*(d (j.castSucc,e)*d (j.succ,e)) = 0
      -- one endpoint is in R and the other is not; the unmatched one on a single side is held
      by_cases h0 : (j.castSucc,e) ∈ H
      · rw [dz _ h0]; ring
      by_cases h1 : (j.succ,e) ∈ H
      · rw [dz _ h1]; ring
      exfalso
      rcases mono with allOut | allIn
      · rcases supp u hu with rfl | rfl
        · exact allOut _ (unm _ _ s0 h0) uin
        · exact allOut _ (unm _ _ s1 h1) uin
      · rcases supp w hw with rfl | rfl
        · exact wout (allIn _ (unm _ _ s0 h0))
        · exact wout (allIn _ (unm _ _ s1 h1))
    · show (β/2)*((∑ k : Fin 4, if (j.castSucc,smallFaceMember f k) ∈ R then
        d (j.castSucc,smallFaceMember f k) else 0)*(∑ k : Fin 4,
        if (j.castSucc,smallFaceMember f k) ∈ R then 0 else d (j.castSucc,smallFaceMember f k))) = 0
      have mem := small_face_member_mem_support_left j f
      rcases mono with allOut | allIn
      · have h : (∑ k : Fin 4, if (j.castSucc,smallFaceMember f k) ∈ R then
            d (j.castSucc,smallFaceMember f k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hk
          · by_cases hH : (j.castSucc,smallFaceMember f k) ∈ H
            · exact dz _ hH
            · exact (allOut _ (unm _ _ (mem k) hH) hk).elim
          · rfl
        rw [h]; ring
      · have h : (∑ k : Fin 4, if (j.castSucc,smallFaceMember f k) ∈ R then 0 else
            d (j.castSucc,smallFaceMember f k)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hk
          · rfl
          · by_cases hH : (j.castSucc,smallFaceMember f k) ∈ H
            · exact dz _ hH
            · exact (hk (allIn _ (unm _ _ (mem k) hH))).elim
        rw [h]; ring
    · show (β/2)*((∑ k : Fin 4, if (j.succ,smallFaceMember f k) ∈ R then
        d (j.succ,smallFaceMember f k) else 0)*(∑ k : Fin 4,
        if (j.succ,smallFaceMember f k) ∈ R then 0 else d (j.succ,smallFaceMember f k))) = 0
      have mem := small_face_member_mem_support_right j f
      rcases mono with allOut | allIn
      · have h : (∑ k : Fin 4, if (j.succ,smallFaceMember f k) ∈ R then
            d (j.succ,smallFaceMember f k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hk
          · by_cases hH : (j.succ,smallFaceMember f k) ∈ H
            · exact dz _ hH
            · exact (allOut _ (unm _ _ (mem k) hH) hk).elim
          · rfl
        rw [h]; ring
      · have h : (∑ k : Fin 4, if (j.succ,smallFaceMember f k) ∈ R then 0 else
            d (j.succ,smallFaceMember f k)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hk
          · rfl
          · by_cases hH : (j.succ,smallFaceMember f k) ∈ H
            · exact dz _ hH
            · exact (hk (allIn _ (unm _ _ (mem k) hH))).elim
        rw [h]; ring
  have each (i) (hi : i ∈ pinnedCutInteractionsOffMatches H R) :
      term i ≤ β*pinnedInteractionMemberSum (fun v => d v^2) i := by
    have hc := pinned_cut_off_matches_subset H R hi
    rcases i with _ | ⟨j,e|f|f⟩
    · exact (vacuum hc).elim
    · show β*(d (j.castSucc,e)*d (j.succ,e)) ≤ β*(d (j.castSucc,e)^2+d (j.succ,e)^2)
      apply mul_le_mul_of_nonneg_left _ hβ
      nlinarith [sq_nonneg (d (j.castSucc,e)-d (j.succ,e)),d0 (j.castSucc,e),d0 (j.succ,e)]
    · exact split_face_charge_le β hβ (fun k => (j.castSucc,smallFaceMember f k) ∈ R)
        (fun k => d (j.castSucc,smallFaceMember f k)) (fun k => d0 _)
    · exact split_face_charge_le β hβ (fun k => (j.succ,smallFaceMember f k) ∈ R)
        (fun k => d (j.succ,smallFaceMember f k)) (fun k => d0 _)
  rw [budget,← Finset.sum_subset (pinned_cut_off_matches_subset H R) (fun i hi off => zero i hi off),
    Finset.mul_sum]
  exact Finset.sum_le_sum each

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- **The full parity roster is covered by actual defects.**
In the held frame, the complete odd exchange of the native sweep has
signed action equal to the sum of the stage actions. Each stage pays only
its own off-match straddlers, and these are disjoint across stages.
Their union is the off-match straddler set of the parity mask itself,
including every exterior face. Each roster face pays the squared framed
chords of its own members. Held members and one-sided faces pay zero. -/
theorem native_parity_action_le_roster_chords {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (source : Finset (PinnedLink N a n)) (M : ℕ)
    (safe : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers source M)
    (top : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers source M)
    (z : PairedHistory N a n) :
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let R := nativeFreeLayerCut H source
    let w := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
    |heldFramedMaskAction β H U (heldCutParity R M) z| ≤
      β*∑ i ∈ pinnedCutInteractionsOffMatches H (heldCutParity R M),
        pinnedInteractionMemberSum (fun v => pinnedExchangeChord w.1 w.2 v^2) i := by
  classical
  intro H U R w
  let A := heldFramedMaskAction β H U
  have dis (k : ℕ) : Disjoint (R k) H :=
    Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2
  have inLayer (k : ℕ) (hk : k < M) (v) (hv : v ∈ R k) : v ∈ pinnedContourLayers source M :=
    pinned_contour_layers_mono source hk.le (Finset.mem_sdiff.mp hv).1
  have free (k : ℕ) (hk : k < M) (e : Tile a n) : (0,e) ∉ R k := fun hv => safe e (inLayer k hk _ hv)
  have matched : ∀ v ∈ H, (pinnedHistoryLink w.1 w.2 v).1 = (pinnedHistoryLink w.1 w.2 v).2 :=
    fun v hv => F.frameSupport_agrees z v hv
  have earlier (i k : ℕ) (hi : i < k) (hk : k < M) (y : PairedHistory N a n) :
      A (R i) (exchangeHeldFramedLinks H U (R k) y) = A (R i) y :=
    held_framed_layer_action_fixed_by_later_cut H source (R k) U hi Finset.Subset.rfl
      (free k hk) (dis k) y (F.frameSupport_agrees y)
  have parity := held_framed_ordered_action_eq_parity hβ H U R M (fun k _ => dis k) free earlier z
  -- each stage pays its own off-match straddlers
  have stage (k : ℕ) (hk : k ∈ Finset.range M) :
      |A (R k) z| ≤ β*∑ i ∈ pinnedCutInteractionsOffMatches H (R k),
        pinnedInteractionMemberSum (fun v => pinnedExchangeChord w.1 w.2 v^2) i := by
    have hk' := Finset.mem_range.mp hk
    have nonparent : Disjoint (R k) (pinnedDisagreement N w.1) := by
      apply Finset.disjoint_left.mpr
      rintro ⟨j,e⟩ he hj
      have eq : j = 0 := ((Finset.mem_filter.mp hj).2).1
      exact free k hk' e (eq ▸ he)
    have vac : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions (R k) := by
      intro h
      obtain ⟨_,⟨u,hu,uin⟩,_⟩ := Finset.mem_filter.mp h
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
      exact top e (inLayer k hk' _ uin)
    change |pinnedContourLogAction β w.1 w.2 (R k)| ≤ _
    exact (pinned_abs_contour_log_action_le_thermal_budget hβ w.1 w.2 (R k) nonparent vac).trans
      (pinned_thermal_budget_le_off_match_chords hβ w.1 w.2 H (R k) matched vac)
  -- the stage rosters are disjoint and their union is the parity roster
  have apart : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
      (fun k => pinnedCutInteractionsOffMatches H (R k)) := by
    intro i _ j _ ne
    have h := native_ambient_relative_straddlers_disjoint H source (fun _ => ∅) (fun _ => ∅)
      (fun _ => Finset.Subset.rfl) i j ne
    rw [Finset.union_empty] at h
    simp only [show (∅ : Finset (PinnedLink N a n)) = ⊥ from rfl,symmDiff_bot] at h
    exact h
  have union : pinnedCutInteractionsOffMatches H (heldCutParity R M) =
      (Finset.range M).biUnion (fun k => pinnedCutInteractionsOffMatches H (R k)) :=
    native_parity_straddlers_eq_union H source M
  show |heldFramedMaskAction β H U (heldCutParity R M) z| ≤ _
  rw [parity,union,Finset.sum_biUnion apart,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum stage)

/-- **Signed exterior action estimate on the original stationary pair
law.** The mean absolute action of the complete parity exchange is at
most the coupling times the mean squared framed chords over the members
of the actual parity roster. The roster contains the exterior
straddlers of every stage. -/
theorem native_parity_action_mean_le_roster_chords {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (source : Finset (PinnedLink N a n)) (M : ℕ)
    (safe : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers source M)
    (top : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers source M) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let R := nativeFreeLayerCut H source
    let c (v : PinnedLink N a n) (z : PairedHistory N a n) := (framedMaskChord H Finset.univ U v z)^2
    (∫ z,|heldFramedMaskAction β H U (heldCutParity R M) z| ∂μ) ≤
      β*∑ i ∈ pinnedCutInteractionsOffMatches H (heldCutParity R M),
        ∫ z,pinnedInteractionMemberSum (fun v => c v z) i ∂μ := by
  intro μ H U R c
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have Um := F.onFrameSupport.continuous_frame.measurable
  have cb (v : PinnedLink N a n) : BM (c v) := framed_mask_chord_sq_bm H Finset.univ U Um v
  have mi (i : PinnedInteraction N a n) : Integrable (fun z => pinnedInteractionMemberSum (fun v => c v z) i) μ := by
    rcases i with _ | ⟨j,e|f|f⟩
    · exact integrable_const (0:ℝ)
    · exact (cb _).int.add (cb _).int
    · exact integrable_finsetSum _ fun k _ => (cb _).int
    · exact integrable_finsetSum _ fun k _ => (cb _).int
  have point (z : PairedHistory N a n) :
      |heldFramedMaskAction β H U (heldCutParity R M) z| ≤
        β*∑ i ∈ pinnedCutInteractionsOffMatches H (heldCutParity R M),
          pinnedInteractionMemberSum (fun v => c v z) i := by
    have h := native_parity_action_le_roster_chords hβ F source M safe top z
    have same (v : PinnedLink N a n) :
        c v z = pinnedExchangeChord
          (repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z).1
          (repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z).2 v^2 := by
      simp [c,framedMaskChord]
    simp_rw [same]
    exact h
  have ab := (held_framed_mask_action_bm hβ H U Um (heldCutParity R M))
  have absI : Integrable (fun z => |heldFramedMaskAction β H U (heldCutParity R M) z|) μ := ab.int.abs
  have rhsI : Integrable (fun z => β*∑ i ∈ pinnedCutInteractionsOffMatches H (heldCutParity R M),
      pinnedInteractionMemberSum (fun v => c v z) i) μ :=
    (integrable_finsetSum _ fun i _ => mi i).const_mul β
  refine (integral_mono absI rhsI point).trans_eq ?_
  rw [integral_const_mul,integral_finset_sum _ fun i _ => mi i]

/-- **Mass-gap consequence (logarithmic).** The covered roster energy,
divided by the number of native stages, is the constant in the
logarithmic survival bound of the complete native sweep. -/
theorem native_survival_le_logarithmic_of_roster_chords {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (source : Finset (PinnedLink N a n)) {M : ℕ} (many : 0 < M)
    (safe : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers source M)
    (top : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers source M) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let R := nativeFreeLayerCut H source
    let A := heldFramedMaskAction β H U
    let c (v : PinnedLink N a n) (z : PairedHistory N a n) := (framedMaskChord H Finset.univ U v z)^2
    let C := β*(∑ i ∈ pinnedCutInteractionsOffMatches H (heldCutParity R M),
        ∫ z,pinnedInteractionMemberSum (fun v => c v z) i ∂μ)/(M:ℝ)
    (∫ z,∏ k ∈ Finset.range M,|contourOdds (A (R k) z)| ∂μ) ≤
      (1+C+2*Real.exp (-1))/(2+Real.log (M:ℝ)) := by
  intro μ H U R A c C
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have Um := F.onFrameSupport.continuous_frame.measurable
  have mean := native_parity_action_mean_le_roster_chords hβ F source M safe top
  have ab := held_framed_mask_action_bm hβ H U Um (heldCutParity R M)
  have signed : (∫ z,A (heldCutParity R M) z ∂μ) ≤ C*(M:ℝ) := by
    have pos : (0:ℝ) < M := Nat.cast_pos.mpr many
    refine (integral_mono ab.int ab.int.abs (fun z => le_abs_self _)).trans (mean.trans_eq ?_)
    exact (div_mul_cancel₀ _ pos.ne').symm
  exact native_survival_le_logarithmic_of_signed_parity_budget hβ F source many safe signed

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- The unmatched members of a roster: every link that can carry a
real defect for some straddler of the cut. -/
def rosterDefects (H A : Finset (PinnedLink N a n)) : Finset (PinnedLink N a n) :=
  (pinnedCutInteractionsOffMatches H A).biUnion (pinnedUnmatchedSupport H)

/-- **Multiplicity of the covering map.** Every roster face is charged
to its own unmatched members, at most four times each. Each defect is
shared by at most the incident capacity of roster faces. Held members
carry no charge. -/
theorem roster_member_sum_le_defects (H A : Finset (PinnedLink N a n))
    (vacuum : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions A)
    (c : PinnedLink N a n → ℝ) (c0 : ∀ v, 0 ≤ c v) (held : ∀ v ∈ H, c v = 0) :
    (∑ i ∈ pinnedCutInteractionsOffMatches H A, pinnedInteractionMemberSum c i) ≤
      4*(pinnedIncidentCapacity a:ℝ)*∑ v ∈ rosterDefects H A, c v := by
  classical
  let S := pinnedCutInteractionsOffMatches H A
  let T := pinnedUnmatchedSupport (N := N) (a := a) (n := n) H
  have slot (i : PinnedInteraction N a n) (v) (hv : v ∈ pinnedInteractionSupport i) :
      c v ≤ ∑ u ∈ T i, c u := by
    by_cases hH : v ∈ H
    · rw [held v hH]; exact Finset.sum_nonneg fun u _ => c0 u
    · exact Finset.single_le_sum (fun u _ => c0 u) (Finset.mem_sdiff.mpr ⟨hv,hH⟩)
  have face (i) (hi : i ∈ S) : pinnedInteractionMemberSum c i ≤ 4*∑ u ∈ T i, c u := by
    have hT : 0 ≤ ∑ u ∈ T i, c u := Finset.sum_nonneg fun u _ => c0 u
    rcases i with _ | ⟨j,e|f|f⟩
    · exact (vacuum (pinned_cut_off_matches_subset H A hi)).elim
    · have s0 := slot (.inr (j,.inl e)) (j.castSucc,e) (by simp [pinnedInteractionSupport])
      have s1 := slot (.inr (j,.inl e)) (j.succ,e) (by simp [pinnedInteractionSupport])
      show c (j.castSucc,e)+c (j.succ,e) ≤ _
      linarith
    · show ∑ k : Fin 4, c (j.castSucc,smallFaceMember f k) ≤ _
      calc _ ≤ ∑ _k : Fin 4, ∑ u ∈ T (.inr (j,.inr (.inl f))), c u :=
            Finset.sum_le_sum fun k _ => slot (.inr (j,.inr (.inl f))) _
              (small_face_member_mem_support_left j f k)
        _ = _ := by simp
    · show ∑ k : Fin 4, c (j.succ,smallFaceMember f k) ≤ _
      calc _ ≤ ∑ _k : Fin 4, ∑ u ∈ T (.inr (j,.inr (.inr f))), c u :=
            Finset.sum_le_sum fun k _ => slot (.inr (j,.inr (.inr f))) _
              (small_face_member_mem_support_right j f k)
        _ = _ := by simp
  have swap : (∑ i ∈ S, ∑ u ∈ T i, c u) =
      ∑ v ∈ rosterDefects H A, ∑ _i ∈ S.filter (fun i => v ∈ T i), c v := by
    apply Finset.sum_comm'
    intro i v
    constructor
    · rintro ⟨hi,hv⟩
      exact ⟨Finset.mem_filter.mpr ⟨hi,hv⟩,Finset.mem_biUnion.mpr ⟨i,hi,hv⟩⟩
    · rintro ⟨hf,_⟩
      exact ⟨(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2⟩
  have mult (v) : ((S.filter fun i => v ∈ T i).card : ℝ) ≤ pinnedIncidentCapacity a := by
    have sub : S.filter (fun i => v ∈ T i) ⊆ (pinnedCutInteractions A).filter
        (fun k => ∃ u ∈ pinnedInteractionSupport k, u ∈ ({v} : Finset (PinnedLink N a n))) := by
      intro i hi
      obtain ⟨hS,hv⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨pinned_cut_off_matches_subset H A hS,
        v,(Finset.mem_sdiff.mp hv).1,Finset.mem_singleton_self v⟩
    have h := (Finset.card_le_card sub).trans (pinned_incident_interactions_card A {v} vacuum)
    rw [Finset.card_singleton,one_mul] at h
    exact_mod_cast h
  calc (∑ i ∈ S, pinnedInteractionMemberSum c i) ≤ ∑ i ∈ S, 4*∑ u ∈ T i, c u :=
        Finset.sum_le_sum face
    _ = 4*∑ v ∈ rosterDefects H A, ((S.filter fun i => v ∈ T i).card:ℝ)*c v := by
        rw [← Finset.mul_sum,swap]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 4*∑ v ∈ rosterDefects H A, (pinnedIncidentCapacity a:ℝ)*c v := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (mult v) (c0 v)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **Defect form of the complete parity estimate.** Only the unmatched
members of the parity roster carry charge, each with bounded
multiplicity, on the original stationary pair law. -/
theorem native_parity_action_mean_le_defects {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (source : Finset (PinnedLink N a n)) (M : ℕ)
    (safe : ∀ e : Tile a n, (0,e) ∉ pinnedContourLayers source M)
    (top : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers source M) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let H := F.frameSupport
    let U := F.onFrameSupport.frame
    let P := heldCutParity (nativeFreeLayerCut H source) M
    (∫ z,|heldFramedMaskAction β H U P z| ∂μ) ≤
      4*β*(pinnedIncidentCapacity a:ℝ)*
        ∑ v ∈ rosterDefects H P, ∫ z,(framedMaskChord H Finset.univ U v z)^2 ∂μ := by
  classical
  intro μ H U P
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have Um := F.onFrameSupport.continuous_frame.measurable
  let c (v : PinnedLink N a n) (z : PairedHistory N a n) := (framedMaskChord H Finset.univ U v z)^2
  have cb (v) : BM (c v) := framed_mask_chord_sq_bm H Finset.univ U Um v
  have vac : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions P := by
    intro h
    obtain ⟨_,⟨u,hu,uin⟩,_⟩ := Finset.mem_filter.mp h
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
    have sub : ∀ k ≤ M, heldCutParity (nativeFreeLayerCut H source) k ⊆ pinnedContourLayers source M := by
      intro k
      induction k with
      | zero => intro _; simp [heldCutParity]
      | succ k ih =>
        intro hk
        refine Finset.symmDiff_subset_union.trans (Finset.union_subset (ih (by omega)) ?_)
        exact Finset.sdiff_subset.trans (pinned_contour_layers_mono source (by omega))
    exact top e (sub M le_rfl uin)
  have mean := native_parity_action_mean_le_roster_chords hβ F source M safe top
  have point (z : PairedHistory N a n) := roster_member_sum_le_defects H P vac (fun v => c v z)
    (fun v => sq_nonneg _) (fun v hv => by
      have m := F.frameSupport_agrees z v hv
      have hz := pinned_exchange_chord_eq_zero_of_matched _ _ v m
      show (framedMaskChord H Finset.univ U v z)^2 = 0
      unfold framedMaskChord
      rw [if_pos (Finset.mem_univ v)]
      rw [hz]
      norm_num)
  have mi (i : PinnedInteraction N a n) : Integrable (fun z => pinnedInteractionMemberSum (fun v => c v z) i) μ := by
    rcases i with _ | ⟨j,e|f|f⟩
    · exact integrable_const (0:ℝ)
    · exact (cb _).int.add (cb _).int
    · exact integrable_finsetSum _ fun k _ => (cb _).int
    · exact integrable_finsetSum _ fun k _ => (cb _).int
  have rhs := integral_mono (integrable_finsetSum _ fun i _ => mi i)
    ((integrable_finsetSum _ fun v _ => (cb v).int).const_mul (4*(pinnedIncidentCapacity a:ℝ))) point
  rw [integral_finset_sum _ fun i _ => mi i,integral_const_mul,
    integral_finset_sum _ fun v _ => (cb v).int] at rhs
  refine mean.trans ?_
  calc β*∑ i ∈ pinnedCutInteractionsOffMatches H P,
        ∫ z,pinnedInteractionMemberSum (fun v => c v z) i ∂μ
      ≤ β*(4*(pinnedIncidentCapacity a:ℝ)*∑ v ∈ rosterDefects H P, ∫ z,c v z ∂μ) :=
        mul_le_mul_of_nonneg_left rhs hβ
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick


namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-! ### Grouped charges and rebasing of closed members -/

private theorem quaternion_abs_re_le_norm (Q : ℍ[ℝ]) : |Q.re| ≤ ‖Q‖ := by
  have h := abs_real_inner_le_norm Q 1
  simpa [Quaternion.inner_def] using h

private theorem star_mul_unit {S : ℍ[ℝ]} (hS : ‖S‖ = 1) : star S*S = 1 := by
  rw [Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,hS]
  simp

/-- Four-term trace difference of two contiguous colour blocks. -/
theorem grouped_block_charge (A₁ A₂ B₁ B₂ : ℍ[ℝ]) :
    (A₁*B₁).re+(A₂*B₂).re-(A₂*B₁).re-(A₁*B₂).re = ((A₁-A₂)*(B₁-B₂)).re := by
  simp only [sub_mul,mul_sub,Quaternion.re_sub]
  ring

/-- **Rebasing a closed member.** Moving both based products to a new
basepoint along a common held connector does not change the grouped
charge: the connector cancels by simultaneous conjugation and the cyclic
trace. -/
theorem grouped_charge_rebase (A₁ A₂ B₁ B₂ T S : ℍ[ℝ]) (hT : ‖T‖ = 1) (hS : ‖S‖ = 1) :
    ((T*A₁*star S-T*A₂*star S)*(S*B₁*star T-S*B₂*star T)).re = ((A₁-A₂)*(B₁-B₂)).re := by
  have e : (T*A₁*star S-T*A₂*star S)*(S*B₁*star T-S*B₂*star T) =
      T*((A₁-A₂)*(star S*S)*(B₁-B₂))*star T := by noncomm_ring
  rw [e,star_mul_unit hS,mul_one,Orient.re_cyc,← mul_assoc,star_mul_unit hT,one_mul]

/-- Quaternion algebra only: replacing a common left factor by two different
unit factors changes a grouped real part by at most the difference of the
factors times the other factor. No paths are supplied here. -/
theorem grouped_charge_connector_defect (A₁ A₂ X T₁ T₂ : ℍ[ℝ]) (hA : ‖A₂‖ = 1) :
    |((T₁*A₁-T₂*A₂)*X).re-((T₁*(A₁-A₂))*X).re| ≤ ‖T₁-T₂‖*‖X‖ := by
  have e : (T₁*A₁-T₂*A₂)*X-(T₁*(A₁-A₂))*X = (T₁-T₂)*A₂*X := by noncomm_ring
  rw [← Quaternion.re_sub,e]
  refine (quaternion_abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,hA,mul_one]

/-- The chord of two link values is the price of their relative transport. -/
theorem lift_chord_sq_eq_price (x y : SUtwo.El) :
    ‖(Orient.lift y : ℍ[ℝ])-(Orient.lift x : ℍ[ℝ])‖^2 = 2*SUtwo.price (x*y⁻¹) := by
  rw [← Orient.lift_sub_one_sq,Orient.lift_mul,Orient.lift_inv]
  have hy := Orient.lift_norm y
  have e : (Orient.lift x : ℍ[ℝ])*star (Orient.lift y : ℍ[ℝ])-1 =
      ((Orient.lift x : ℍ[ℝ])-(Orient.lift y : ℍ[ℝ]))*star (Orient.lift y : ℍ[ℝ]) := by
    have u : (Orient.lift y : ℍ[ℝ])*star (Orient.lift y : ℍ[ℝ]) = 1 := by
      rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,hy]; simp
    rw [sub_mul,u]
  rw [e,norm_mul,_root_.norm_star,hy,mul_one,norm_sub_rev]

/-- Polarization of one temporal straddler: β/2 times the endpoint
discrepancy energies minus β/2 times the increment energy. The increment is
bounded by the native temporal plaquette prices, giving a termwise
two-sided inequality. -/
theorem pinned_temporal_charge_two_sided {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (R : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n)
    (cross : ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R)) :
    let i : PinnedInteraction N a n := .inr (j,.inl e)
    let E := pinnedInteractionMemberSum (fun v => pinnedExchangeChord p q v^2) i
    β/2*E-2*β*pinnedPairPlaquettePrice p q i ≤ pinnedInteractionLogCharge β p q R i ∧
      pinnedInteractionLogCharge β p q R i ≤ β/2*E := by
  intro i E
  let x := pinnedHistoryLink p q (j.castSucc,e)
  let y := pinnedHistoryLink p q (j.succ,e)
  let D₀ : ℍ[ℝ] := (Orient.lift x.1 : ℍ[ℝ])-Orient.lift x.2
  let D₁ : ℍ[ℝ] := (Orient.lift y.1 : ℍ[ℝ])-Orient.lift y.2
  have charge : pinnedInteractionLogCharge β p q R i = β*inner ℝ D₀ D₁ := by
    rw [pinned_temporal_log_charge_of_crossing β p q R j e cross,pinned_plaquette_crossing_inner]
  have c₀ : pinnedExchangeChord p q (j.castSucc,e) = ‖D₀‖ := by
    unfold pinnedExchangeChord; exact norm_sub_rev _ _
  have c₁ : pinnedExchangeChord p q (j.succ,e) = ‖D₁‖ := by
    unfold pinnedExchangeChord; exact norm_sub_rev _ _
  have hE : E = ‖D₀‖^2+‖D₁‖^2 := by
    show pinnedExchangeChord p q (j.castSucc,e)^2+pinnedExchangeChord p q (j.succ,e)^2 = _
    rw [c₀,c₁]
  have polar : inner ℝ D₀ D₁ = (‖D₀‖^2+‖D₁‖^2-‖D₁-D₀‖^2)/2 := by
    have h := norm_sub_sq_real D₁ D₀
    have c := real_inner_comm D₀ D₁
    linarith
  have incr : ‖D₁-D₀‖^2 ≤ 4*pinnedPairPlaquettePrice p q i := by
    set s := (Orient.lift y.1 : ℍ[ℝ])-Orient.lift x.1
    set t := (Orient.lift y.2 : ℍ[ℝ])-Orient.lift x.2
    have split : D₁-D₀ = s-t := by simp only [D₀,D₁,s,t]; abel
    have s₁ : ‖s‖^2 = 2*SUtwo.price (x.1*y.1⁻¹) := lift_chord_sq_eq_price x.1 y.1
    have s₂ : ‖t‖^2 = 2*SUtwo.price (x.2*y.2⁻¹) := lift_chord_sq_eq_price x.2 y.2
    have tri := norm_sub_le s t
    have price : pinnedPairPlaquettePrice p q i = SUtwo.price (x.1*y.1⁻¹)+SUtwo.price (x.2*y.2⁻¹) := rfl
    rw [split,price]
    nlinarith [sq_nonneg (‖s‖-‖t‖),norm_nonneg (s-t),norm_nonneg s,norm_nonneg t]
  rw [charge,polar,hE]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left incr hβ]
  · nlinarith [mul_nonneg hβ (sq_nonneg ‖D₁-D₀‖)]

open Classical in
/-- The temporal members of an interaction set. -/
def pinnedTemporalPart (S : Finset (PinnedInteraction N a n)) : Finset (PinnedInteraction N a n) :=
  S.filter fun i => ∃ (j : Fin N) (e : Tile a n), i = .inr (j,.inl e)

/-- Termwise two-sided inequality for the temporal straddlers of a roster.
Each signed charge lies between its endpoint chord energy and that energy
minus twice the temporal plaquette prices. This is an inequality per face;
it does not determine the sign of the assembled roster sum or measure its
cancellation, and it says nothing about the spatial charges. -/
theorem pinned_temporal_roster_signed_two_sided {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (H R : Finset (PinnedLink N a n)) (S : Finset (PinnedInteraction N a n))
    (sub : S ⊆ pinnedCutInteractionsOffMatches H R) :
    let T := pinnedTemporalPart S
    let c (v : PinnedLink N a n) := pinnedExchangeChord p q v^2
    β/2*(∑ i ∈ T,pinnedInteractionMemberSum c i)-2*β*(∑ i ∈ T,pinnedPairPlaquettePrice p q i) ≤
        ∑ i ∈ T,pinnedInteractionLogCharge β p q R i ∧
      (∑ i ∈ T,pinnedInteractionLogCharge β p q R i) ≤ β/2*∑ i ∈ T,pinnedInteractionMemberSum c i := by
  classical
  intro T c
  have each (i) (hi : i ∈ T) :
      β/2*pinnedInteractionMemberSum c i-2*β*pinnedPairPlaquettePrice p q i ≤
          pinnedInteractionLogCharge β p q R i ∧
        pinnedInteractionLogCharge β p q R i ≤ β/2*pinnedInteractionMemberSum c i := by
    obtain ⟨hS,j,e,rfl⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,⟨u,hu,uin⟩,w,hw,wout⟩ := Finset.mem_filter.mp (sub hS)
    have supp (v) (hv : v ∈ pinnedUnmatchedSupport H (.inr (j,.inl e) : PinnedInteraction N a n)) :
        v = (j.castSucc,e) ∨ v = (j.succ,e) := by
      have := (Finset.mem_sdiff.mp hv).1
      simpa [pinnedInteractionSupport] using this
    have cross : ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R) := by
      rcases supp u hu with hu' | hu' <;> rcases supp w hw with hw' | hw' <;> subst hu' <;> subst hw'
      · exact (wout uin).elim
      · exact ⟨fun _ => wout,fun _ => uin⟩
      · exact ⟨fun h => (wout h).elim,fun h => (h uin).elim⟩
      · exact (wout uin).elim
    exact pinned_temporal_charge_two_sided hβ p q R j e cross
  constructor
  · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i hi => (each i hi).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (each i hi).2

end

end Foundations.Substitutions.WilsonTick


namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-! ### The face-to-return map of the held forest

The frame of a held forest is `u = T₂⁻¹ T₁`, built from the actual forest
transports `T₁, T₂` of the two sheets. Repainting the framed history by
the common thread `T₁` rebases sheet `s` by its own transport `T_s`.
Every link then reads its actual closed return through the forest on its
own sheet, and every tree link reads `1` on both sheets. The common
repaint is a simultaneous gauge transformation of the two sheets, so
every mixed-minus-native charge is unchanged, for every colouring. -/

/-- Repaint both sheets of a slice pair by the same thread. -/
def commonRepaintPair (g : Thread SUtwo a n) (p : WilsonSlicePair a n) : WilsonSlicePair a n :=
  (repaint a p.1 g,repaint a p.2 g)

/-- Repaint both sheets of a paired history by the same thread. -/
def commonRepaintHistory (g : Thread SUtwo a n) (w : PairedHistory N a n) : PairedHistory N a n :=
  (commonRepaintPair g w.1,fun j => commonRepaintPair g (w.2 j))

theorem common_repaint_link (g : Thread SUtwo a n) (w : PairedHistory N a n) (v : PinnedLink N a n) :
    pinnedHistoryLink (commonRepaintHistory g w).1 (commonRepaintHistory g w).2 v =
      (g v.2.1*(pinnedHistoryLink w.1 w.2 v).1*(g (forward a v.2.1 v.2.2))⁻¹,
        g v.2.1*(pinnedHistoryLink w.1 w.2 v).2*(g (forward a v.2.1 v.2.2))⁻¹) := by
  rcases v with ⟨t,e⟩
  induction t using Fin.cases <;> rfl

private def colorRead (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (η : PinnedLink N a n → Bool) (t : Fin (N+1)) : Leaf SUtwo a n :=
  fun e => if η (t,e) then (pinnedHistoryLink p q (t,e)).2 else (pinnedHistoryLink p q (t,e)).1

private theorem color_read_common_repaint (g : Thread SUtwo a n) (w : PairedHistory N a n)
    (η : PinnedLink N a n → Bool) (t : Fin (N+1)) :
    colorRead (commonRepaintHistory g w).1 (commonRepaintHistory g w).2 η t =
      repaint a (colorRead w.1 w.2 η t) g := by
  funext e
  simp only [colorRead,common_repaint_link,repaint]
  split_ifs <;> rfl

private theorem small_loop_repaint_conj (g : Thread SUtwo a n) (Z : Leaf SUtwo a n) (f : SmallFace a n) :
    SUtwo.price (smallLoop a (repaint a Z g) f) = SUtwo.price (smallLoop a Z f) := by
  rcases f with ⟨x,⟨⟨b,c⟩,hbc⟩⟩
  have comm : forward a (forward a x b) c = forward a (forward a x c) b := by
    unfold forward
    abel
  rw [show smallLoop a (repaint a Z g) (x,⟨(b,c),hbc⟩) =
      g x * smallLoop a Z (x,⟨(b,c),hbc⟩) * (g x)⁻¹ by
    simp [smallLoop,repaint,comm,mul_assoc], SUtwo.price_conj]

/-- **Exact common-connector cancellation.** A simultaneous repaint of the
two sheets leaves every non-vacuum mixed-minus-native charge unchanged, for
every cut and every interaction (temporal and both spatial half weights,
including alternating colourings and held members). -/
theorem pinned_log_charge_common_repaint (β : ℝ) (g : Thread SUtwo a n)
    (w : PairedHistory N a n) (R : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n)
    (nv : i ≠ .inl ()) :
    pinnedInteractionLogCharge β (commonRepaintHistory g w).1 (commonRepaintHistory g w).2 R i =
      pinnedInteractionLogCharge β w.1 w.2 R i := by
  let w' := commonRepaintHistory g w
  have fac (η : PinnedLink N a n → Bool) :
      pinnedPairFactor β w'.1 w'.2 i η = pinnedPairFactor β w.1 w.2 i η := by
    have cr (θ : PinnedLink N a n → Bool) (t : Fin (N+1)) :=
      color_read_common_repaint g w θ t
    rcases i with u | ⟨j,e|f|f⟩
    · exact (nv (by cases u; rfl)).elim
    · show Real.exp (-β*SUtwo.price (colorRead w'.1 w'.2 η j.castSucc e*
            (colorRead w'.1 w'.2 η j.succ e)⁻¹))*
          Real.exp (-β*SUtwo.price (colorRead w'.1 w'.2 (fun v => !η v) j.castSucc e*
            (colorRead w'.1 w'.2 (fun v => !η v) j.succ e)⁻¹)) =
        Real.exp (-β*SUtwo.price (colorRead w.1 w.2 η j.castSucc e*
            (colorRead w.1 w.2 η j.succ e)⁻¹))*
          Real.exp (-β*SUtwo.price (colorRead w.1 w.2 (fun v => !η v) j.castSucc e*
            (colorRead w.1 w.2 (fun v => !η v) j.succ e)⁻¹))
      have temp (θ : PinnedLink N a n → Bool) :
          SUtwo.price (colorRead w'.1 w'.2 θ j.castSucc e*(colorRead w'.1 w'.2 θ j.succ e)⁻¹) =
            SUtwo.price (colorRead w.1 w.2 θ j.castSucc e*(colorRead w.1 w.2 θ j.succ e)⁻¹) := by
        rw [cr θ j.castSucc,cr θ j.succ]
        simp only [repaint]
        rw [show g e.1*colorRead w.1 w.2 θ j.castSucc e*(g (forward a e.1 e.2))⁻¹*
            (g e.1*colorRead w.1 w.2 θ j.succ e*(g (forward a e.1 e.2))⁻¹)⁻¹ =
            g e.1*(colorRead w.1 w.2 θ j.castSucc e*(colorRead w.1 w.2 θ j.succ e)⁻¹)*(g e.1)⁻¹ by group,
          SUtwo.price_conj]
      rw [temp η,temp (fun v => !η v)]
    · show Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead w'.1 w'.2 η j.castSucc) f))*
          Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead w'.1 w'.2 (fun v => !η v) j.castSucc) f)) =
        Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead w.1 w.2 η j.castSucc) f))*
          Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead w.1 w.2 (fun v => !η v) j.castSucc) f))
      rw [cr η,cr (fun v => !η v),small_loop_repaint_conj,small_loop_repaint_conj]
    · show Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead w'.1 w'.2 η j.succ) f))*
          Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead w'.1 w'.2 (fun v => !η v) j.succ) f)) =
        Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead w.1 w.2 η j.succ) f))*
          Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead w.1 w.2 (fun v => !η v) j.succ) f))
      rw [cr η,cr (fun v => !η v),small_loop_repaint_conj,small_loop_repaint_conj]
  unfold pinnedInteractionLogCharge
  rw [fac,fac]

/-- The forest-based history: the framed history rebased by the common
transport of the first sheet. -/
def forestBasedHistory {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z : PairedHistory N a n) : PairedHistory N a n :=
  let x := ((joinStationaryShell R).symm z).1
  commonRepaintHistory (fun v => (F.transport x v).1) (repaintPairedHistory (F.frame x)⁻¹ z)

/-- **Each sheet is rebased by its own forest transport.** -/
theorem forest_based_history_sheets {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z : PairedHistory N a n) :
    let x := ((joinStationaryShell R).symm z).1
    let T₁ : Thread SUtwo a n := fun v => (F.transport x v).1
    let T₂ : Thread SUtwo a n := fun v => (F.transport x v).2
    forestBasedHistory F z =
      ((repaint a z.1.1 T₁,repaint a z.1.2 T₂),fun j => (repaint a (z.2 j).1 T₁,repaint a (z.2 j).2 T₂)) := by
  intro x T₁ T₂
  have thread : (fun v => (F.transport ((joinStationaryShell R).symm z).1 v).1)*
      (F.frame ((joinStationaryShell R).symm z).1)⁻¹ =
      fun v => (F.transport ((joinStationaryShell R).symm z).1 v).2 := by
    funext v
    simp only [Pi.mul_apply,Pi.inv_apply,HeldShellForest.frame]
    group
  unfold forestBasedHistory commonRepaintHistory commonRepaintPair repaintPairedHistory
    pinnedStripRepaintPair pinnedStripRepaint
  simp only [repaint_split,thread]
  simp only [pinnedStripRepaintPair,repaint_split,thread]
  rfl

/-- **The face-to-return map preserves every signed charge.** -/
theorem forest_based_log_charge (β : ℝ) {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z : PairedHistory N a n) (C : Finset (PinnedLink N a n)) (i : PinnedInteraction N a n)
    (nv : i ≠ .inl ()) :
    let q := repaintPairedHistory (F.frame ((joinStationaryShell R).symm z).1)⁻¹ z
    pinnedInteractionLogCharge β (forestBasedHistory F z).1 (forestBasedHistory F z).2 C i =
      pinnedInteractionLogCharge β q.1 q.2 C i :=
  pinned_log_charge_common_repaint β _ _ C i nv

theorem transport_fst_congr {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (x x' : ShellInteriorField R) (h : ∀ l, (x l).1 = (x' l).1) (v : Row a n) :
    (F.transport x v).1 = (F.transport x' v).1 := by
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hv : F.depth v = 0
    · rw [HeldShellForest.transport,dif_pos hv,HeldShellForest.transport,dif_pos hv]
    · rw [HeldShellForest.transport_parent F x v hv,HeldShellForest.transport_parent F x' v hv]
      have prev := ih _ (hd ▸ F.parent_lt v hv) (F.parent v) rfl
      cases F.forwardRead v
      · simp only [Bool.false_eq_true,if_false,Prod.fst_mul,Prod.fst_inv,prev,h]
      · simp only [if_true,Prod.fst_mul,prev,h]

theorem transport_snd_congr {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (x x' : ShellInteriorField R) (h : ∀ l, (x l).2 = (x' l).2) (v : Row a n) :
    (F.transport x v).2 = (F.transport x' v).2 := by
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hv : F.depth v = 0
    · rw [HeldShellForest.transport,dif_pos hv,HeldShellForest.transport,dif_pos hv]
    · rw [HeldShellForest.transport_parent F x v hv,HeldShellForest.transport_parent F x' v hv]
      have prev := ih _ (hd ▸ F.parent_lt v hv) (F.parent v) rfl
      cases F.forwardRead v
      · simp only [Bool.false_eq_true,if_false,Prod.snd_mul,Prod.snd_inv,prev,h]
      · simp only [if_true,Prod.snd_mul,prev,h]

/-- **Sheet decoupling.** The first rebased sheet depends only on the first
original sheet, and the second only on the second. No frame coupling
remains between the two rebased sheets. -/
theorem forest_based_first_sheet {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z z' : PairedHistory N a n) (same : pairedHistoryFirst z = pairedHistoryFirst z') :
    pairedHistoryFirst (forestBasedHistory F z) = pairedHistoryFirst (forestBasedHistory F z') := by
  have s0 : z.1.1 = z'.1.1 := by
    have h := congrArg Prod.fst same
    simpa [pairedHistoryFirst] using h
  have sj (j : Fin N) : (z.2 j).1 = (z'.2 j).1 := by
    have h := congrArg (fun w => w.2 j) same
    simpa [pairedHistoryFirst] using h
  have reads (l : {l // wilsonShellInterior R l}) :
      (((joinStationaryShell R).symm z).1 l).1 = (((joinStationaryShell R).symm z').1 l).1 := by
    rw [shell_coordinate_read,shell_coordinate_read]
    simp only [pinnedHistoryLink,Fin.cons_succ,sj]
  have T (v : Row a n) := transport_fst_congr F _ _ reads v
  rw [forest_based_history_sheets,forest_based_history_sheets]
  simp only [pairedHistoryFirst,s0,sj]
  congr 1
  · congr 1; funext v; exact T v
  · funext j; congr 1; funext v; exact T v

theorem forest_based_second_sheet {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z z' : PairedHistory N a n) (same : pairedHistorySecond z = pairedHistorySecond z') :
    pairedHistorySecond (forestBasedHistory F z) = pairedHistorySecond (forestBasedHistory F z') := by
  have s0 : z.1.2 = z'.1.2 := by
    have h := congrArg Prod.fst same
    simpa [pairedHistorySecond] using h
  have sj (j : Fin N) : (z.2 j).2 = (z'.2 j).2 := by
    have h := congrArg (fun w => w.2 j) same
    simpa [pairedHistorySecond] using h
  have reads (l : {l // wilsonShellInterior R l}) :
      (((joinStationaryShell R).symm z).1 l).2 = (((joinStationaryShell R).symm z').1 l).2 := by
    rw [shell_coordinate_read,shell_coordinate_read]
    simp only [pinnedHistoryLink,Fin.cons_succ,sj]
  have T (v : Row a n) := transport_snd_congr F _ _ reads v
  rw [forest_based_history_sheets,forest_based_history_sheets]
  simp only [pairedHistorySecond,s0,sj]
  congr 1
  · congr 1; funext v; exact T v
  · funext j; congr 1; funext v; exact T v

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-! ### The signed temporal charge after the face-to-return map -/

/-- **Rebased temporal charge.** On the held-forest frame, every crossing
temporal charge equals `β` times the inner product of the two rebased
discrepancies at its endpoints. Each discrepancy is the difference of
the two sheets' own closed returns through the forest. -/
theorem forest_based_temporal_charge (β : ℝ) {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (z : PairedHistory N a n) (C : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n)
    (cross : ((j.castSucc,e) ∈ C ↔ (j.succ,e) ∉ C)) :
    let q := repaintPairedHistory (F.frame ((joinStationaryShell R).symm z).1)⁻¹ z
    let b := forestBasedHistory F z
    let D (t : Fin (N+1)) : ℍ[ℝ] := (Orient.lift (pinnedHistoryLink b.1 b.2 (t,e)).1 : ℍ[ℝ]) -
      Orient.lift (pinnedHistoryLink b.1 b.2 (t,e)).2
    pinnedInteractionLogCharge β q.1 q.2 C (.inr (j,.inl e)) = β*inner ℝ (D j.castSucc) (D j.succ) := by
  intro q b D
  rw [← forest_based_log_charge β F z C (.inr (j,.inl e)) (by simp),
    pinned_temporal_log_charge_of_crossing β _ _ C j e cross,pinned_plaquette_crossing_inner]

/-- **Bilinear charge under a product law.** The mean of the inner product
of two paired discrepancies over independent laws keeps all four terms:
the two within-sheet means and the two explicit cross terms. -/
theorem paired_discrepancy_product_mean {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (L₁ : Measure X) (L₂ : Measure Y) [IsProbabilityMeasure L₁] [IsProbabilityMeasure L₂]
    (f₁ h₁ : X → ℍ[ℝ]) (f₂ h₂ : Y → ℍ[ℝ])
    (if₁ : Integrable f₁ L₁) (ih₁ : Integrable h₁ L₁) (if₂ : Integrable f₂ L₂) (ih₂ : Integrable h₂ L₂)
    (ia₁ : Integrable (fun x => inner ℝ (f₁ x) (h₁ x)) L₁)
    (ia₂ : Integrable (fun y => inner ℝ (f₂ y) (h₂ y)) L₂)
    (c₁ : Integrable (fun w : X × Y => inner ℝ (f₁ w.1) (h₂ w.2)) (L₁.prod L₂))
    (c₂ : Integrable (fun w : X × Y => inner ℝ (f₂ w.2) (h₁ w.1)) (L₁.prod L₂)) :
    (∫ w,inner ℝ (f₁ w.1-f₂ w.2) (h₁ w.1-h₂ w.2) ∂L₁.prod L₂) =
      (∫ x,inner ℝ (f₁ x) (h₁ x) ∂L₁)+(∫ y,inner ℝ (f₂ y) (h₂ y) ∂L₂)-
        inner ℝ (∫ x,f₁ x ∂L₁) (∫ y,h₂ y ∂L₂)-inner ℝ (∫ y,f₂ y ∂L₂) (∫ x,h₁ x ∂L₁) := by
  have expand (w : X × Y) : inner ℝ (f₁ w.1-f₂ w.2) (h₁ w.1-h₂ w.2) =
      inner ℝ (f₁ w.1) (h₁ w.1)+inner ℝ (f₂ w.2) (h₂ w.2)-inner ℝ (f₁ w.1) (h₂ w.2)-
        inner ℝ (f₂ w.2) (h₁ w.1) := by
    simp only [inner_sub_left,inner_sub_right]; ring
  have d₁ : Integrable (fun w : X × Y => inner ℝ (f₁ w.1) (h₁ w.1)) (L₁.prod L₂) :=
    ia₁.comp_fst L₂
  have d₂ : Integrable (fun w : X × Y => inner ℝ (f₂ w.2) (h₂ w.2)) (L₁.prod L₂) :=
    ia₂.comp_snd L₁
  simp_rw [expand]
  rw [integral_sub (f := fun w : X × Y => inner ℝ (f₁ w.1) (h₁ w.1)+inner ℝ (f₂ w.2) (h₂ w.2)-
      inner ℝ (f₁ w.1) (h₂ w.2)) (g := fun w : X × Y => inner ℝ (f₂ w.2) (h₁ w.1)) ((d₁.add d₂).sub c₁) c₂,
    integral_sub (f := fun w : X × Y => inner ℝ (f₁ w.1) (h₁ w.1)+inner ℝ (f₂ w.2) (h₂ w.2))
      (g := fun w : X × Y => inner ℝ (f₁ w.1) (h₂ w.2)) (d₁.add d₂) c₁,
    integral_add (f := fun w : X × Y => inner ℝ (f₁ w.1) (h₁ w.1))
      (g := fun w : X × Y => inner ℝ (f₂ w.2) (h₂ w.2)) d₁ d₂]
  have e₁ : (∫ w : X × Y,inner ℝ (f₁ w.1) (h₁ w.1) ∂L₁.prod L₂) = ∫ x,inner ℝ (f₁ x) (h₁ x) ∂L₁ := by
    rw [integral_prod _ d₁]; simp
  have e₂ : (∫ w : X × Y,inner ℝ (f₂ w.2) (h₂ w.2) ∂L₁.prod L₂) = ∫ y,inner ℝ (f₂ y) (h₂ y) ∂L₂ := by
    rw [integral_prod _ d₂]; simp
  have e₃ : (∫ w : X × Y,inner ℝ (f₁ w.1) (h₂ w.2) ∂L₁.prod L₂) =
      inner ℝ (∫ x,f₁ x ∂L₁) (∫ y,h₂ y ∂L₂) := by
    rw [integral_prod _ c₁]
    have inner₁ (x : X) : (∫ y,inner ℝ (f₁ x) (h₂ y) ∂L₂) = inner ℝ (f₁ x) (∫ y,h₂ y ∂L₂) :=
      integral_inner ih₂ _
    simp_rw [inner₁]
    have comm : (fun x => inner ℝ (f₁ x) (∫ y,h₂ y ∂L₂)) = fun x => inner ℝ (∫ y,h₂ y ∂L₂) (f₁ x) :=
      funext fun x => real_inner_comm _ _
    rw [comm,integral_inner if₁,real_inner_comm]
  have e₄ : (∫ w : X × Y,inner ℝ (f₂ w.2) (h₁ w.1) ∂L₁.prod L₂) =
      inner ℝ (∫ y,f₂ y ∂L₂) (∫ x,h₁ x ∂L₁) := by
    rw [integral_prod _ c₂]
    have inner₂ (x : X) : (∫ y,inner ℝ (f₂ y) (h₁ x) ∂L₂) = inner ℝ (∫ y,f₂ y ∂L₂) (h₁ x) := by
      have comm : (fun y => inner ℝ (f₂ y) (h₁ x)) = fun y => inner ℝ (h₁ x) (f₂ y) :=
        funext fun y => real_inner_comm _ _
      rw [comm,integral_inner if₂,real_inner_comm]
    simp_rw [inner₂]
    exact integral_inner ih₁ _
  rw [e₁,e₂,e₃,e₄]

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

private theorem first_read_of_first (w w' : PairedHistory N a n)
    (same : pairedHistoryFirst w = pairedHistoryFirst w') (v : PinnedLink N a n) :
    (pinnedHistoryLink w.1 w.2 v).1 = (pinnedHistoryLink w'.1 w'.2 v).1 := by
  rcases v with ⟨t,e⟩
  have s0 : w.1.1 = w'.1.1 := by
    have h := congrArg Prod.fst same; simpa [pairedHistoryFirst] using h
  have sj (j : Fin N) : (w.2 j).1 = (w'.2 j).1 := by
    have h := congrArg (fun u => u.2 j) same; simpa [pairedHistoryFirst] using h
  induction t using Fin.cases with
  | zero => simp [pinnedHistoryLink,s0]
  | succ j => simp [pinnedHistoryLink,sj]

private theorem second_read_of_second (w w' : PairedHistory N a n)
    (same : pairedHistorySecond w = pairedHistorySecond w') (v : PinnedLink N a n) :
    (pinnedHistoryLink w.1 w.2 v).2 = (pinnedHistoryLink w'.1 w'.2 v).2 := by
  rcases v with ⟨t,e⟩
  have s0 : w.1.2 = w'.1.2 := by
    have h := congrArg Prod.fst same; simpa [pairedHistorySecond] using h
  have sj (j : Fin N) : (w.2 j).2 = (w'.2 j).2 := by
    have h := congrArg (fun u => u.2 j) same; simpa [pairedHistorySecond] using h
  induction t using Fin.cases with
  | zero => simp [pinnedHistoryLink,s0]
  | succ j => simp [pinnedHistoryLink,sj]

/-- The rebased read of sheet `s` at the shared shell `x`, as a function of
that sheet's own exterior only. -/
def forestBasedSheetRead {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (x : ShellInteriorField R) (first : Bool) (v : PinnedLink N a n)
    (y : WilsonShellExteriorLeaf R) : ℍ[ℝ] :=
  let b := forestBasedHistory F (joinStationaryShell R (x,zipShellExterior R (y,y)))
  if first then (Orient.lift (pinnedHistoryLink b.1 b.2 v).1 : ℍ[ℝ])
  else (Orient.lift (pinnedHistoryLink b.1 b.2 v).2 : ℍ[ℝ])

/-- **Conditional factorization of the rebased discrepancy.** Given the
shared held shell `x`, the rebased discrepancy at any address is the
difference of a function of the first sheet's exterior and a function of
the second sheet's exterior. -/
theorem forest_based_discrepancy_split {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (x : ShellInteriorField R) (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (v : PinnedLink N a n) :
    let b := forestBasedHistory F (joinStationaryShell R (x,zipShellExterior R y))
    (Orient.lift (pinnedHistoryLink b.1 b.2 v).1 : ℍ[ℝ])-Orient.lift (pinnedHistoryLink b.1 b.2 v).2 =
      forestBasedSheetRead F x true v y.1-forestBasedSheetRead F x false v y.2 := by
  intro b
  have p₁ := (join_shell_replica_projection R x y).1
  have q₁ := (join_shell_replica_projection R x (y.1,y.1)).1
  have p₂ := (join_shell_replica_projection R x y).2
  have q₂ := (join_shell_replica_projection R x (y.2,y.2)).2
  have f₁ : pairedHistoryFirst (joinStationaryShell R (x,zipShellExterior R y)) =
      pairedHistoryFirst (joinStationaryShell R (x,zipShellExterior R (y.1,y.1))) := by
    change _ = joinSingleShell R _ y.1 at p₁
    change _ = joinSingleShell R _ y.1 at q₁
    exact p₁.trans q₁.symm
  have f₂ : pairedHistorySecond (joinStationaryShell R (x,zipShellExterior R y)) =
      pairedHistorySecond (joinStationaryShell R (x,zipShellExterior R (y.2,y.2))) := by
    change _ = joinSingleShell R _ y.2 at p₂
    change _ = joinSingleShell R _ y.2 at q₂
    exact p₂.trans q₂.symm
  have r₁ := first_read_of_first _ _ (forest_based_first_sheet F _ _ f₁) v
  have r₂ := second_read_of_second _ _ (forest_based_second_sheet F _ _ f₂) v
  simp only [forestBasedSheetRead,if_true,Bool.false_eq_true,if_false]
  rw [r₁,r₂]

set_option maxHeartbeats 600000 in
/-- **Signed temporal charge on the original law, conditionally on the
shared held shell.** For the forest frame on its own frame support, the
mean of a crossing temporal charge is the shell-weighted mean of `β` times
the inner product of the paired discrepancies at the two endpoints. Given
the shell, the two replica exteriors are independent; each discrepancy is a
first-sheet rebased return minus a second-sheet rebased return. The two
discrepancies are functions of the same pair of exteriors and are in
general correlated; the formula keeps their full joint integral. No
assumption of equal conditional laws is made. -/
theorem forest_temporal_charge_shell_mean {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (C : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n)
    (cross : ((j.castSucc,e) ∈ C ↔ (j.succ,e) ∉ C)) :
    let H := F.frameSupport
    let G := F.onFrameSupport
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let interior := Measure.pi (fun _ : {v // wilsonShellInterior H v} =>
      SUtwo.probHaar.prod SUtwo.probHaar)
    let r (x : ShellInteriorField H) (s : Bool) (t : Fin (N+1)) (y : WilsonShellExteriorLeaf H) :=
      forestBasedSheetRead G x s (t,e) y
    (∫ z,heldFramedMaskAction β H G.frame C z ∂μ) = ∫ z,pinnedContourLogAction β
        (repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z).1
        (repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z).2 C ∂μ ∧
    (∫ z,pinnedInteractionLogCharge β
        (repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z).1
        (repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z).2 C (.inr (j,.inl e)) ∂μ) =
      ∫ x : ShellInteriorField H, wilsonHeldPairWeight β H x *
        (∫ y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H,
          β*inner ℝ (r x true j.castSucc y.1-r x false j.castSucc y.2)
            (r x true j.succ y.1-r x false j.succ y.2)
          ∂(wilsonSingleShellExteriorLaw β H (fun v => (x v).1)).prod
            (wilsonSingleShellExteriorLaw β H (fun v => (x v).2))) ∂interior := by
  intro H G μ interior r
  refine ⟨rfl,?_⟩
  have Um := G.continuous_frame.measurable
  let charge (z : PairedHistory N a n) := pinnedInteractionLogCharge β
    (repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z).1
    (repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z).2 C (.inr (j,.inl e))
  have cb : BM charge :=
    bm_of_selected_shell_frame H G.frame Um _ (pinned_interaction_joint_log_charge_continuous hβ C _)
  rw [wilson_stationary_pair_path_integral_normalized_shell hβ H charge cb]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine congrArg (fun t : ℝ => wilsonHeldPairWeight β H x * t) ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let z := joinStationaryShell H (x,zipShellExterior H y)
  have base := forest_based_temporal_charge β G z C j e cross
  change charge z = _
  simp only [charge]
  rw [base]
  have d₀ := forest_based_discrepancy_split G x y (j.castSucc,e)
  have d₁ := forest_based_discrepancy_split G x y (j.succ,e)
  dsimp only at d₀ d₁ ⊢
  rw [d₀,d₁]

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

/-! ### The signed spatial charge, all colour patterns, and the complete parity identity -/

/-- Colour a slice: members of the cut read from `A`, the rest from `Cc`. -/
def cutColouredLeaf (C : Finset (PinnedLink N a n)) (t : Fin (N+1)) (A Cc : Leaf SUtwo a n) :
    Leaf SUtwo a n :=
  fun e => if (t,e) ∈ C then A e else Cc e

/-- The mixed second difference of the ordered plaquette price at slice
`t`. All four ordered members are kept; no cyclic reordering is used, so
contiguous and interleaved colourings are both covered. -/
def spatialMixedPrice (C : Finset (PinnedLink N a n)) (t : Fin (N+1)) (f : SmallFace a n)
    (X Y : Leaf SUtwo a n) : ℝ :=
  SUtwo.price (smallLoop a (cutColouredLeaf C t Y X) f)+SUtwo.price (smallLoop a (cutColouredLeaf C t X Y) f)-
    SUtwo.price (smallLoop a X f)-SUtwo.price (smallLoop a Y f)

private theorem spatial_charge_at (β : ℝ) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (C : Finset (PinnedLink N a n)) (t : Fin (N+1)) (f : SmallFace a n)
    (lhs : ℝ) (unfold : ∀ η : PinnedLink N a n → Bool, True)
    (form : lhs = Real.log (Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead p q (fun _ => false) t) f))*
        Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead p q (fun v => !(fun _ => false) v) t) f)))-
      Real.log (Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead p q
          (Foundations.Spectral.ReplicaCluster.flip C (fun _ => false)) t) f))*
        Real.exp ((-β/2)*SUtwo.price (smallLoop a (colorRead p q
          (fun v => !(Foundations.Spectral.ReplicaCluster.flip C (fun _ => false) v)) t) f)))) :
    lhs = (β/2)*spatialMixedPrice C t f (fun e => (pinnedHistoryLink p q (t,e)).1)
      (fun e => (pinnedHistoryLink p q (t,e)).2) := by
  have hX : colorRead p q (fun _ => false) t = fun e => (pinnedHistoryLink p q (t,e)).1 := by
    funext e; simp [colorRead]
  have hY : colorRead p q (fun v => !(fun _ => false) v) t = fun e => (pinnedHistoryLink p q (t,e)).2 := by
    funext e; simp [colorRead]
  have hU : colorRead p q (Foundations.Spectral.ReplicaCluster.flip C (fun _ => false)) t =
      cutColouredLeaf C t (fun e => (pinnedHistoryLink p q (t,e)).2) (fun e => (pinnedHistoryLink p q (t,e)).1) := by
    funext e
    by_cases h : (t,e) ∈ C <;> simp [colorRead,cutColouredLeaf,Foundations.Spectral.ReplicaCluster.flip,h]
  have hV : colorRead p q (fun v => !(Foundations.Spectral.ReplicaCluster.flip C (fun _ => false) v)) t =
      cutColouredLeaf C t (fun e => (pinnedHistoryLink p q (t,e)).1) (fun e => (pinnedHistoryLink p q (t,e)).2) := by
    funext e
    by_cases h : (t,e) ∈ C <;> simp [colorRead,cutColouredLeaf,Foundations.Spectral.ReplicaCluster.flip,h]
  rw [form,hX,hY,hU,hV,Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,Real.log_exp,Real.log_exp]
  unfold spatialMixedPrice
  ring

/-- **Exact signed spatial charge.** Each spatial half weight is `β/2`
times the mixed second difference of the ordered plaquette price of the
two sheets, coloured by the cut. -/
theorem pinned_spatial_log_charge_mixed (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (C : Finset (PinnedLink N a n)) (j : Fin N) (f : SmallFace a n) :
    pinnedInteractionLogCharge β p q C (.inr (j,.inr (.inl f))) =
        (β/2)*spatialMixedPrice C j.castSucc f (fun e => (pinnedHistoryLink p q (j.castSucc,e)).1)
          (fun e => (pinnedHistoryLink p q (j.castSucc,e)).2) ∧
      pinnedInteractionLogCharge β p q C (.inr (j,.inr (.inr f))) =
        (β/2)*spatialMixedPrice C j.succ f (fun e => (pinnedHistoryLink p q (j.succ,e)).1)
          (fun e => (pinnedHistoryLink p q (j.succ,e)).2) :=
  ⟨spatial_charge_at β p q C j.castSucc f _ (fun _ => trivial) rfl,
    spatial_charge_at β p q C j.succ f _ (fun _ => trivial) rfl⟩

/-- The rebased leaf of one sheet at slice `t`, given the shared held shell;
a function of that sheet's own exterior. -/
def forestBasedSheetLeaf {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (x : ShellInteriorField R) (first : Bool) (t : Fin (N+1)) (y : WilsonShellExteriorLeaf R) :
    Leaf SUtwo a n :=
  fun e =>
    let b := forestBasedHistory F (joinStationaryShell R (x,zipShellExterior R (y,y)))
    if first then (pinnedHistoryLink b.1 b.2 (t,e)).1 else (pinnedHistoryLink b.1 b.2 (t,e)).2

theorem forest_based_link_split {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (x : ShellInteriorField R) (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R)
    (t : Fin (N+1)) (e : Tile a n) :
    let b := forestBasedHistory F (joinStationaryShell R (x,zipShellExterior R y))
    pinnedHistoryLink b.1 b.2 (t,e) =
      (forestBasedSheetLeaf F x true t y.1 e,forestBasedSheetLeaf F x false t y.2 e) := by
  intro b
  have p₁ := (join_shell_replica_projection R x y).1
  have q₁ := (join_shell_replica_projection R x (y.1,y.1)).1
  have p₂ := (join_shell_replica_projection R x y).2
  have q₂ := (join_shell_replica_projection R x (y.2,y.2)).2
  have f₁ : pairedHistoryFirst (joinStationaryShell R (x,zipShellExterior R y)) =
      pairedHistoryFirst (joinStationaryShell R (x,zipShellExterior R (y.1,y.1))) := by
    change _ = joinSingleShell R _ y.1 at p₁
    change _ = joinSingleShell R _ y.1 at q₁
    exact p₁.trans q₁.symm
  have f₂ : pairedHistorySecond (joinStationaryShell R (x,zipShellExterior R y)) =
      pairedHistorySecond (joinStationaryShell R (x,zipShellExterior R (y.2,y.2))) := by
    change _ = joinSingleShell R _ y.2 at p₂
    change _ = joinSingleShell R _ y.2 at q₂
    exact p₂.trans q₂.symm
  have r₁ := first_read_of_first _ _ (forest_based_first_sheet F _ _ f₁) (t,e)
  have r₂ := second_read_of_second _ _ (forest_based_second_sheet F _ _ f₂) (t,e)
  apply Prod.ext
  · simp only [forestBasedSheetLeaf,if_true]; exact r₁
  · simp only [forestBasedSheetLeaf,Bool.false_eq_true,if_false]; exact r₂

/-- The signed charge of one interaction as a function of the shared held
shell and the two replica exteriors, after the face-to-return map. The
temporal entry is the inner product of the endpoint discrepancies; each
spatial entry is the mixed second difference of the ordered plaquette
price of the two rebased sheets, with both cross terms. -/
def forestShellCharge (β : ℝ) {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (C : Finset (PinnedLink N a n)) (x : ShellInteriorField R) :
    PinnedInteraction N a n → WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R → ℝ
  | .inl _, _ => 0
  | .inr (j,.inl e), y => β*inner ℝ
      (forestBasedSheetRead F x true (j.castSucc,e) y.1-forestBasedSheetRead F x false (j.castSucc,e) y.2)
      (forestBasedSheetRead F x true (j.succ,e) y.1-forestBasedSheetRead F x false (j.succ,e) y.2)
  | .inr (j,.inr (.inl f)), y => (β/2)*spatialMixedPrice C j.castSucc f
      (forestBasedSheetLeaf F x true j.castSucc y.1) (forestBasedSheetLeaf F x false j.castSucc y.2)
  | .inr (j,.inr (.inr f)), y => (β/2)*spatialMixedPrice C j.succ f
      (forestBasedSheetLeaf F x true j.succ y.1) (forestBasedSheetLeaf F x false j.succ y.2)

/-- Pointwise: every roster charge in the held frame equals its rebased
shell charge, at the joined history of the shell and the two exteriors. -/
theorem forest_shell_charge_eq (β : ℝ) {R : Finset (PinnedLink N a n)} (F : HeldShellForest R)
    (C : Finset (PinnedLink N a n)) (x : ShellInteriorField R)
    (y : WilsonShellExteriorLeaf R × WilsonShellExteriorLeaf R) (i : PinnedInteraction N a n)
    (nv : i ≠ .inl ())
    (cross : ∀ j e, i = .inr (j,.inl e) → ((j.castSucc,e) ∈ C ↔ (j.succ,e) ∉ C)) :
    pinnedInteractionLogCharge β
      (repaintPairedHistory (F.frame ((joinStationaryShell R).symm
        (joinStationaryShell R (x,zipShellExterior R y))).1)⁻¹
        (joinStationaryShell R (x,zipShellExterior R y))).1
      (repaintPairedHistory (F.frame ((joinStationaryShell R).symm
        (joinStationaryShell R (x,zipShellExterior R y))).1)⁻¹
        (joinStationaryShell R (x,zipShellExterior R y))).2 C i = forestShellCharge β F C x i y := by
  rcases i with u | ⟨j,e|f|f⟩
  · exact (nv (by cases u; rfl)).elim
  · have base := forest_based_temporal_charge β F (joinStationaryShell R (x,zipShellExterior R y)) C j e
      (cross j e rfl)
    have d₀ := forest_based_discrepancy_split F x y (j.castSucc,e)
    have d₁ := forest_based_discrepancy_split F x y (j.succ,e)
    simp only at base d₀ d₁
    rw [base,d₀,d₁]
    rfl
  · rw [← forest_based_log_charge β F _ C _ (by simp),(pinned_spatial_log_charge_mixed β _ _ C j f).1]
    have h (e : Tile a n) := forest_based_link_split F x y j.castSucc e
    simp only at h
    simp_rw [h]
    rfl
  · rw [← forest_based_log_charge β F _ C _ (by simp),(pinned_spatial_log_charge_mixed β _ _ C j f).2]
    have h (e : Tile a n) := forest_based_link_split F x y j.succ e
    simp only at h
    simp_rw [h]
    rfl

/-- In the held frame the cut action is the signed sum over the off-match
roster only; every other straddler carries zero charge. -/
theorem pinned_contour_log_action_eq_off_match_sum (β : ℝ) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (H C : Finset (PinnedLink N a n))
    (matched : ∀ v ∈ H, (pinnedHistoryLink p q v).1 = (pinnedHistoryLink p q v).2) :
    pinnedContourLogAction β p q C =
      ∑ i ∈ pinnedCutInteractionsOffMatches H C,pinnedInteractionLogCharge β p q C i := by
  classical
  unfold pinnedContourLogAction
  symm
  apply Finset.sum_subset (pinned_cut_off_matches_subset H C)
  intro i _ off
  have mono : (∀ v ∈ pinnedUnmatchedSupport H i, v ∈ (∅ : Finset (PinnedLink N a n)) ↔ v ∈ C) ∨
      (∀ v ∈ pinnedUnmatchedSupport H i, v ∈ (∅ : Finset (PinnedLink N a n)) ↔ v ∉ C) := by
    by_cases has : ∃ x ∈ pinnedUnmatchedSupport H i, x ∈ C
    · refine Or.inr fun v hv => ⟨fun h => (Finset.notMem_empty v h).elim,fun out => ?_⟩
      obtain ⟨x,hx,xin⟩ := has
      exact (off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx,xin⟩,v,hv,out⟩)).elim
    · refine Or.inl fun v hv => ⟨fun h => (Finset.notMem_empty v h).elim,fun on => (has ⟨v,hv,on⟩).elim⟩
  rw [pinned_interaction_log_charge_eq_of_unmatched_colors β i matched mono]
  have none : Foundations.Spectral.ReplicaCluster.flip (∅ : Finset (PinnedLink N a n))
      (fun _ => false) = fun _ => false := by
    funext v; simp [Foundations.Spectral.ReplicaCluster.flip]
  rw [pinnedInteractionLogCharge,none,sub_self]

set_option maxHeartbeats 900000 in
/-- **Complete signed parity identity on the held-shell law.** The mean
signed action of the complete native odd exchange is the sum, over the
actual off-match parity roster (the disjoint union of all stage rosters,
exterior faces included), of the held-shell-weighted product-law means of
the rebased signed charges. Temporal members keep the inner product of the
two endpoint discrepancies, which are correlated functions of the same
pair of exteriors; spatial members keep the full ordered mixed difference
with both cross terms. -/
theorem native_parity_signed_shell_identity {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (source : Finset (PinnedLink N a n)) (M : ℕ)
    (top : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers source M) :
    let H := F.frameSupport
    let G := F.onFrameSupport
    let P := heldCutParity (nativeFreeLayerCut H source) M
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let interior := Measure.pi (fun _ : {v // wilsonShellInterior H v} =>
      SUtwo.probHaar.prod SUtwo.probHaar)
    (∫ z,heldFramedMaskAction β H G.frame P z ∂μ) =
      ∑ i ∈ pinnedCutInteractionsOffMatches H P,
        ∫ x : ShellInteriorField H, wilsonHeldPairWeight β H x *
          (∫ y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H, forestShellCharge β G P x i y
            ∂(wilsonSingleShellExteriorLaw β H (fun v => (x v).1)).prod
              (wilsonSingleShellExteriorLaw β H (fun v => (x v).2))) ∂interior := by
  classical
  intro H G P μ interior
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have Um := G.continuous_frame.measurable
  let q (z : PairedHistory N a n) := repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z
  have sub : ∀ k ≤ M, heldCutParity (nativeFreeLayerCut H source) k ⊆ pinnedContourLayers source M := by
    intro k
    induction k with
    | zero => intro _; simp [heldCutParity]
    | succ k ih =>
      intro hk
      refine Finset.symmDiff_subset_union.trans (Finset.union_subset (ih (by omega)) ?_)
      exact Finset.sdiff_subset.trans (pinned_contour_layers_mono source (by omega))
  have vac : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions P := by
    intro h
    obtain ⟨_,⟨u,hu,uin⟩,_⟩ := Finset.mem_filter.mp h
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
    exact top e (sub M le_rfl uin)
  have pointSum (z : PairedHistory N a n) : heldFramedMaskAction β H G.frame P z =
      ∑ i ∈ pinnedCutInteractionsOffMatches H P,pinnedInteractionLogCharge β (q z).1 (q z).2 P i :=
    pinned_contour_log_action_eq_off_match_sum β (q z).1 (q z).2 H P (fun v hv => F.frameSupport_agrees z v hv)
  have chargeB (i : PinnedInteraction N a n) : BM (fun z => pinnedInteractionLogCharge β (q z).1 (q z).2 P i) :=
    bm_of_selected_shell_frame H G.frame Um _ (pinned_interaction_joint_log_charge_continuous hβ P i)
  simp_rw [pointSum]
  rw [integral_finsetSum _ fun i _ => (chargeB i).int]
  refine Finset.sum_congr rfl fun i hi => ?_
  have nv : i ≠ .inl () := fun h => vac (h ▸ pinned_cut_off_matches_subset H P hi)
  have cross (j : Fin N) (e : Tile a n) (he : i = .inr (j,.inl e)) :
      ((j.castSucc,e) ∈ P ↔ (j.succ,e) ∉ P) := by
    subst he
    obtain ⟨_,⟨u,hu,uin⟩,w,hw,wout⟩ := Finset.mem_filter.mp hi
    have supp (v) (hv : v ∈ pinnedUnmatchedSupport H (.inr (j,.inl e) : PinnedInteraction N a n)) :
        v = (j.castSucc,e) ∨ v = (j.succ,e) := by
      have := (Finset.mem_sdiff.mp hv).1
      simpa [pinnedInteractionSupport] using this
    rcases supp u hu with hu' | hu' <;> rcases supp w hw with hw' | hw' <;> subst hu' <;> subst hw'
    · exact (wout uin).elim
    · exact ⟨fun _ => wout,fun _ => uin⟩
    · exact ⟨fun h => (wout h).elim,fun h => (h uin).elim⟩
    · exact (wout uin).elim
  rw [wilson_stationary_pair_path_integral_normalized_shell hβ H _ (chargeB i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine congrArg (fun t : ℝ => wilsonHeldPairWeight β H x * t) ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact forest_shell_charge_eq β G P x y i nv cross

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

def repaintSingleInterior (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n)
    (x : WilsonShellInteriorLeaf R) : WilsonShellInteriorLeaf R :=
  fun v => u v.1.2.1 * x v * (u (forward a v.1.2.1 v.1.2.2))⁻¹

def repaintSingleExterior (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n)
    (y : WilsonShellExteriorLeaf R) : WilsonShellExteriorLeaf R :=
  (repaint a y.1 u,fun v => u v.1.2.1 * y.2 v * (u (forward a v.1.2.1 v.1.2.2))⁻¹)

theorem join_single_shell_repaint (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n)
    (x : WilsonShellInteriorLeaf R) (y : WilsonShellExteriorLeaf R) :
    let w := joinSingleShell R x y
    joinSingleShell R (repaintSingleInterior R u x) (repaintSingleExterior R u y) =
      (repaint a w.1 u,fun j => repaint a (w.2 j) u) := by
  intro w
  refine Prod.ext rfl ?_
  funext j e
  change (Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => SUtwo.El)).symm
    (repaintSingleInterior R u x,(repaintSingleExterior R u y).2) (j,e) =
    u e.1 * (Equiv.piEquivPiSubtypeProd (wilsonShellInterior R) (fun _ => SUtwo.El)).symm
    (x,y.2) (j,e) * (u (forward a e.1 e.2))⁻¹
  by_cases h : wilsonShellInterior R (j,e) <;>
    simp [Equiv.piEquivPiSubtypeProd_symm_apply,h,repaintSingleInterior,repaintSingleExterior]

theorem wilson_single_exterior_density_repaint {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n)
    (x : WilsonShellInteriorLeaf R) (y : WilsonShellExteriorLeaf R) :
    wilsonSingleShellExteriorDensity β R (repaintSingleInterior R u x) (repaintSingleExterior R u y) =
      wilsonSingleShellExteriorDensity β R x y := by
  unfold wilsonSingleShellExteriorDensity
  rw [join_single_shell_repaint]
  let w := joinSingleShell R x y
  have node (i : Fin (N+1)) : Fin.cons (α := fun _ => Leaf SUtwo a n)
      (repaint a w.1 u) (fun j => repaint a (w.2 j) u) i =
        repaint a (Fin.cons (α := fun _ => Leaf SUtwo a n) w.1 w.2 i) u := by
    induction i using Fin.cases <;> rfl
  unfold wilsonHistoryDensity
  exact Finset.prod_congr rfl fun i _ => by
    dsimp only
    rw [node,node,temporal_row_common_frame hβ]

set_option maxHeartbeats 700000 in
private theorem exterior_repaint_preserves_base {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
    MeasurePreserving (repaintSingleExterior R u) μ μ := by
  intro ν ρ μ
  let g := fun X : Leaf SUtwo a n => repaint a X u
  let h := top ν (heatR (G := SUtwo) (n := n) a β)
  let p := fun X => ENNReal.ofReal (h X ^ 2 / ∫ z, h z ^ 2 ∂ν)
  have gh : MeasurePreserving g ν ν :=
    measurePreserving_pi _ _ fun e : Tile a n => Orient.conj_mp (u e.1) (u (forward a e.1 e.2))
  have pm : Measurable p := ((heat_top_continuous hβ).measurable.pow_const 2 |>.div_const _).ennreal_ofReal
  have same (X) : p (g X) = p X := by
    unfold p h g
    rw [top_repaint hβ]
  have gρ : MeasurePreserving g ρ ρ := by
    refine ⟨gh.measurable,?_⟩
    ext s hs
    change (Measure.map g (ν.withDensity p)) s = (ν.withDensity p) s
    rw [Measure.map_apply gh.measurable hs,withDensity_apply _ (gh.measurable hs),withDensity_apply _ hs]
    simpa only [same] using gh.setLIntegral_comp_preimage hs pm
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  exact gρ.prod (measurePreserving_pi
    (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar)
    (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar)
    (fun v => Orient.conj_mp (u v.1.2.1) (u (forward a v.1.2.1 v.1.2.2))))

/-- Repainting a fixed held field transports the entire normalized one-sheet
exterior law. In a forest frame the held field can therefore be set to one
before evaluating the paired signed charge. -/
theorem wilson_single_exterior_law_repaint {β : ℝ} (hβ : 0 ≤ β)
    (R : Finset (PinnedLink N a n)) (u : Thread SUtwo a n) (x : WilsonShellInteriorLeaf R) :
    MeasurePreserving (repaintSingleExterior R u) (wilsonSingleShellExteriorLaw β R x)
      (wilsonSingleShellExteriorLaw β R (repaintSingleInterior R u x)) := by
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let μ := ρ.prod (Measure.pi (fun _ : {v // ¬ wilsonShellInterior R v} => SUtwo.probHaar))
  let x' := repaintSingleInterior R u x
  let T := repaintSingleExterior R u
  let p := wilsonSingleShellExteriorDensity β R x
  let q := wilsonSingleShellExteriorDensity β R x'
  have mp : MeasurePreserving T μ μ := exterior_repaint_preserves_base hβ R u
  have pq (y) : q (T y) = p y := wilson_single_exterior_density_repaint hβ R u x y
  have iq : Measurable q := (wilson_single_shell_density_bm hβ R x').1
  have z : (∫ y,q y ∂μ) = ∫ y,p y ∂μ := by
    have M := integral_map mp.measurable.aemeasurable (iq.aestronglyMeasurable (μ := μ.map T))
    rw [mp.map_eq] at M
    simpa only [pq] using M
  let d (y) := ENNReal.ofReal (q y/(∫ v,q v ∂μ))
  have dm : Measurable d := (iq.div_const _).ennreal_ofReal
  refine ⟨mp.measurable,?_⟩
  change (μ.withDensity fun y => ENNReal.ofReal (p y/(∫ v,p v ∂μ))).map T = μ.withDensity d
  simpa only [d,pq,z] using map_density_composition mp d dm


/-- Both based held fields are the unit field, on exactly the support used
to select the relative frame. -/
theorem forest_repaint_held_one {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (x : ShellInteriorField F.frameSupport) :
    let G := F.onFrameSupport
    let H := F.frameSupport
    let u := fun r => (G.transport x r).1
    let v := fun r => (G.transport x r).2
    repaintSingleInterior H u (fun l => (x l).1) = (fun _ => 1) ∧
      repaintSingleInterior H v (fun l => (x l).2) = (fun _ => 1) := by
  classical
  intro G H u v
  have based (l : {w // wilsonShellInterior H w}) : G.basedLink x l = 1 := by
    have mem : (l.1.1.succ,l.1.2) ∈ F.frameSupport := l.2
    obtain ⟨r,hr,addr⟩ := Finset.mem_image.mp mem
    have dep : G.depth r ≠ 0 := (Finset.mem_filter.mp hr).2
    have t : (G.link r).1 = l.1.1 :=
      Fin.succ_injective _ (congrArg Prod.fst addr)
    have e : (G.link r).2 = l.1.2 := congrArg (fun w : PinnedLink N a n => w.2) addr
    have same : (⟨G.link r,G.held r dep⟩ : {w // wilsonShellInterior H w}) = l :=
      Subtype.ext (Prod.ext t e)
    rw [← same]
    exact G.based_link_parent x r dep
  exact ⟨funext (fun l => congrArg Prod.fst (based l)),funext (fun l => congrArg Prod.snd (based l))⟩

/-- The two separately rebased conditional exteriors have the same fixed
law for every held frame. The temporal and spatial signed reads can use
this exact common reference before any thermal inequality. -/
theorem forest_common_exterior_law {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B) (x : ShellInteriorField F.frameSupport) :
    let H := F.frameSupport
    let G := F.onFrameSupport
    let u := fun r => (G.transport x r).1
    let v := fun r => (G.transport x r).2
    let L := wilsonSingleShellExteriorLaw β H (fun _ => 1)
    MeasurePreserving
      (fun y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H =>
        (repaintSingleExterior H u y.1,repaintSingleExterior H v y.2))
      ((wilsonSingleShellExteriorLaw β H (fun l => (x l).1)).prod
        (wilsonSingleShellExteriorLaw β H (fun l => (x l).2))) (L.prod L) := by
  intro H G u v L
  obtain ⟨one₁,one₂⟩ := forest_repaint_held_one F x
  have h₁ := wilson_single_exterior_law_repaint hβ H u (fun l => (x l).1)
  have h₂ := wilson_single_exterior_law_repaint hβ H v (fun l => (x l).2)
  rw [one₁] at h₁
  rw [one₂] at h₂
  let _ := wilson_single_shell_exterior_probability hβ H (fun l => (x l).1)
  let _ := wilson_single_shell_exterior_probability hβ H (fun l => (x l).2)
  let _ := wilson_single_shell_exterior_probability hβ H (fun _ => (1 : SUtwo.El))
  exact h₁.prod h₂


theorem forest_history_repaint_join {B : Finset (PinnedLink N a n)}
    (F : HeldShellForest B) (x : ShellInteriorField F.frameSupport)
    (y : WilsonShellExteriorLeaf F.frameSupport × WilsonShellExteriorLeaf F.frameSupport) :
    let H := F.frameSupport
    let G := F.onFrameSupport
    let u := fun r => (G.transport x r).1
    let v := fun r => (G.transport x r).2
    forestBasedHistory G (joinStationaryShell H (x,zipShellExterior H y)) =
      joinStationaryShell H ((fun _ => 1),zipShellExterior H
        (repaintSingleExterior H u y.1,repaintSingleExterior H v y.2)) := by
  intro H G u v
  let t := (repaintSingleExterior H u y.1,repaintSingleExterior H v y.2)
  let z := joinStationaryShell H (x,zipShellExterior H y)
  let z' := joinStationaryShell H ((fun _ => 1),zipShellExterior H t)
  have hist := forest_based_history_sheets G z
  dsimp only at hist
  change forestBasedHistory G z =
    ((repaint a z.1.1 (fun w => (G.transport ((joinStationaryShell H).symm z).1 w).1),
      repaint a z.1.2 (fun w => (G.transport ((joinStationaryShell H).symm z).1 w).2)),
      fun k => (repaint a (z.2 k).1 (fun w => (G.transport ((joinStationaryShell H).symm z).1 w).1),
        repaint a (z.2 k).2 (fun w => (G.transport ((joinStationaryShell H).symm z).1 w).2))) at hist
  have head : ((joinStationaryShell H).symm z).1 = x := by
    simp only [z,(joinStationaryShell H).symm_apply_apply]
  simp only [head] at hist
  have done₁ := join_single_shell_repaint H u (fun l => (x l).1) y.1
  have done₂ := join_single_shell_repaint H v (fun l => (x l).2) y.2
  dsimp only at done₁ done₂
  obtain ⟨one₁,one₂⟩ := forest_repaint_held_one F x
  rw [one₁] at done₁
  rw [one₂] at done₂
  obtain ⟨first,second⟩ := join_shell_replica_projection H x y
  obtain ⟨first',second'⟩ := join_shell_replica_projection H (fun _ => 1) t
  change (z.1.1,fun j => (z.2 j).1) = _ at first
  change (z.1.2,fun j => (z.2 j).2) = _ at second
  change (z'.1.1,fun j => (z'.2 j).1) = _ at first'
  change (z'.1.2,fun j => (z'.2 j).2) = _ at second'
  let paint (u : Thread SUtwo a n) (w : Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)) :=
    (repaint a w.1 u,fun j => repaint a (w.2 j) u)
  have e₁ : paint u (z.1.1,fun j => (z.2 j).1) = (z'.1.1,fun j => (z'.2 j).1) :=
    (congrArg (paint u) first).trans (done₁.symm.trans first'.symm)
  have e₂ : paint v (z.1.2,fun j => (z.2 j).2) = (z'.1.2,fun j => (z'.2 j).2) :=
    (congrArg (paint v) second).trans (done₂.symm.trans second'.symm)
  change forestBasedHistory G z = z'
  rw [hist]
  let X := Leaf SUtwo a n × (Fin N → Leaf SUtwo a n)
  apply Prod.ext
  · exact Prod.ext (congrArg (fun q : X => q.1) e₁) (congrArg (fun q : X => q.1) e₂)
  · exact funext fun j => Prod.ext (congrArg (fun q : X => q.2 j) e₁)
      (congrArg (fun q : X => q.2 j) e₂)

private theorem measurable_forest_based_history {R : Finset (PinnedLink N a n)}
    (F : HeldShellForest R) : Measurable (forestBasedHistory F) := by
  let Z := PairedHistory N a n
  let x : Z → ShellInteriorField R := fun z => ((joinStationaryShell R).symm z).1
  let u (z : Z) (r : Row a n) := (F.transport (x z) r).1
  let v (z : Z) (r : Row a n) := (F.transport (x z) r).2
  have xm : Measurable x := measurable_fst.comp (joinStationaryShell R).symm.measurable
  have um (r : Row a n) : Measurable (fun z => u z r) :=
    (F.continuous_transport r).fst.measurable.comp xm
  have vm (r : Row a n) : Measurable (fun z => v z r) :=
    (F.continuous_transport r).snd.measurable.comp xm
  have paint (U : Z → Thread SUtwo a n) (Um : ∀ r, Measurable (fun z => U z r))
      (P : Z → Leaf SUtwo a n) (Pm : Measurable P) : Measurable (fun z => repaint a (P z) (U z)) := by
    apply measurable_pi_lambda
    intro e
    exact ((Um e.1).mul ((measurable_pi_apply e).comp Pm)).mul ((Um (forward a e.1 e.2)).inv)
  have eq : forestBasedHistory F =
      fun z => ((repaint a z.1.1 (u z),repaint a z.1.2 (v z)),
        fun j => (repaint a (z.2 j).1 (u z),repaint a (z.2 j).2 (v z))) :=
    funext (forest_based_history_sheets F)
  rw [eq]
  refine ((paint u um _ measurable_fst.fst).prodMk (paint v vm _ measurable_fst.snd)).prodMk ?_
  exact measurable_pi_lambda _ fun j =>
    (paint u um _ (((measurable_pi_apply j).comp measurable_snd).fst)).prodMk
      (paint v vm _ (((measurable_pi_apply j).comp measurable_snd).snd))

/-- The whole based history has a single conditional-law representation:
use one fixed exterior law for both replicas and the identity held field.
Any bounded measurable joint read, including the original survival weight
times a signed action, can be carried through this map. -/
theorem forest_based_common_pair_integral {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (f : PairedHistory N a n → ℝ) (fb : BM f) :
    let H := F.frameSupport
    let G := F.onFrameSupport
    let L := wilsonSingleShellExteriorLaw β H (fun _ => 1)
    (∫ z,f (forestBasedHistory G z) ∂wilsonStationaryPairPathLaw β N) =
      ∫ y,f (joinStationaryShell H ((fun _ => 1),zipShellExterior H y)) ∂L.prod L := by
  intro H G L
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let interior := Measure.pi (fun _ : {l // wilsonShellInterior H l} => SUtwo.probHaar.prod SUtwo.probHaar)
  let ff (z : PairedHistory N a n) := f (forestBasedHistory G z)
  let read (y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H) :=
    f (joinStationaryShell H ((fun _ => 1),zipShellExterior H y))
  have ffB : BM ff := Replica.bm_comp fb (measurable_forest_based_history G)
  have readM : Measurable read := fb.1.comp
    ((joinStationaryShell H).measurable.comp (measurable_const.prodMk (by
      unfold zipShellExterior
      exact (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_pi_lambda _ fun l =>
          ((measurable_pi_apply l).comp measurable_fst.snd).prodMk
            ((measurable_pi_apply l).comp measurable_snd.snd)))))
  have unit := wilson_stationary_pair_path_integral_normalized_shell hβ H (fun _ => 1) (BM.const 1)
  have total : (∫ x, wilsonHeldPairWeight β H x ∂interior) = 1 := by
    let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
    have fiber (x : ShellInteriorField H) : (∫ _y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H, (1:ℝ)
        ∂(wilsonSingleShellExteriorLaw β H (fun l => (x l).1)).prod
          (wilsonSingleShellExteriorLaw β H (fun l => (x l).2))) = 1 := by
      let _ := wilson_single_shell_exterior_probability hβ H (fun l => (x l).1)
      let _ := wilson_single_shell_exterior_probability hβ H (fun l => (x l).2)
      simp
    change (∫ _z, (1:ℝ) ∂μ) = _ at unit
    rw [integral_const,probReal_univ,one_smul] at unit
    simpa only [fiber,mul_one] using unit.symm
  change (∫ z,ff z ∂μ) = ∫ y,read y ∂L.prod L
  rw [wilson_stationary_pair_path_integral_normalized_shell hβ H ff ffB]
  have one (x : ShellInteriorField H) :
      (∫ y,ff (joinStationaryShell H (x,zipShellExterior H y))
        ∂(wilsonSingleShellExteriorLaw β H (fun l => (x l).1)).prod
          (wilsonSingleShellExteriorLaw β H (fun l => (x l).2))) = ∫ y,read y ∂L.prod L := by
    have mp := forest_common_exterior_law hβ F x
    let u := fun r => (G.transport x r).1
    let v := fun r => (G.transport x r).2
    let T (y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H) :=
      (repaintSingleExterior H u y.1,repaintSingleExterior H v y.2)
    let P := (wilsonSingleShellExteriorLaw β H (fun l => (x l).1)).prod
      (wilsonSingleShellExteriorLaw β H (fun l => (x l).2))
    have mapEq : P.map T = L.prod L := mp.map_eq
    have tM : Measurable T := mp.measurable
    have h : (∫ y, read y ∂P.map T) = ∫ y, read (T y) ∂P :=
      integral_map tM.aemeasurable readM.aestronglyMeasurable
    rw [mapEq] at h
    rw [h]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => congrArg f (forest_history_repaint_join F x y)
  simp_rw [one]
  rw [integral_mul_const,total,one_mul]



/-- A single common pair law for an entire family of physical cut actions.
This transports the signed parity action, the ordered survival product,
and joint reads of both with the same normalized exterior measure. -/
theorem forest_cut_actions_common_joint_integral {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    {ι : Type*} (C : ι → Finset (PinnedLink N a n))
    (buffer : ∀ k, ∀ e : Tile a n, (Fin.last N,e) ∉ C k)
    (Φ : (ι → ℝ) → ℝ) (hc : Continuous Φ) :
    let H := F.frameSupport
    let G := F.onFrameSupport
    let L := wilsonSingleShellExteriorLaw β H (fun _ => 1)
    (∫ z,Φ (fun k => heldFramedMaskAction β H G.frame (C k) z)
      ∂wilsonStationaryPairPathLaw β N) =
      ∫ y,let w := joinStationaryShell H ((fun _ => 1),zipShellExterior H y)
          Φ (fun k => pinnedContourLogAction β w.1 w.2 (C k)) ∂L.prod L := by
  intro H G L
  let f (z : PairedHistory N a n) := Φ (fun k => pinnedContourLogAction β z.1 z.2 (C k))
  have fc : Continuous f := hc.comp (continuous_pi fun k => pinned_contour_joint_log_action_continuous hβ (C k))
  obtain ⟨K,cap⟩ := (isCompact_univ.image fc.abs).bddAbove
  have fb : BM f := ⟨fc.measurable,K,fun z => cap ⟨z,Set.mem_univ _,rfl⟩⟩
  have law := forest_based_common_pair_integral hβ F f fb
  change _ = ∫ y,f (joinStationaryShell H ((fun _ => 1),zipShellExterior H y)) ∂L.prod L
  rw [← law]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => congrArg Φ (funext fun k => ?_)
  let q := repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z
  let b := forestBasedHistory G z
  change pinnedContourLogAction β q.1 q.2 (C k) = pinnedContourLogAction β b.1 b.2 (C k)
  apply Finset.sum_congr rfl
  intro i hi
  have nv : i ≠ Sum.inl () := fun eq =>
    pinned_vacuum_off_contour (C k) (.inr (buffer k)) (eq ▸ hi)
  exact (forest_based_log_charge β G z (C k) i nv).symm


end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

local instance (R : Finset (PinnedLink N a n)) : DecidablePred (wilsonShellInterior R) :=
  fun v => inferInstanceAs (Decidable ((v.1.succ,v.2) ∈ R))

/-! ### The whole signed parity action on the common law -/

private theorem bm_of_continuous_history {f : PairedHistory N a n → ℝ} (fc : Continuous f) : BM f := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn fc.continuousOn
  exact ⟨fc.measurable,C,fun w => by simpa [Real.norm_eq_abs] using hC w (Set.mem_univ _)⟩

/-- **Common-law form of the complete signed parity action.** After the
face-to-return map and the exterior gauge transport, the mean signed
action of the complete native odd exchange equals the sum over the actual
off-match parity roster (all stages, exterior faces included) of the means
of the signed charges, read on the identity held field, under two
independent copies of one fixed normalized exterior law. -/
theorem native_parity_signed_common_law {β : ℝ} (hβ : 0 ≤ β)
    {B : Finset (PinnedLink N a n)} (F : HeldShellForest B)
    (source : Finset (PinnedLink N a n)) (M : ℕ)
    (top : ∀ e : Tile a n, (Fin.last N,e) ∉ pinnedContourLayers source M) :
    let H := F.frameSupport
    let G := F.onFrameSupport
    let P := heldCutParity (nativeFreeLayerCut H source) M
    let L := wilsonSingleShellExteriorLaw β H (fun _ => 1)
    let J (y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H) :=
      joinStationaryShell H ((fun _ => 1),zipShellExterior H y)
    (∫ z,heldFramedMaskAction β H G.frame P z ∂wilsonStationaryPairPathLaw β N) =
      ∑ i ∈ pinnedCutInteractionsOffMatches H P,
        ∫ y,pinnedInteractionLogCharge β (J y).1 (J y).2 P i ∂L.prod L := by
  classical
  intro H G P L J
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  have sub : ∀ k ≤ M, heldCutParity (nativeFreeLayerCut H source) k ⊆ pinnedContourLayers source M := by
    intro k
    induction k with
    | zero => intro _; simp [heldCutParity]
    | succ k ih =>
      intro hk
      refine Finset.symmDiff_subset_union.trans (Finset.union_subset (ih (by omega)) ?_)
      exact Finset.sdiff_subset.trans (pinned_contour_layers_mono source (by omega))
  have vac : (.inl () : PinnedInteraction N a n) ∉ pinnedCutInteractions P := by
    intro h
    obtain ⟨_,⟨u,hu,uin⟩,_⟩ := Finset.mem_filter.mp h
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
    exact top e (sub M le_rfl uin)
  let S := pinnedCutInteractionsOffMatches H P
  let f (w : PairedHistory N a n) := ∑ i ∈ S,pinnedInteractionLogCharge β w.1 w.2 P i
  have fc (i : PinnedInteraction N a n) : Continuous fun w : PairedHistory N a n =>
      pinnedInteractionLogCharge β w.1 w.2 P i := pinned_interaction_joint_log_charge_continuous hβ P i
  have fb : BM f := bm_of_continuous_history (continuous_finset_sum _ fun i _ => fc i)
  have point (z : PairedHistory N a n) : heldFramedMaskAction β H G.frame P z = f (forestBasedHistory G z) := by
    let q := repaintPairedHistory (G.frame ((joinStationaryShell H).symm z).1)⁻¹ z
    have sum := pinned_contour_log_action_eq_off_match_sum β q.1 q.2 H P
      (fun v hv => F.frameSupport_agrees z v hv)
    change pinnedContourLogAction β q.1 q.2 P = _
    rw [sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have nv : i ≠ .inl () := fun h => vac (h ▸ pinned_cut_off_matches_subset H P hi)
    exact (forest_based_log_charge β G z P i nv).symm
  simp_rw [point]
  rw [forest_based_common_pair_integral hβ F f fb]
  have each (i : PinnedInteraction N a n) :
      Integrable (fun y => pinnedInteractionLogCharge β (J y).1 (J y).2 P i) (L.prod L) := by
    let _ := wilson_single_shell_exterior_probability hβ H (fun _ => (1 : SUtwo.El))
    have jm : Measurable J := (joinStationaryShell H).measurable.comp (measurable_const.prodMk (by
      unfold zipShellExterior
      exact (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_pi_lambda _ fun l =>
          ((measurable_pi_apply l).comp measurable_fst.snd).prodMk
            ((measurable_pi_apply l).comp measurable_snd.snd))))
    exact (Replica.bm_comp (bm_of_continuous_history (fc i)) jm).int
  exact integral_finsetSum _ fun i _ => each i


/-- One sheet's read at a spacetime address on the identity held field. -/
def commonSheetLink (H : Finset (PinnedLink N a n)) (t : Fin (N+1)) (e : Tile a n)
    (y : WilsonShellExteriorLeaf H) : SUtwo.El :=
  Fin.cons (α := fun _ => Leaf SUtwo a n) (joinSingleShell H (fun _ => 1) y).1
    (joinSingleShell H (fun _ => 1) y).2 t e

theorem common_join_link (H : Finset (PinnedLink N a n))
    (y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H) (t : Fin (N+1)) (e : Tile a n) :
    let w := joinStationaryShell H ((fun _ => 1),zipShellExterior H y)
    pinnedHistoryLink w.1 w.2 (t,e) = (commonSheetLink H t e y.1,commonSheetLink H t e y.2) := by
  intro w
  obtain ⟨p₁,p₂⟩ := join_shell_replica_projection H (fun _ => 1) y
  change (w.1.1,fun j => (w.2 j).1) = joinSingleShell H (fun _ => 1) y.1 at p₁
  change (w.1.2,fun j => (w.2 j).2) = joinSingleShell H (fun _ => 1) y.2 at p₂
  unfold commonSheetLink
  rw [← p₁,← p₂]
  induction t using Fin.cases <;> rfl

theorem common_sheet_link_measurable (H : Finset (PinnedLink N a n)) (t : Fin (N+1)) (e : Tile a n) :
    Measurable (commonSheetLink H t e) := by
  have jm : Measurable fun y : WilsonShellExteriorLeaf H => joinSingleShell H (fun _ => 1) y :=
    (join_single_shell_measurable H).comp (measurable_const.prodMk measurable_id)
  unfold commonSheetLink
  induction t using Fin.cases with
  | zero => exact (measurable_pi_apply e).comp jm.fst
  | succ j => exact (measurable_pi_apply e).comp ((measurable_pi_apply j).comp jm.snd)

set_option maxHeartbeats 800000 in
/-- **Temporal roster term on the common law.** A crossing temporal straddler
of any cut has common-law mean equal to twice `β` times the covariance, under
the single fixed exterior law, of the lifted reads at its two endpoints. -/
theorem common_temporal_charge_covariance {β : ℝ} (hβ : 0 ≤ β)
    (H C : Finset (PinnedLink N a n)) (j : Fin N) (e : Tile a n)
    (cross : ((j.castSucc,e) ∈ C ↔ (j.succ,e) ∉ C)) :
    let L := wilsonSingleShellExteriorLaw β H (fun _ => 1)
    let J (y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H) :=
      joinStationaryShell H ((fun _ => 1),zipShellExterior H y)
    let g (t : Fin (N+1)) (y : WilsonShellExteriorLeaf H) : ℍ[ℝ] := Orient.lift (commonSheetLink H t e y)
    (∫ y,pinnedInteractionLogCharge β (J y).1 (J y).2 C (.inr (j,.inl e)) ∂L.prod L) =
      2*β*((∫ y,inner ℝ (g j.castSucc y) (g j.succ y) ∂L)-
        inner ℝ (∫ y,g j.castSucc y ∂L) (∫ y,g j.succ y ∂L)) := by
  intro L J g
  let _ := wilson_single_shell_exterior_probability hβ H (fun _ => (1 : SUtwo.El))
  have lc : Continuous fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ]) :=
    continuous_subtype_val.comp Orient.lift_cont
  have gm (t : Fin (N+1)) : Measurable (g t) := lc.measurable.comp (common_sheet_link_measurable H t e)
  have gb (t : Fin (N+1)) (y) : ‖g t y‖ ≤ 1 := (Orient.lift_norm _).le
  have gi (t : Fin (N+1)) : Integrable (g t) L :=
    Integrable.of_bound (gm t).aestronglyMeasurable 1 (Eventually.of_forall (gb t))
  have ib {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (u v : X → ℍ[ℝ])
      (um : Measurable u) (vm : Measurable v) (ub : ∀ x, ‖u x‖ ≤ 1) (vb : ∀ x, ‖v x‖ ≤ 1) :
      Integrable (fun x => inner ℝ (u x) (v x)) ν := by
    refine Integrable.of_bound (um.inner vm).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [ub x,vb x,norm_nonneg (u x),norm_nonneg (v x)])
  have point (y : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H) :
      pinnedInteractionLogCharge β (J y).1 (J y).2 C (.inr (j,.inl e)) =
        β*inner ℝ (g j.castSucc y.1-g j.castSucc y.2) (g j.succ y.1-g j.succ y.2) := by
    rw [pinned_temporal_log_charge_of_crossing β _ _ C j e cross,pinned_plaquette_crossing_inner]
    have l₀ := common_join_link H y j.castSucc e
    have l₁ := common_join_link H y j.succ e
    simp only at l₀ l₁
    simp only [J,l₀,l₁,g]
  simp_rw [point]
  rw [integral_const_mul]
  have prod := paired_discrepancy_product_mean L L (g j.castSucc) (g j.succ) (g j.castSucc) (g j.succ)
    (gi _) (gi _) (gi _) (gi _) (ib L _ _ (gm _) (gm _) (gb _) (gb _)) (ib L _ _ (gm _) (gm _) (gb _) (gb _))
    (ib (L.prod L) (fun w : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H => g j.castSucc w.1)
      (fun w : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H => g j.succ w.2) ((gm _).comp measurable_fst)
      ((gm _).comp measurable_snd) (fun _ => gb _ _) (fun _ => gb _ _))
    (ib (L.prod L) (fun w : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H => g j.castSucc w.2)
      (fun w : WilsonShellExteriorLeaf H × WilsonShellExteriorLeaf H => g j.succ w.1) ((gm _).comp measurable_snd)
      ((gm _).comp measurable_fst) (fun _ => gb _ _) (fun _ => gb _ _))
  rw [prod]
  ring

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-! ### The reference separators placed by the entire interaction support -/

/-- With the full native layers as marks, a marked path of cost below the
mark depth has not left the layer of its cost. Each crossing of an actual
interaction moves at most one layer outward and pays one mark. -/
theorem pinned_marked_reach_within_layers (H L : Finset (PinnedLink N a n)) (K : ℕ) :
    ∀ {d : ℕ} {v : PinnedLink N a n}, PinnedMarkedReach H L (pinnedContourLayers L K) d v →
      d < K → v ∈ pinnedContourLayers L d := by
  classical
  intro d v path
  induction path with
  | seed hv => intro _; exact hv
  | @cross d i v w hv hw _ ih =>
    intro small
    have inside : v ∈ pinnedContourLayers L d := ih (by
      have : d ≤ d+pinnedMarkedToll (pinnedContourLayers L K) v w := Nat.le_add_right _ _
      omega)
    have marked : v ∈ pinnedContourLayers L K := pinned_contour_layers_mono L (by
      have : d ≤ d+pinnedMarkedToll (pinnedContourLayers L K) v w := Nat.le_add_right _ _
      omega) inside
    have toll : pinnedMarkedToll (pinnedContourLayers L K) v w = 1 := by
      simp [pinnedMarkedToll,marked]
    rw [toll]
    change w ∈ pinnedContourGrow (pinnedContourLayers L d)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,
      (Finset.mem_sdiff.mp hw).1,v,(Finset.mem_sdiff.mp hv).1,inside⟩)

/-- **Reference separators from complete interaction coverage.** Marking the
full native layers of depth `2M` around the terminal reads, and fixing any
reads outside them, the first-arrival levels give `M` nested complete cuts
with the prescribed endpoint colours. Each has no straddler outside the held
frame and its own marks; the marks are disjoint actual native addresses;
and every straddler of an earlier cut lies entirely inside every later one. -/
theorem native_reference_separators (H L D : Finset (PinnedLink N a n)) (M : ℕ)
    (far : Disjoint D (pinnedContourLayers L (2*M))) :
    ∃ (R P : Fin M → Finset (PinnedLink N a n)), Monotone R ∧
      (∀ k, L ⊆ R k ∧ Disjoint (R k) D ∧ P k ⊆ pinnedContourLayers L (2*M) \ H ∧
        pinnedCutInteractionsOffMatches (H ∪ P k) (R k) = ∅) ∧
      (∀ j k, j ≠ k → Disjoint (P j) (P k)) ∧
      ∀ j k, j < k → ∀ i ∈ pinnedCutInteractionsOffMatches H (R j),
        pinnedUnmatchedSupport H i ⊆ R k := by
  apply pinned_marked_reach_builds_exterior_monochromatic_separators H L D _ M
  intro d hd v hv path
  have inside := pinned_marked_reach_within_layers H L (2*M) path hd
  exact Finset.disjoint_left.mp far hv (pinned_contour_layers_mono L hd.le inside)

end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion symmDiff

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

set_option maxHeartbeats 1600000 in
/-- Hold a forest through the actual placed source route support.
Its closing addresses are the rest of that support, each with an
exact root equation. The completed exchange holds the whole source
read and exchanges the separated target read, so the actual refined
covariance is bounded by the odds of the closing-address flip alone. -/
theorem refined_wilson_covariance_le_source_forest_closing
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hN : 0 < Nf)
    {β : ℝ} (hβ : 0 ≤ β)
    (s u : Fin (N+1)) (S D : Finset (Tile a n))
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let c := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let c := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks c.1 c.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    let Source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let Target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    (∀ e : Tile a nf, (0,e) ∉ Source) → Disjoint Source Target →
    ∃ F : HeldShellForest Source,
      F.frameSupport ⊆ Source ∧
      (∀ l : WilsonFreeHistoryLink Nf a nf, (l.1.succ,l.2) ∈ Source →
        F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2)) ∧
      |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤
        (Df*Dg)/2*(∫ z,|contourOdds (heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame
          (Source \ F.frameSupport) z)| ∂wilsonStationaryPairPathLaw β Nf) := by
  classical
  intro Source Target pad sep
  obtain ⟨F,_,roots,_⟩ := held_shell_forest_on_with_depth_bound Source Source (subset_refl _) hN
  refine ⟨F,F.frameSupport_subset,roots,?_⟩
  let H := F.frameSupport
  let X := Source \ H
  let U := F.onFrameSupport.frame
  have Um : Measurable U := F.onFrameSupport.continuous_frame.measurable
  have whole : H ∪ X = Source := Finset.union_sdiff_of_subset F.frameSupport_subset
  have safe (e : Tile a nf) : (0,e) ∉ H ∪ X := by
    rw [whole]; exact pad e
  have mem (r : Fin (N+1)) (T : Finset (Tile a n)) (e : Tile a n) (he : e ∈ T)
      (l : Edge (Site nf)) (hl : l ∈ returnReadLinks (refinedWilsonCoreRoute sigma m t b nf (r,e)).1
        (refinedWilsonCoreRoute sigma m t b nf (r,e)).2)
      (space : l.2 ≠ a) (time : (l.1 a).val < Nf+1) :
      wilsonFineHistoryAddress l space time ∈ refinedWilsonSliceCoreSupport sigma m t b nf Nf r T := by
    refine Finset.mem_biUnion.mpr ⟨e,he,?_⟩
    unfold wilsonFineRouteSupport
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,space,time,rfl⟩
  have src : ∀ e ∈ S, let core := refinedWilsonCoreRoute sigma m t b nf (s,e)
      WilsonFineRouteColor (H ∪ X) core.1 core.2 true := by
    intro e he core l hl space
    refine ⟨recordSrc e he l hl,?_⟩
    rw [whole]
    exact ⟨fun _ => rfl,fun _ => mem s S e he l hl space _⟩
  have tgt : ∀ e ∈ D, let core := refinedWilsonCoreRoute sigma m t b nf (u,e)
      WilsonFineRouteColor (H ∪ X) core.1 core.2 false := by
    intro e he core l hl space
    refine ⟨recordEnd e he l hl,?_⟩
    rw [whole]
    have out := mem u D e he l hl space (recordEnd e he l hl)
    exact ⟨fun h => (Finset.disjoint_left.mp sep h out).elim,fun h => Bool.noConfusion h⟩
  let read := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
  have odd : ∀ z, read (exchangeSelectedShell (H ∪ X)
      (extendHeldShellFrame Finset.subset_union_left U) z) = -read z :=
    refined_wilson_pair_readout_odd sigma m t b direction hn (H ∪ X) _ safe s u S D
      srcChart endChart src tgt f g fLocal gLocal fInv gInv
  have cap (z) : |read z| ≤ Df*Dg := by
    unfold read refinedWilsonPairReadout
    rw [abs_mul]
    exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0
  have h := selected_shell_completed_odd_read_survival hβ H X U Um safe
    (fun z _ hv => F.frameSupport_agrees z _ hv) read
    (refined_wilson_pair_readout_bm sigma m t b s u f g fb gb) cap odd
  unfold read at h
  dsimp only at h
  rw [refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb,
    abs_mul,show |(2:ℝ)| = 2 by norm_num] at h
  change 2*|refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤ Df*Dg*_ at h
  nlinarith only [h]


/-- A source-forest action reads only the original source core and
the plaquettes incident to it. Edits outside that support cannot
lower the payment of this completed cut. -/
theorem source_forest_closing_action_congr_on_grow (β : ℝ)
    (S : Finset (PinnedLink N a n)) (F : HeldShellForest S)
    (z w : PairedHistory N a n)
    (agree : ∀ v ∈ pinnedContourGrow S,
      pinnedHistoryLink z.1 z.2 v = pinnedHistoryLink w.1 w.2 v) :
    heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (S \ F.frameSupport) z =
      heldFramedMaskAction β F.frameSupport F.onFrameSupport.frame (S \ F.frameSupport) w := by
  classical
  let H := F.frameSupport
  let E := S \ H
  let U := F.onFrameSupport.frame
  let V := extendHeldShellFrame (R := H ∪ E) Finset.subset_union_left U
  have shape : H ∪ E = S := Finset.union_sdiff_of_subset F.frameSupport_subset
  have matchHeld (y : PairedHistory N a n) (v : PinnedLink N a n) (hv : v ∈ H) :=
    F.frameSupport_agrees y v hv
  rw [← selected_shell_completion_action β H E U matchHeld z,
    ← selected_shell_completion_action β H E U matchHeld w]
  apply selected_shell_log_action_congr β (H ∪ E) V z w
  · intro v hv
    rw [shape] at hv
    exact agree v (Finset.mem_union_left _ hv)
  · intro i hi v hv
    rw [shape] at hi
    obtain ⟨_,⟨u,hu,inside⟩,_⟩ := Finset.mem_filter.mp hi
    exact agree v (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hv,u,hu,inside⟩))


end

end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- The first actual interaction layer reached by an address, with
an extra value for addresses beyond the placed collar. -/
def pinnedRampDepth (S : Finset (PinnedLink N a n)) (K : ℕ) (v : PinnedLink N a n) : ℕ := by
  classical
  exact if h : ∃ j ≤ K, v ∈ pinnedContourLayers S j then Nat.find h else K+1

theorem pinned_ramp_depth_le_iff (S : Finset (PinnedLink N a n)) {K k : ℕ}
    (hk : k ≤ K) (v : PinnedLink N a n) :
    pinnedRampDepth S K v ≤ k ↔ v ∈ pinnedContourLayers S k := by
  classical
  unfold pinnedRampDepth
  split
  · rename_i yes
    exact ⟨fun le => pinned_contour_layers_mono S le (Nat.find_spec yes).2,
      fun mem => Nat.find_min' yes ⟨hk,mem⟩⟩
  · rename_i no
    exact ⟨fun le => False.elim (by omega),fun mem => (no ⟨k,hk,mem⟩).elim⟩

private theorem pinned_ramp_depth_capped (S : Finset (PinnedLink N a n))
    (K : ℕ) (v : PinnedLink N a n) : pinnedRampDepth S K v ≤ K+1 := by
  classical
  unfold pinnedRampDepth
  split
  · rename_i h
    exact (Nat.find_spec h).1.trans (Nat.le_succ _)
  · rfl

/-- Any two addresses of the same native plaquette have first
arrival levels differing by at most one, even off the chart. -/
theorem pinned_ramp_depth_step (S : Finset (PinnedLink N a n)) (K : ℕ)
    (i : PinnedInteraction N a n) {v w : PinnedLink N a n}
    (hv : v ∈ pinnedInteractionSupport i) (hw : w ∈ pinnedInteractionSupport i) :
    pinnedRampDepth S K w ≤ pinnedRampDepth S K v+1 := by
  classical
  by_cases near : pinnedRampDepth S K v+1 ≤ K
  · have inside : v ∈ pinnedContourLayers S (pinnedRampDepth S K v) :=
      (pinned_ramp_depth_le_iff S (by omega) v).mp le_rfl
    have next : w ∈ pinnedContourLayers S (pinnedRampDepth S K v+1) := by
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hw,v,hv,inside⟩
    exact (pinned_ramp_depth_le_iff S near w).mpr next
  · exact (pinned_ramp_depth_capped S K w).trans (by omega)

/-- The integer tent starts at zero on the source, peaks on
layer L, and has returned to zero by layer 2L. -/
def pinnedRampHeight (S : Finset (PinnedLink N a n)) (L : ℕ) (v : PinnedLink N a n) : ℕ :=
  let d := pinnedRampDepth S (2*L) v
  min d (2*L-d)

theorem pinned_ramp_height_zero_at_source (S : Finset (PinnedLink N a n))
    (L : ℕ) {v : PinnedLink N a n} (hv : v ∈ S) : pinnedRampHeight S L v = 0 := by
  have zero := (pinned_ramp_depth_le_iff S (Nat.zero_le (2*L)) v).mpr hv
  have eq : pinnedRampDepth S (2*L) v = 0 := Nat.eq_zero_of_le_zero zero
  simp [pinnedRampHeight,eq]

theorem pinned_ramp_height_zero_off_collar (S : Finset (PinnedLink N a n))
    (L : ℕ) {v : PinnedLink N a n} (hv : v ∉ pinnedContourLayers S (2*L)) :
    pinnedRampHeight S L v = 0 := by
  have far : ¬ pinnedRampDepth S (2*L) v ≤ 2*L :=
    fun h => hv ((pinned_ramp_depth_le_iff S le_rfl v).mp h)
  unfold pinnedRampHeight
  simp only [show 2*L-pinnedRampDepth S (2*L) v = 0 by omega,min_zero]

/-- Normalizing the tent by its width gives the exact temporal
increment bound on all incident physical plaquette slots. -/
theorem pinned_ramp_fraction_step (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (i : PinnedInteraction N a n) {v w : PinnedLink N a n}
    (hv : v ∈ pinnedInteractionSupport i) (hw : w ∈ pinnedInteractionSupport i) :
    |(pinnedRampHeight S L v:ℝ)/(L:ℝ) - (pinnedRampHeight S L w:ℝ)/(L:ℝ)| ≤ 1/(L:ℝ) := by
  have h₁ := pinned_ramp_depth_step S (2*L) i hv hw
  have h₂ := pinned_ramp_depth_step S (2*L) i hw hv
  have a : pinnedRampHeight S L v ≤ pinnedRampHeight S L w+1 := by
    dsimp only [pinnedRampHeight]
    omega
  have b : pinnedRampHeight S L w ≤ pinnedRampHeight S L v+1 := by
    dsimp only [pinnedRampHeight]
    omega
  have a' : (pinnedRampHeight S L v:ℝ) ≤ (pinnedRampHeight S L w:ℝ)+1 := by exact_mod_cast a
  have b' : (pinnedRampHeight S L w:ℝ) ≤ (pinnedRampHeight S L v:ℝ)+1 := by exact_mod_cast b
  have Lp : (0:ℝ)<L := by exact_mod_cast L0
  rw [← sub_div,abs_div,abs_of_pos Lp]
  apply div_le_div_of_nonneg_right _ Lp.le
  exact abs_le.mpr ⟨by linarith only [b'],by linarith only [a']⟩

/-- The true exchange is the cut at the peak of the ramp. A
straddling pair has successive first arrivals L and L+1, rather
than a one-step jump from an unedited source. -/
theorem pinned_ramp_peak_crossing (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (i : PinnedInteraction N a n) {v w : PinnedLink N a n}
    (hv : v ∈ pinnedInteractionSupport i) (hw : w ∈ pinnedInteractionSupport i)
    (inside : v ∈ pinnedContourLayers S L) (outside : w ∉ pinnedContourLayers S L) :
    pinnedRampHeight S L v = L ∧ pinnedRampHeight S L w = L-1 := by
  have within : L ≤ 2*L := by omega
  have h₁ := (pinned_ramp_depth_le_iff S within v).mpr inside
  have h₂ : L < pinnedRampDepth S (2*L) w := lt_of_not_ge (fun h =>
    outside ((pinned_ramp_depth_le_iff S within w).mp h))
  have step := pinned_ramp_depth_step S (2*L) i hv hw
  have dv : pinnedRampDepth S (2*L) v = L := by omega
  have dw : pinnedRampDepth S (2*L) w = L+1 := by omega
  simp only [pinnedRampHeight,dv,dw]
  omega

/-- Applying the longer time guard for the complete collar preserves
the actual endpoints. The parent and terminal slices are untouched
by both the cut at level L and the rotation profile supported out
to level 2L. -/
theorem pinned_ramp_placed_guards (S Target : Finset (PinnedLink N a n)) (L : ℕ)
    (pad : ∀ v ∈ S, 2*L < v.1.val ∧ v.1.val+2*L < N)
    (gap : ∀ v ∈ S, ∀ w ∈ Target, v.1.val+2*L < w.1.val) :
    (∀ v ∈ S, pinnedRampHeight S L v = 0) ∧
    (∀ v ∈ Target, pinnedRampHeight S L v = 0) ∧
    (∀ e : Tile a n, (0,e) ∉ pinnedContourLayers S (2*L) ∧
      (Fin.last N,e) ∉ pinnedContourLayers S (2*L)) ∧
    S ⊆ pinnedContourLayers S L ∧ Disjoint (pinnedContourLayers S L) Target := by
  have clear (w) (hw : w ∈ Target) : w ∉ pinnedContourLayers S (2*L) := by
    intro h
    obtain ⟨v,hv,late,_⟩ := pinned_contour_layers_time_witness S (2*L) w h
    exact (not_lt.mpr late) (gap v hv w hw)
  refine ⟨fun _ hv => pinned_ramp_height_zero_at_source S L hv,
    fun w hw => pinned_ramp_height_zero_off_collar S L (clear w hw),?_,
    pinned_contour_layers_mono S (Nat.zero_le L),?_⟩
  · intro e
    constructor
    · intro h
      obtain ⟨v,hv,_,early⟩ := pinned_contour_layers_time_witness S (2*L) (0,e) h
      have p := (pad v hv).1
      simp only [Fin.val_zero,zero_add] at early
      omega
    · intro h
      obtain ⟨v,hv,late,_⟩ := pinned_contour_layers_time_witness S (2*L) (Fin.last N,e) h
      exact (not_lt.mpr late) (pad v hv).2
  · exact Finset.disjoint_left.mpr fun v hv hw =>
      clear v hw (pinned_contour_layers_mono S (by omega) hv)


/-- The exchange at the peak of the placed ramp still reverses
the actual physical read. Its forest and closing members belong
to the full thickened cut, not just to the original route graph. -/
theorem refined_wilson_peak_forest_exchange
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hN : 0 < Nf)
    (s u : Fin (N+1)) (S D : Finset (Tile a n)) {L : ℕ} (L0 : 0 < L)
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    let source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let cut := pinnedContourLayers source L
    (∀ v ∈ source, 2*L < v.1.val) →
    (∀ v ∈ source, ∀ w ∈ target, v.1.val+2*L < w.1.val) →
    ∃ F : HeldShellForest cut,
      (∀ e : Tile a nf, (0,e) ∉ cut) ∧
      (∀ l : WilsonFreeHistoryLink Nf a nf, (l.1.succ,l.2) ∈ cut →
        F.rootVertex l.2.1 = F.rootVertex (forward a l.2.1 l.2.2)) ∧
      ∀ z : PairedHistory Nf a nf,
        let A := refinedWilsonPairReadout sigma m t b s u f g
        let U := extendHeldShellFrame F.frameSupport_subset F.onFrameSupport.frame
        A (exchangeSelectedShell cut U z) = -A z := by
  intro source target cut pad gap
  obtain ⟨safe,_,inside,outside⟩ := refined_wilson_core_gap_shells sigma m t b nf Nf s u S D (2*L)
    recordSrc recordEnd pad gap
  have k : L < 2*L := by omega
  obtain ⟨F,_,root,_⟩ := held_shell_forest_on_with_depth_bound cut cut (Finset.Subset.rfl) hN
  refine ⟨F,safe L k,root,?_⟩
  intro z A U
  exact refined_wilson_pair_readout_odd sigma m t b direction hn cut U (safe L k)
    s u S D srcChart endChart (inside L k) (outside L k) f g fLocal gLocal fInv gInv z


def pinnedRampFraction (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (v : PinnedLink N a n) : Set.Icc (0 : ℝ) 1 := by
  have cap : pinnedRampHeight S L v ≤ L := by dsimp only [pinnedRampHeight]; omega
  have den : 0 < (L:ℝ) := Nat.cast_pos.mpr L0
  exact ⟨(pinnedRampHeight S L v:ℝ) / L,by
    refine ⟨div_nonneg (Nat.cast_nonneg _) den.le,(div_le_iff₀ den).mpr ?_⟩
    simpa only [one_mul] using (show (pinnedRampHeight S L v:ℝ) ≤ L by exact_mod_cast cap)⟩

/-- A phase assigned to a spatial column is spread using the actual
plaquette arrival clock. Successive reads use the same quaternion chord. -/
def pinnedRampLinkRotation (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Tile a n → SUtwo.El) (close : ∀ e, ‖(Orient.lift (g e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (v : PinnedLink N a n) : SUtwo.El :=
  chordRotation (g v.2) (close v.2) (pinnedRampFraction S L0 v)
    (pinnedRampFraction S L0 v).2

theorem pinned_ramp_rotation_zero_of_height
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Tile a n → SUtwo.El) (close : ∀ e, ‖(Orient.lift (g e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (v : PinnedLink N a n) (zero : pinnedRampHeight S L v = 0) :
    pinnedRampLinkRotation S L0 g close v = 1 := by
  unfold pinnedRampLinkRotation pinnedRampFraction
  simp only [zero,Nat.cast_zero,zero_div]
  exact chord_rotation_zero _ _ _

theorem pinned_ramp_temporal_rotation_commutes
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Tile a n → SUtwo.El) (close : ∀ e, ‖(Orient.lift (g e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (j : Fin N) (e : Tile a n) :
    Commute (pinnedRampLinkRotation S L0 g close (j.castSucc,e))
      (pinnedRampLinkRotation S L0 g close (j.succ,e)) :=
  chord_rotations_commute (g e) (close e) _ _

theorem pinned_ramp_temporal_rotation_increment
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Tile a n → SUtwo.El) (close : ∀ e, ‖(Orient.lift (g e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (j : Fin N) (e : Tile a n) :
    ‖(Orient.lift (pinnedRampLinkRotation S L0 g close (j.castSucc,e)) : ℍ[ℝ]) -
      Orient.lift (pinnedRampLinkRotation S L0 g close (j.succ,e))‖ ≤
        4*(1/(L:ℝ))*‖(Orient.lift (g e) : ℍ[ℝ])-1‖ := by
  let i : PinnedInteraction N a n := .inr (j,.inl e)
  have h := pinned_ramp_fraction_step S L0 i
    (v := (j.castSucc,e)) (w := (j.succ,e)) (by simp [i,pinnedInteractionSupport])
    (by simp [i,pinnedInteractionSupport])
  exact (chord_rotation_increment (g e) (close e)
    (pinnedRampFraction S L0 (j.castSucc,e)).2 (pinnedRampFraction S L0 (j.succ,e)).2).trans
      (by dsimp only [pinnedRampFraction] at *
          nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg ((Orient.lift (g e) : ℍ[ℝ])-1))])

/-- Count the temporal increments in the actual collar, rather
than paying for every date in the stationary history. -/
theorem pinned_ramp_temporal_rotation_cost
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : Tile a n → SUtwo.El) (close : ∀ e, ‖(Orient.lift (g e) : ℍ[ℝ])-1‖ ≤ 1/2)
    {lo hi : ℕ} (window : ∀ v ∈ S, lo ≤ v.1.val ∧ v.1.val ≤ hi) (e : Tile a n) :
    (∑ j : Fin N,
      ‖(Orient.lift (pinnedRampLinkRotation S L0 g close (j.castSucc,e)) : ℍ[ℝ]) -
        Orient.lift (pinnedRampLinkRotation S L0 g close (j.succ,e))‖^2) ≤
      ((hi + 2*L + 1 - (lo - (2*L+1)) : ℕ):ℝ) *
        (4*(1/(L:ℝ))*‖(Orient.lift (g e) : ℍ[ℝ])-1‖)^2 := by
  classical
  let J : Finset (Fin N) := Finset.univ.filter fun j => j.val ∈ Finset.Icc (lo-(2*L+1)) (hi+2*L)
  let c := (4*(1/(L:ℝ))*‖(Orient.lift (g e) : ℍ[ℝ])-1‖)^2
  let cost (j : Fin N) := ‖(Orient.lift (pinnedRampLinkRotation S L0 g close (j.castSucc,e)) : ℍ[ℝ]) -
        Orient.lift (pinnedRampLinkRotation S L0 g close (j.succ,e))‖^2
  have reachable (j : Fin N) (hit : (j.castSucc,e) ∈ pinnedContourLayers S (2*L) ∨
      (j.succ,e) ∈ pinnedContourLayers S (2*L)) : j ∈ J := by
    rcases hit with h|h
    · obtain ⟨v,hv,h₁,h₂⟩ := pinned_contour_layers_time_witness S (2*L) (j.castSucc,e) h
      obtain ⟨lo',hi'⟩ := window v hv
      simp only [Fin.val_castSucc] at h₁ h₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · obtain ⟨v,hv,h₁,h₂⟩ := pinned_contour_layers_time_witness S (2*L) (j.succ,e) h
      obtain ⟨lo',hi'⟩ := window v hv
      simp only [Fin.val_succ] at h₁ h₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have zero (j : Fin N) (hj : j ∉ J) : cost j = 0 := by
    have a : (j.castSucc,e) ∉ pinnedContourLayers S (2*L) := fun h => hj (reachable j (Or.inl h))
    have b : (j.succ,e) ∉ pinnedContourLayers S (2*L) := fun h => hj (reachable j (Or.inr h))
    unfold cost
    rw [pinned_ramp_rotation_zero_of_height S L0 g close _ (pinned_ramp_height_zero_off_collar S L a),
      pinned_ramp_rotation_zero_of_height S L0 g close _ (pinned_ramp_height_zero_off_collar S L b),
      sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have count : J.card ≤ hi+2*L+1-(lo-(2*L+1)) := by
    have sub : J.image Fin.val ⊆ Finset.Icc (lo-(2*L+1)) (hi+2*L) := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hj).2
    have card := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at card
  change (∑ j : Fin N,cost j) ≤ _ * c
  have eq : (∑ j ∈ J,cost j) = ∑ j : Fin N,cost j := by
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => zero j hj)
  rw [← eq]
  have comp := Finset.sum_le_sum (s := J) (g := fun _ => c) (fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (pinned_ramp_temporal_rotation_increment S L0 g close j e) 2)
  rw [Finset.sum_const,nsmul_eq_mul] at comp
  exact comp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (sq_nonneg _))

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Doeblin YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped ENNReal BigOperators Quaternion
noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Measuring a short chord with a fixed fraction is a measurable
operation on the retained phase seed. -/
theorem chord_rotation_measurable_seed
    {X : Type*} [MeasurableSpace X] (g : X → SUtwo.El) (gm : Measurable g)
    (close : ∀ x, ‖(Orient.lift (g x) : ℍ[ℝ])-1‖ ≤ 1/2)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    Measurable (fun x => chordRotation (g x) (close x) t ht) := by
  let q (x : X) := quaternionChord (g x) t
  have lm : Measurable (fun x => (Orient.lift (g x) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp Orient.lift_cont).measurable.comp gm
  have sm : Measurable (fun x => (Orient.lift (g x) : ℍ[ℝ])-1) := lm.sub measurable_const
  have st : Measurable (fun x : X => t • ((Orient.lift (g x) : ℍ[ℝ])-1)) := sm.const_smul t
  have qm : Measurable q := (show Measurable (fun _ : X => (1 : ℍ[ℝ])) from measurable_const).add st
  have hm : Measurable (fun x => ‖q x‖⁻¹ • q x) := qm.norm.inv.smul qm
  exact Bridge.Φ_meas.comp hm.subtype_mk

theorem pinned_ramp_rotation_measurable_seed {X : Type*} [MeasurableSpace X]
    (S : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g : X → Tile a n → SUtwo.El) (gm : ∀ e, Measurable (fun x => g x e))
    (close : ∀ x e, ‖(Orient.lift (g x e) : ℍ[ℝ])-1‖ ≤ 1/2) (v : PinnedLink N a n) :
    Measurable (fun x => pinnedRampLinkRotation S L0 (g x) (close x) v) :=
  chord_rotation_measurable_seed (fun x => g x v.2) (gm v.2) (fun x => close x v.2)
    (pinnedRampFraction S L0 v) (pinnedRampFraction S L0 v).2

/-- A pair of phase seeds read on the unchanged source, with the
actual first-arrival ramp on each native link. -/
def pinnedPairRampSchedule (Source : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g₁ g₂ : ShellInteriorField Source → Tile a n → SUtwo.El)
    (close₁ : ∀ x e, ‖(Orient.lift (g₁ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (close₂ : ∀ x e, ‖(Orient.lift (g₂ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (x : ShellInteriorField Source) (j : Fin N) : WilsonSlicePair a n :=
  (fun e => pinnedRampLinkRotation Source L0 (g₁ x) (close₁ x) (j.succ,e),
    fun e => pinnedRampLinkRotation Source L0 (g₂ x) (close₂ x) (j.succ,e))

theorem pinned_pair_ramp_schedule_measurable
    (Source : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g₁ g₂ : ShellInteriorField Source → Tile a n → SUtwo.El)
    (gm₁ : ∀ e, Measurable (fun x => g₁ x e)) (gm₂ : ∀ e, Measurable (fun x => g₂ x e))
    (close₁ : ∀ x e, ‖(Orient.lift (g₁ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (close₂ : ∀ x e, ‖(Orient.lift (g₂ x e) : ℍ[ℝ])-1‖ ≤ 1/2) :
    Measurable (pinnedPairRampSchedule Source L0 g₁ g₂ close₁ close₂) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_lambda _ fun e =>
    pinned_ramp_rotation_measurable_seed Source L0 g₁ gm₁ close₁ (j.succ,e)).prodMk
      (measurable_pi_lambda _ fun e =>
        pinned_ramp_rotation_measurable_seed Source L0 g₂ gm₂ close₂ (j.succ,e))

private theorem paired_ramp_mask_eq_schedule
    (Source : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g₁ g₂ : ShellInteriorField Source → Tile a n → SUtwo.El)
    (close₁ : ∀ x e, ‖(Orient.lift (g₁ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (close₂ : ∀ x e, ‖(Orient.lift (g₂ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (z : PairedHistory N a n) :
    heldShellMaskedRotation Source (pinnedPairRampSchedule Source L0 g₁ g₂ close₁ close₂) z =
      pinnedPairRampSchedule Source L0 g₁ g₂ close₁ close₂ ((joinStationaryShell Source).symm z).1 := by
  funext j
  apply Prod.ext
  · funext e
    by_cases h : (j.succ,e) ∈ Source
    · simp only [heldShellMaskedRotation,pinnedPairRampSchedule,if_pos h]
      exact (pinned_ramp_rotation_zero_of_height Source L0 _ _ _
        (pinned_ramp_height_zero_at_source Source L h)).symm
    · simp [heldShellMaskedRotation,h]
  · funext e
    by_cases h : (j.succ,e) ∈ Source
    · simp only [heldShellMaskedRotation,pinnedPairRampSchedule,if_pos h]
      exact (pinned_ramp_rotation_zero_of_height Source L0 _ _ _
        (pinned_ramp_height_zero_at_source Source L h)).symm
    · simp [heldShellMaskedRotation,h]

private theorem pinned_pair_ramp_keeps_zero_height
    (Source : Finset (PinnedLink N a n)) {L : ℕ} (L0 : 0 < L)
    (g₁ g₂ : ShellInteriorField Source → Tile a n → SUtwo.El)
    (close₁ : ∀ x e, ‖(Orient.lift (g₁ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (close₂ : ∀ x e, ‖(Orient.lift (g₂ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
    (z : PairedHistory N a n) (v : PinnedLink N a n) (h : pinnedRampHeight Source L v = 0) :
    let r := pinnedPairRampSchedule Source L0 g₁ g₂ close₁ close₂ ((joinStationaryShell Source).symm z).1
    pinnedHistoryLink z.1 (r*z.2) v = pinnedHistoryLink z.1 z.2 v ∧
      pinnedHistoryLink z.1 (r⁻¹*z.2) v = pinnedHistoryLink z.1 z.2 v := by
  intro r
  rcases v with ⟨t,e⟩
  induction t using Fin.cases with
  | zero => exact ⟨rfl,rfl⟩
  | succ j =>
    let x := ((joinStationaryShell Source).symm z).1
    have r₁ : (r j).1 e = 1 := pinned_ramp_rotation_zero_of_height Source L0 (g₁ x) (close₁ x) _ h
    have r₂ : (r j).2 e = 1 := pinned_ramp_rotation_zero_of_height Source L0 (g₂ x) (close₂ x) _ h
    simp [pinnedHistoryLink,Pi.mul_apply,Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,r₁,r₂]


/-- The shifted reference uses the same observed source and target.
The ramp, original-law preservation and complete odd exchange are
constructed here. The only numerical premise is the actual joint
payment of the spatial/temporal edit and the shifted exchange. -/
theorem refined_wilson_covariance_le_placed_ramp_payment
    (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover) (b : Row a n)
    (direction : Flat a) (nf : Side) (Nf : ℕ) (hn : 2 ≤ n.val) (hN : 0 < Nf)
    (s u : Fin (N+1)) (S D : Finset (Tile a n)) {L : ℕ} (L0 : 0 < L)
    (srcChart : ∀ e ∈ S, (e.1 e.2-b e.2).val+1 < n.val)
    (endChart : ∀ e ∈ D, (e.1 e.2-b e.2).val+1 < n.val)
    (recordSrc : ∀ e ∈ S, let p := refinedWilsonCoreRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (recordEnd : ∀ e ∈ D, let p := refinedWilsonCoreRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks p.1 p.2, (l.1 a).val < Nf+1)
    (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    {Df Dg : ℝ} (Df0 : 0 ≤ Df)
    (fosc : ∀ X Y, |f X-f Y| ≤ Df) (gosc : ∀ X Y, |g X-g Y| ≤ Dg)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (fInv : ∀ c X, f (repaint a X c) = f X)
    (gInv : ∀ c X, g (repaint a X c) = g X) :
    let source := refinedWilsonSliceCoreSupport sigma m t b nf Nf s S
    let target := refinedWilsonSliceCoreSupport sigma m t b nf Nf u D
    let cut := pinnedContourLayers source L
    (∀ v ∈ source, 2*L < v.1.val ∧ v.1.val+2*L < Nf) →
    (∀ v ∈ source, ∀ w ∈ target, v.1.val+2*L < w.1.val) →
    ∃ F : HeldShellForest cut,
      ∀ {β C : ℝ}, 0 ≤ β → 0 ≤ C →
      ∀ (g₁ g₂ : ShellInteriorField source → Tile a nf → SUtwo.El)
        (_gm₁ : ∀ e, Measurable (fun x => g₁ x e)) (_gm₂ : ∀ e, Measurable (fun x => g₂ x e))
        (close₁ : ∀ x e, ‖(Orient.lift (g₁ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
        (close₂ : ∀ x e, ‖(Orient.lift (g₂ x e) : ℍ[ℝ])-1‖ ≤ 1/2)
        (u₁ v₁ u₂ v₂ : PairedHistory Nf a nf → Fin (Nf+1) → Thread SUtwo a nf)
        (B : PairedHistory Nf a nf → ℝ), BM B →
      let R := pinnedPairRampSchedule source L0 g₁ g₂ close₁ close₂
      let r := heldShellMaskedRotation source R
      let U := extendHeldShellFrame F.frameSupport_subset F.onFrameSupport.frame
      let G := refinedWilsonPairReadout sigma m t b (nf := nf) (Nf := Nf) s u f g
      let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
      (∀ z, β*pinnedBasedEditBudget z.1 z.2 (r z) (u₁ z) (v₁ z) (u₂ z) (v₂ z) ≤ B z) →
      (∫ z,|G z| * (B z+selectedShellLogAction β cut U (z.1,(r z)⁻¹*z.2)) ∂μ) ≤
        C*(∫ z,|G z| ∂μ) →
      |refinedWilsonCovariance β sigma m t b nf Nf s u f g| ≤ (Df*Dg)/2*(1-Real.exp (-C)/2) := by
  classical
  intro source target cut pad gap
  obtain ⟨F,safe,_,odd⟩ := refined_wilson_peak_forest_exchange sigma m t b direction nf Nf
    hn hN s u S D L0 srcChart endChart recordSrc recordEnd f g fLocal gLocal fInv gInv
      (fun v hv => (pad v hv).1) gap
  refine ⟨F,?_⟩
  intro β C β0 C0 g₁ g₂ gm₁ gm₂ h₁ h₂ u₁ v₁ u₂ v₂ B Bb R r U G μ cost total
  obtain ⟨zeroS,zeroD,edge,_,_⟩ := pinned_ramp_placed_guards source target L pad gap
  have rm := pinned_pair_ramp_schedule_measurable source L0 g₁ g₂ gm₁ gm₂ h₁ h₂
  have rEq (z : PairedHistory Nf a nf) :
      r z = R ((joinStationaryShell source).symm z).1 :=
    paired_ramp_mask_eq_schedule source L0 g₁ g₂ h₁ h₂ z
  have commute (z : PairedHistory Nf a nf) :
      let T := Fin.cons (α := fun _ => WilsonSlicePair a nf) 1 (r z)
      ∀ j : Fin Nf, ∀ e : Tile a nf, Commute ((T j.castSucc).1 e) ((T j.succ).1 e) ∧
        Commute ((T j.castSucc).2 e) ((T j.succ).2 e) := by
    dsimp only
    let x := ((joinStationaryShell source).symm z).1
    rw [rEq]
    intro j e
    have eq (i : Fin (Nf+1)) :
        ((Fin.cons (α := fun _ => WilsonSlicePair a nf) 1 (R x) i).1 e =
          pinnedRampLinkRotation source L0 (g₁ x) (h₁ x) (i,e)) ∧
        ((Fin.cons (α := fun _ => WilsonSlicePair a nf) 1 (R x) i).2 e =
          pinnedRampLinkRotation source L0 (g₂ x) (h₂ x) (i,e)) := by
      induction i using Fin.cases with
      | zero =>
        have p := pinned_ramp_height_zero_off_collar source L (edge e).1
        exact ⟨(pinned_ramp_rotation_zero_of_height source L0 _ _ _ p).symm,
          (pinned_ramp_rotation_zero_of_height source L0 _ _ _ p).symm⟩
      | succ j => exact ⟨rfl,rfl⟩
    rw [(eq j.castSucc).1,(eq j.succ).1,(eq j.castSucc).2,(eq j.succ).2]
    exact ⟨pinned_ramp_temporal_rotation_commutes source L0 (g₁ x) (h₁ x) j e,
      pinned_ramp_temporal_rotation_commutes source L0 (g₂ x) (h₂ x) j e⟩
  have fixed (z : PairedHistory Nf a nf) (j : Fin Nf) (hj : j.succ = Fin.last Nf) : r z j = 1 := by
    rw [rEq]
    let x := ((joinStationaryShell source).symm z).1
    refine Prod.ext ?_ ?_
    · funext e
      change pinnedRampLinkRotation source L0 (g₁ x) (h₁ x) (j.succ,e) = 1
      rw [hj]
      exact pinned_ramp_rotation_zero_of_height source L0
        (g₁ ((joinStationaryShell source).symm z).1) (h₁ ((joinStationaryShell source).symm z).1) _
        (pinned_ramp_height_zero_off_collar source L (edge e).2)
    · funext e
      change pinnedRampLinkRotation source L0 (g₂ x) (h₂ x) (j.succ,e) = 1
      rw [hj]
      exact pinned_ramp_rotation_zero_of_height source L0
        (g₂ ((joinStationaryShell source).symm z).1) (h₂ ((joinStationaryShell source).symm z).1) _
        (pinned_ramp_height_zero_off_collar source L (edge e).2)
  have retain (z : PairedHistory Nf a nf) :
      G (z.1,r z*z.2) = G z ∧ G (z.1,(r z)⁻¹*z.2) = G z := by
    have agree (v : PinnedLink Nf a nf) (hv : v ∈ source ∪ target) :
        pinnedHistoryLink z.1 (r z*z.2) v = pinnedHistoryLink z.1 z.2 v ∧
          pinnedHistoryLink z.1 ((r z)⁻¹*z.2) v = pinnedHistoryLink z.1 z.2 v := by
      rw [rEq]
      exact pinned_pair_ramp_keeps_zero_height source L0 g₁ g₂ h₁ h₂ z v
        ((Finset.mem_union.mp hv).elim (zeroS v) (zeroD v))
    exact ⟨refined_wilson_pair_readout_eq_of_core_agree sigma m t b direction z (z.1,r z*z.2) hn
      s u S D srcChart endChart recordSrc recordEnd (fun v hv => (agree v hv).1.symm)
      f g fLocal gLocal fInv gInv,
      refined_wilson_pair_readout_eq_of_core_agree sigma m t b direction z (z.1,(r z)⁻¹*z.2) hn
      s u S D srcChart endChart recordSrc recordEnd (fun v hv => (agree v hv).2.symm)
      f g fLocal gLocal fInv gInv⟩
  have gbm : BM G := refined_wilson_pair_readout_bm sigma m t b s u f g fb gb
  have paid := selected_shell_paired_rotation_payment β0 cut U
    (extend_held_shell_frame_measurable _ _ F.onFrameSupport.continuous_frame.measurable)
    safe r u₁ v₁ u₂ v₂ commute fixed B Bb cost G gbm
    (held_shell_masked_rotation_preserving β0 source R rm)
    (held_shell_masked_inverse_rotation_preserving β0 source R rm) retain odd total
  have factor : 0 ≤ 1-Real.exp (-C)/2 := by
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr C0)
    linarith only [h]
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability β0 Nf
  have size (z : PairedHistory Nf a nf) : |G z| ≤ Df*Dg := by
    dsimp only [G,refinedWilsonPairReadout]
    rw [abs_mul]
    exact mul_le_mul (fosc _ _) (gosc _ _) (abs_nonneg _) Df0
  have sizeBound : (∫ z,|G z| ∂μ) ≤ Df*Dg := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (μ := μ) gbm.int.abs (integrable_const (Df*Dg)) size
  have h := paid.trans (mul_le_mul_of_nonneg_left sizeBound factor)
  have cov := refined_wilson_pair_readout_covariance β0 sigma m t b nf Nf s u f g fb gb
  change |∫ z,G z ∂μ| ≤ _ at h
  rw [cov,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith only [h]

end
end Foundations.Substitutions.WilsonTick

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Gauge reversal at an unseen row pays a crossed temporal face
across the two orientations of the original stationary law. -/
theorem exposed_temporal_recut_repaint_pair_bound
    {β : ℝ} (β0 : 0 ≤ β)
    (H D : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (vac : ∀ e : Tile a n, (Fin.last N,e) ∉ D)
    (j : Fin N) (e : Tile a n)
    (unseen : rowUnseenByHeldFrame H e.1)
    (nonloop : forward a e.1 e.2 ≠ e.1)
    (cross : ((j.castSucc,e) ∈ D ↔ (j.succ,e) ∉ D)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let A := heldFramedMaskAction β H U D
    ∃ T : PairedHistory N a n → PairedHistory N a n, MeasurePreserving T μ μ ∧
      ∀ z, 4*β-2*β*(∑ l ∈ pinnedCutInteractions D,pinnedPairPlaquettePrice z.1 z.2 l) ≤ A z+A (T z) := by
  classical
  intro μ A
  let J := pinnedCutInteractions D
  let i : PinnedInteraction N a n := .inr (j,.inl e)
  let T : PairedHistory N a n → PairedHistory N a n := repaintPairedHistory (rowCentreSign e.1)
  let q (z : PairedHistory N a n) := repaintPairedHistory (U ((joinStationaryShell H).symm z).1)⁻¹ z
  let mix (z : PairedHistory N a n) := temporalMixedPrice (q z).1 (q z).2 j e
  let price (z : PairedHistory N a n) := ∑ l ∈ J,pinnedPairPlaquettePrice z.1 z.2 l
  let bill (z : PairedHistory N a n) (l : PinnedInteraction N a n) :=
    pinnedInteractionLogCharge β (q z).1 (q z).2 D l
  have on : i ∈ J := temporal_crossing_interaction_mem D j e cross
  have lower (z : PairedHistory N a n) : β*(mix z-price z) ≤ A z := by
    have pt (l : PinnedInteraction N a n) (hl : l ∈ J.erase i) :
        -(β*pinnedPairPlaquettePrice z.1 z.2 l) ≤ bill z l := by
      have nv : l ≠ .inl () := fun h => pinned_vacuum_off_contour D (Or.inr vac)
        (h ▸ Finset.mem_of_mem_erase hl)
      have x := pinned_log_charge_ge_neg_original_price β0 (q z).1 (q z).2 D l nv
      have y := pinned_pair_plaquette_price_repaint (U ((joinStationaryShell H).symm z).1)⁻¹ z l
      change pinnedPairPlaquettePrice (q z).1 (q z).2 l = _ at y
      rwa [y] at x
    have first : bill z i = β*(mix z-pinnedPairPlaquettePrice z.1 z.2 i) := by
      have y := pinned_pair_plaquette_price_repaint (U ((joinStationaryShell H).symm z).1)⁻¹ z i
      change pinnedPairPlaquettePrice (q z).1 (q z).2 i = _ at y
      change pinnedInteractionLogCharge β (q z).1 (q z).2 D (.inr (j,.inl e)) = _
      rw [pinned_temporal_log_charge_of_crossing β _ _ D j e cross,← y]
      rfl
    have h := Finset.sum_le_sum pt
    rw [Finset.sum_neg_distrib,← Finset.mul_sum] at h
    change β*(mix z-∑ l ∈ J,pinnedPairPlaquettePrice z.1 z.2 l) ≤ ∑ l ∈ J,bill z l
    rw [← Finset.sum_erase_add _ _ on,← Finset.sum_erase_add _ _ on,first]
    linarith only [h]
  have mixSwap (z : PairedHistory N a n) : mix (T z) = 4-mix z :=
    framed_temporal_mixed_price_row_sign H U e unseen nonloop j z
  have priceSame (z : PairedHistory N a n) : price (T z) = price z := by
    unfold price T
    simp_rw [pinned_pair_plaquette_price_repaint]
  have stationary : MeasurePreserving T μ μ :=
    repaint_stationary_pair_path_preserving (N := N) β0 (rowCentreSign e.1)
  refine ⟨T,stationary,fun z => ?_⟩
  have one := lower z
  have two := lower (T z)
  rw [mixSwap,priceSame] at two
  change 4*β-2*β*price z ≤ A z+A (T z)
  linarith only [one,two]

end
end Foundations.Substitutions.WilsonTick
