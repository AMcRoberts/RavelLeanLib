import Foundations.Substitutions.WilsonTick.FieldContinuumCopyTelMean
import Foundations.Substitutions.WilsonTick.FieldContinuumWindowStationarity

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped symmDiff

noncomputable section
variable {a : Axis} {n : Side}

/-- A slice of a length-`L` history placed at time `S` inside a history of
length `L+S+M`. -/
def timeSlice (L S M : ℕ) (t : Fin (L+1)) : Fin (L+S+M+1) := ⟨S+t.val,by omega⟩

def timeLink (L S M : ℕ) (x : PinnedLink L a n) : PinnedLink (L+S+M) a n :=
  (timeSlice L S M x.1,x.2)

def timeStep (L S M : ℕ) (j : Fin L) : Fin (L+S+M) := ⟨S+j.val,by omega⟩

theorem time_step_cast (L S M : ℕ) (j : Fin L) :
    (timeStep L S M j).castSucc = timeSlice L S M j.castSucc := Fin.ext rfl

theorem time_step_succ (L S M : ℕ) (j : Fin L) :
    (timeStep L S M j).succ = timeSlice L S M j.succ := Fin.ext (by simp [timeStep,timeSlice]; omega)

/-- The same interaction placed at time `S`. -/
def timeInteraction (L S M : ℕ) : PinnedInteraction L a n → PinnedInteraction (L+S+M) a n
  | .inl u => .inl u
  | .inr (j,.inl e) => .inr (timeStep L S M j,.inl e)
  | .inr (j,.inr (.inl f)) => .inr (timeStep L S M j,.inr (.inl f))
  | .inr (j,.inr (.inr f)) => .inr (timeStep L S M j,.inr (.inr f))

/-- The window of slices `S,…,S+L` of a history, as a length-`L` history. -/
def windowHistory (L S M : ℕ) (z : PairedHistory (L+S+M) a n) : PairedHistory L a n :=
  let node := Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2
  (node (timeSlice L S M 0),fun i => node (timeSlice L S M i.succ))

theorem window_history_node (L S M : ℕ) (z : PairedHistory (L+S+M) a n) (t : Fin (L+1)) :
    Fin.cons (α := fun _ => WilsonSlicePair a n) (windowHistory L S M z).1 (windowHistory L S M z).2 t =
      Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 (timeSlice L S M t) := by
  induction t using Fin.cases <;> rfl

theorem pinned_history_link_time (L S M : ℕ) (z : PairedHistory (L+S+M) a n) (x : PinnedLink L a n) :
    pinnedHistoryLink z.1 z.2 (timeLink L S M x) =
      pinnedHistoryLink (windowHistory L S M z).1 (windowHistory L S M z).2 x := by
  unfold pinnedHistoryLink timeLink
  rw [window_history_node]

theorem time_link_injective (L S M : ℕ) : Function.Injective (timeLink (a := a) (n := n) L S M) := by
  intro x y h
  have h1 := congrArg (fun z => z.1.val) h
  have h2 := congrArg Prod.snd h
  simp only [timeLink,timeSlice] at h1 h2
  exact Prod.ext (Fin.ext (by omega)) h2

private theorem face_support_low' {N : ℕ} (j : Fin N) (f : SmallFace a n) :
    pinnedInteractionSupport (N := N) (.inr (j,.inr (.inl f))) =
      ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),(forward a f.1 f.2.val.2,f.2.val.1),
        (f.1,f.2.val.2)} : Finset (Tile a n)).image (fun e => (j.castSucc,e)) := rfl

private theorem face_support_high' {N : ℕ} (j : Fin N) (f : SmallFace a n) :
    pinnedInteractionSupport (N := N) (.inr (j,.inr (.inr f))) =
      ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),(forward a f.1 f.2.val.2,f.2.val.1),
        (f.1,f.2.val.2)} : Finset (Tile a n)).image (fun e => (j.succ,e)) := rfl

theorem pinned_interaction_support_time (L S M : ℕ) (i : PinnedInteraction L a n) (live : i ≠ .inl ()) :
    pinnedInteractionSupport (timeInteraction L S M i) =
      (pinnedInteractionSupport i).image (timeLink L S M) := by
  classical
  rcases i with u|⟨j,e|f|f⟩
  · cases u; exact (live rfl).elim
  · show ({((timeStep L S M j).castSucc,e),((timeStep L S M j).succ,e)} : Finset _) = _
    rw [time_step_cast,time_step_succ]
    simp [pinnedInteractionSupport,Finset.image_insert,timeLink]
  · rw [show timeInteraction L S M (.inr (j,.inr (.inl f))) = .inr (timeStep L S M j,.inr (.inl f)) from rfl,
      face_support_low',face_support_low',Finset.image_image,time_step_cast]
    rfl
  · rw [show timeInteraction L S M (.inr (j,.inr (.inr f))) = .inr (timeStep L S M j,.inr (.inr f)) from rfl,
      face_support_high',face_support_high',Finset.image_image,time_step_succ]
    rfl


theorem mem_image_time_link (L S M : ℕ) (E : Finset (PinnedLink L a n)) (x : PinnedLink L a n) :
    timeLink L S M x ∈ E.image (timeLink L S M) ↔ x ∈ E := by
  classical
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
    rwa [← time_link_injective L S M e]
  · exact Finset.mem_image_of_mem _

theorem pinned_cut_interactions_time (L S M : ℕ) (E : Finset (PinnedLink L a n))
    (i : PinnedInteraction L a n) (live : i ≠ .inl ()) :
    timeInteraction L S M i ∈ pinnedCutInteractions (E.image (timeLink L S M)) ↔
      i ∈ pinnedCutInteractions E := by
  classical
  simp only [pinnedCutInteractions,Finset.mem_filter,Finset.mem_univ,true_and,
    pinned_interaction_support_time L S M i live]
  constructor
  · rintro ⟨⟨u,hu,uin⟩,⟨w,hw,wout⟩⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨⟨x,hx,(mem_image_time_link L S M E x).mp uin⟩,
      ⟨y,hy,fun h => wout ((mem_image_time_link L S M E y).mpr h)⟩⟩
  · rintro ⟨⟨x,hx,hin⟩,⟨y,hy,hout⟩⟩
    exact ⟨⟨_,Finset.mem_image_of_mem _ hx,(mem_image_time_link L S M E x).mpr hin⟩,
      ⟨_,Finset.mem_image_of_mem _ hy,fun h => hout ((mem_image_time_link L S M E y).mp h)⟩⟩

/-- Every interaction cutting a placed cut that lies strictly inside the
window is a placed window interaction. -/
theorem pinned_cut_interactions_time_surj (L S M : ℕ) (E : Finset (PinnedLink L a n))
    (inner : ∀ x ∈ E, 0 < x.1.val ∧ x.1.val < L)
    (i' : PinnedInteraction (L+S+M) a n) (hi : i' ∈ pinnedCutInteractions (E.image (timeLink L S M))) :
    ∃ i, i ≠ .inl () ∧ timeInteraction L S M i = i' := by
  classical
  obtain ⟨_,⟨x',hx',xin⟩,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨x,hxE,rfl⟩ := Finset.mem_image.mp xin
  have bx := inner x hxE
  rcases i' with u|⟨j',e|f|f⟩
  · cases u
    simp only [pinnedInteractionSupport,Finset.mem_image,Finset.mem_univ,true_and] at hx'
    obtain ⟨e,he⟩ := hx'
    have := congrArg (fun z => z.1.val) he
    simp [timeLink,timeSlice] at this
    omega
  · have hv : S+x.1.val = j'.val ∨ S+x.1.val = j'.val+1 := by
      simp only [pinnedInteractionSupport,Finset.mem_insert,Finset.mem_singleton] at hx'
      rcases hx' with h|h
      · left; have := congrArg (fun z => z.1.val) h; simpa [timeLink,timeSlice] using this
      · right; have := congrArg (fun z => z.1.val) h; simpa [timeLink,timeSlice] using this
    refine ⟨.inr (⟨j'.val-S,by omega⟩,.inl e),by simp,?_⟩
    simp only [timeInteraction]
    congr 2
    exact Fin.ext (by simp [timeStep]; omega)
  · rw [face_support_low'] at hx'
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hx'
    have hv := congrArg (fun z => z.1.val) hy
    simp [timeLink,timeSlice] at hv
    refine ⟨.inr (⟨j'.val-S,by omega⟩,.inr (.inl f)),by simp,?_⟩
    simp only [timeInteraction]
    congr 2
    exact Fin.ext (by simp [timeStep]; omega)
  · rw [face_support_high'] at hx'
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hx'
    have hv := congrArg (fun z => z.1.val) hy
    simp [timeLink,timeSlice] at hv
    refine ⟨.inr (⟨j'.val-S,by omega⟩,.inr (.inr f)),by simp,?_⟩
    simp only [timeInteraction]
    congr 2
    exact Fin.ext (by simp [timeStep]; omega)

theorem time_interaction_injective (L S M : ℕ) (i k : PinnedInteraction L a n)
    (hi : i ≠ .inl ()) (hk : k ≠ .inl ()) (h : timeInteraction L S M i = timeInteraction L S M k) : i = k := by
  rcases i with u|⟨j,e|f|f⟩
  · cases u; exact (hi rfl).elim
  all_goals rcases k with u'|⟨j',e'|f'|f'⟩
  all_goals first | (cases u'; exact (hk rfl).elim) | skip
  all_goals simp only [timeInteraction,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,reduceCtorEq,
    false_and,and_false] at h
  all_goals first
    | (obtain ⟨hj,he⟩ := h
       have : j = j' := Fin.ext (by have := congrArg Fin.val hj; simp [timeStep] at this; omega)
       subst this; subst he; rfl)

theorem pinned_interaction_log_charge_time (β : ℝ) (L S M : ℕ) (z : PairedHistory (L+S+M) a n)
    (E : Finset (PinnedLink L a n)) (i : PinnedInteraction L a n)
    (hi : i ∈ pinnedCutInteractions E) (live : i ≠ .inl ()) :
    pinnedInteractionLogCharge β z.1 z.2 (E.image (timeLink L S M)) (timeInteraction L S M i) =
      pinnedInteractionLogCharge β (windowHistory L S M z).1 (windowHistory L S M z).2 E i := by
  classical
  have col (t : Fin (L+1)) (A B : Leaf SUtwo a n) :
      cutColouredLeaf (E.image (timeLink L S M)) (timeSlice L S M t) A B = cutColouredLeaf E t A B := by
    funext e
    unfold cutColouredLeaf
    have key : ((timeSlice L S M t,e) : PinnedLink (L+S+M) a n) ∈ E.image (timeLink L S M) ↔ (t,e) ∈ E :=
      mem_image_time_link L S M E (t,e)
    by_cases h : (t,e) ∈ E
    · rw [if_pos h,if_pos (key.mpr h)]
    · rw [if_neg h,if_neg (fun h' => h (key.mp h'))]
  rcases i with u|⟨j,e|f|f⟩
  · cases u; exact (live rfl).elim
  · obtain ⟨_,⟨x,hx,xin⟩,⟨y,hy,yout⟩⟩ := Finset.mem_filter.mp hi
    have hx' : x = (j.castSucc,e) ∨ x = (j.succ,e) := by simpa [pinnedInteractionSupport] using hx
    have hy' : y = (j.castSucc,e) ∨ y = (j.succ,e) := by simpa [pinnedInteractionSupport] using hy
    have cross : ((j.castSucc,e) ∈ E ↔ (j.succ,e) ∉ E) := by
      rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;> tauto
    have cross' : (((timeStep L S M j).castSucc,e) ∈ E.image (timeLink L S M) ↔
        ((timeStep L S M j).succ,e) ∉ E.image (timeLink L S M)) := by
      rw [time_step_cast,time_step_succ,
        show ((timeSlice L S M j.castSucc,e) : PinnedLink (L+S+M) a n) = timeLink L S M (j.castSucc,e) from rfl,
        show ((timeSlice L S M j.succ,e) : PinnedLink (L+S+M) a n) = timeLink L S M (j.succ,e) from rfl,
        mem_image_time_link,mem_image_time_link]
      exact cross
    rw [show timeInteraction L S M (.inr (j,.inl e)) = .inr (timeStep L S M j,.inl e) from rfl,
      pinned_temporal_log_charge_of_crossing β _ _ _ _ e cross',
      pinned_temporal_log_charge_of_crossing β _ _ E j e cross]
    unfold pinnedPlaquetteCrossing
    rw [time_step_cast,time_step_succ,
      show ((timeSlice L S M j.castSucc,e) : PinnedLink (L+S+M) a n) = timeLink L S M (j.castSucc,e) from rfl,
      show ((timeSlice L S M j.succ,e) : PinnedLink (L+S+M) a n) = timeLink L S M (j.succ,e) from rfl,
      pinned_history_link_time,pinned_history_link_time]
  · rw [show timeInteraction L S M (.inr (j,.inr (.inl f))) = .inr (timeStep L S M j,.inr (.inl f)) from rfl,
      (pinned_spatial_log_charge_mixed β _ _ _ (timeStep L S M j) f).1,
      (pinned_spatial_log_charge_mixed β _ _ E j f).1,time_step_cast]
    unfold spatialMixedPrice
    rw [col,col]
    simp only [show ∀ e : Tile a n, ((timeSlice L S M j.castSucc,e) : PinnedLink (L+S+M) a n) =
      timeLink L S M (j.castSucc,e) from fun _ => rfl,pinned_history_link_time]
  · rw [show timeInteraction L S M (.inr (j,.inr (.inr f))) = .inr (timeStep L S M j,.inr (.inr f)) from rfl,
      (pinned_spatial_log_charge_mixed β _ _ _ (timeStep L S M j) f).2,
      (pinned_spatial_log_charge_mixed β _ _ E j f).2,time_step_succ]
    unfold spatialMixedPrice
    rw [col,col]
    simp only [show ∀ e : Tile a n, ((timeSlice L S M j.succ,e) : PinnedLink (L+S+M) a n) =
      timeLink L S M (j.succ,e) from fun _ => rfl,pinned_history_link_time]

/-- A cut placed strictly inside a time window has the contour action
of the window history. -/
theorem pinned_contour_log_action_time (β : ℝ) (L S M : ℕ) (z : PairedHistory (L+S+M) a n)
    (E : Finset (PinnedLink L a n)) (inner : ∀ x ∈ E, 0 < x.1.val ∧ x.1.val < L) :
    pinnedContourLogAction β z.1 z.2 (E.image (timeLink L S M)) =
      pinnedContourLogAction β (windowHistory L S M z).1 (windowHistory L S M z).2 E := by
  classical
  have noVac : (.inl () : PinnedInteraction L a n) ∉ pinnedCutInteractions E := by
    intro h
    obtain ⟨_,⟨x,hx,xin⟩,_⟩ := Finset.mem_filter.mp h
    simp only [pinnedInteractionSupport,Finset.mem_image,Finset.mem_univ,true_and] at hx
    obtain ⟨e,rfl⟩ := hx
    have := (inner _ xin).2
    simp at this
  have live (i) (hi : i ∈ pinnedCutInteractions E) : i ≠ .inl () := fun h => noVac (h ▸ hi)
  unfold pinnedContourLogAction
  have img : pinnedCutInteractions (E.image (timeLink L S M)) =
      (pinnedCutInteractions E).image (timeInteraction L S M) := by
    ext i'
    rw [Finset.mem_image]
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := pinned_cut_interactions_time_surj L S M E inner i' h
      exact ⟨i,(pinned_cut_interactions_time L S M E i hi).mp h,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact (pinned_cut_interactions_time L S M E i (live i hi)).mpr hi
  rw [img,Finset.sum_image (fun x hx y hy h => time_interaction_injective L S M x y (live x hx) (live y hy) h)]
  exact Finset.sum_congr rfl fun i hi => pinned_interaction_log_charge_time β L S M z E i hi (live i hi)


def timeFree (L S M : ℕ) (x : WilsonFreeHistoryLink L a n) : WilsonFreeHistoryLink (L+S+M) a n :=
  (timeStep L S M x.1,x.2)

theorem time_free_interior (L S M : ℕ) (H : Finset (PinnedLink L a n))
    (x : {x : WilsonFreeHistoryLink L a n // wilsonShellInterior H x}) :
    wilsonShellInterior (H.image (timeLink L S M)) (timeFree L S M x.1) := by
  classical
  change (((timeStep L S M x.1.1).succ,x.1.2) : PinnedLink (L+S+M) a n) ∈ H.image (timeLink L S M)
  rw [time_step_succ]
  exact Finset.mem_image_of_mem (timeLink L S M) x.2

/-- The frame selector of the window carried to the placed held set. -/
def frameTime (L S M : ℕ) (H : Finset (PinnedLink L a n)) (U : ShellInteriorField H → Thread SUtwo a n) :
    ShellInteriorField (H.image (timeLink L S M)) → Thread SUtwo a n :=
  fun y => U (fun x => y ⟨timeFree L S M x.1,time_free_interior L S M H x⟩)

theorem interior_field_time (L S M : ℕ) (H : Finset (PinnedLink L a n)) (z : PairedHistory (L+S+M) a n) :
    ((joinStationaryShell H).symm (windowHistory L S M z)).1 =
      fun x => ((joinStationaryShell (H.image (timeLink L S M))).symm z).1
        ⟨timeFree L S M x.1,time_free_interior L S M H x⟩ := rfl

theorem window_history_repaint (L S M : ℕ) (u : Thread SUtwo a n) (z : PairedHistory (L+S+M) a n) :
    windowHistory L S M (repaintPairedHistory u z) = repaintPairedHistory u (windowHistory L S M z) := by
  have node (t : Fin (L+S+M+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) (repaintPairedHistory u z).1 (repaintPairedHistory u z).2 t =
        pinnedStripRepaintPair u (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 t) := by
    induction t using Fin.cases <;> rfl
  unfold windowHistory
  simp only [node]
  rfl

/-- A held-framed cut placed strictly inside a time window has the
held-framed action of the window history, with the carried frame. -/
theorem held_framed_mask_action_time (β : ℝ) (L S M : ℕ) (H : Finset (PinnedLink L a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (E : Finset (PinnedLink L a n))
    (inner : ∀ x ∈ E, 0 < x.1.val ∧ x.1.val < L) (z : PairedHistory (L+S+M) a n) :
    heldFramedMaskAction β (H.image (timeLink L S M)) (frameTime L S M H U) (E.image (timeLink L S M)) z =
      heldFramedMaskAction β H U E (windowHistory L S M z) := by
  unfold heldFramedMaskAction
  dsimp only
  rw [interior_field_time,← window_history_repaint]
  exact pinned_contour_log_action_time β L S M _ E inner

theorem history_window_eq_window_history (L S M : ℕ) (z : PairedHistory (L+S+M) a n) :
    let pref : Fin (L+S) → Fin (L+S+M) := Fin.castLE (Nat.le_add_right (L+S) M)
    let win := historyWindow L S z.1 (z.2 ∘ pref)
    windowHistory L S M z = (win 0,fun i => win i.succ) := by
  intro pref win
  have node (t : ℕ) (h₁ : t < L+S+1) (h₂ : t < L+S+M+1) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 (z.2 ∘ pref) ⟨t,h₁⟩ =
        Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 ⟨t,h₂⟩ := by
    cases t <;> rfl
  unfold windowHistory
  refine Prod.ext ?_ ?_
  · exact (node (S+0) (by omega) (by omega)).symm
  · funext i
    exact (node (S+i.succ.val) (by have := i.isLt; simp; omega) (by have := i.isLt; simp; omega)).symm

set_option maxHeartbeats 1600000 in
/-- Time stationarity of held-framed actions: a cut, held set and frame
placed at any start time `S` of a longer history have the same mean
action as on the length-`L` history. -/
theorem wilson_held_framed_action_time_mean {β : ℝ} (hβ : 0 ≤ β) (L S M : ℕ)
    (H : Finset (PinnedLink L a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (E : Finset (PinnedLink L a n)) (inner : ∀ x ∈ E, 0 < x.1.val ∧ x.1.val < L) :
    (∫ z, heldFramedMaskAction β (H.image (timeLink L S M)) (frameTime L S M H U)
        (E.image (timeLink L S M)) z ∂wilsonStationaryPairPathLaw β (L+S+M)) =
      ∫ z, heldFramedMaskAction β H U E z ∂wilsonStationaryPairPathLaw β L := by
  let A := heldFramedMaskAction β H U E
  have Ab := held_framed_mask_action_bm hβ H U Um E
  let F := fun win : Fin (L+1) → WilsonSlicePair a n => A (win 0,fun i => win i.succ)
  have Fm : Measurable (fun win : Fin (L+1) → WilsonSlicePair a n => (win 0,fun i : Fin L => win i.succ)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun i => measurable_pi_apply i.succ)
  have Fb : BM F := Replica.bm_comp Ab Fm
  have law := wilson_stationary_pair_window_law hβ L S M Fb
  dsimp only at law
  simp_rw [held_framed_mask_action_time β L S M H U E inner,history_window_eq_window_history]
  refine law.trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  rfl

/-- Two families of occurrences read through one address map with at
most one address per occurrence differ in at most two addresses for
each differing occurrence. -/
theorem occurrence_addresses_symmDiff_card {ι κ α : Type*} [DecidableEq κ] [DecidableEq α]
    (I : Finset ι) (f g : ι → κ) (addr : κ → Finset α) (single : ∀ x, (addr x).card ≤ 1) :
    ((I.biUnion fun i => addr (f i)) ∆ (I.biUnion fun i => addr (g i))).card ≤
      2*(I.filter fun i => f i ≠ g i).card := by
  classical
  let D := I.filter fun i => f i ≠ g i
  have sub : (I.biUnion fun i => addr (f i)) ∆ (I.biUnion fun i => addr (g i)) ⊆
      D.biUnion (fun i => addr (f i) ∪ addr (g i)) := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨inF,notG⟩|⟨inG,notF⟩
    · obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp inF
      have ne : f i ≠ g i := fun e => notG (Finset.mem_biUnion.mpr ⟨i,hi,e ▸ hx⟩)
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩,Finset.mem_union_left _ hx⟩
    · obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp inG
      have ne : f i ≠ g i := fun e => notF (Finset.mem_biUnion.mpr ⟨i,hi,e.symm ▸ hx⟩)
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩,Finset.mem_union_right _ hx⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le).trans ?_)
  calc (∑ i ∈ D, (addr (f i) ∪ addr (g i)).card)
      ≤ ∑ _i ∈ D, 2 := Finset.sum_le_sum fun i _ =>
        (Finset.card_union_le _ _).trans (by have := single (f i); have := single (g i); omega)
    _ = 2*D.card := by rw [Finset.sum_const,smul_eq_mul,mul_comm]

end

end Foundations.Substitutions.WilsonTick
