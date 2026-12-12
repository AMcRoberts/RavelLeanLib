import Foundations.Substitutions.WilsonTick.FieldContinuumReferenceAction

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped BigOperators

noncomputable section
variable {a : Axis} {n : Side} {N : ℕ}

/-- Spatial shift of a tile by a row vector. -/
def tileShift (v : Row a n) (e : Tile a n) : Tile a n := (e.1+v,e.2)

def linkShift (v : Row a n) (x : PinnedLink N a n) : PinnedLink N a n := (x.1,tileShift v x.2)

theorem tile_shift_injective (v : Row a n) : Function.Injective (tileShift (a := a) v) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [tileShift,add_left_inj] at h1 h2
  exact Prod.ext h1 h2

theorem link_shift_injective (v : Row a n) : Function.Injective (linkShift (N := N) (a := a) v) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := tile_shift_injective v (congrArg Prod.snd h)
  exact Prod.ext h1 h2

/-- The same interaction translated by `v`. -/
def interactionShift (v : Row a n) : PinnedInteraction N a n → PinnedInteraction N a n
  | .inl u => .inl u
  | .inr (j,.inl e) => .inr (j,.inl (tileShift v e))
  | .inr (j,.inr (.inl f)) => .inr (j,.inr (.inl (f.1+v,f.2)))
  | .inr (j,.inr (.inr f)) => .inr (j,.inr (.inr (f.1+v,f.2)))

theorem interaction_shift_injective (v : Row a n) :
    Function.Injective (interactionShift (N := N) (a := a) v) := by
  intro x y h
  rcases x with u|⟨j,e|f|f⟩ <;> rcases y with u'|⟨j',e'|f'|f'⟩ <;>
    simp_all [interactionShift,tileShift,Prod.ext_iff]

/-- Translate a paired slice: the translated slice reads link `e`
where the original reads `e + v`. -/
def pairShift (v : Row a n) (x : WilsonSlicePair a n) : WilsonSlicePair a n :=
  (fun e => x.1 (tileShift v e),fun e => x.2 (tileShift v e))

theorem pinned_history_link_shift (v : Row a n) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (x : PinnedLink N a n) :
    pinnedHistoryLink (pairShift v p) (fun i => pairShift v (q i)) x =
      pinnedHistoryLink p q (linkShift v x) := by
  have node : Fin.cons (α := fun _ => WilsonSlicePair a n) (pairShift v p) (fun i => pairShift v (q i)) x.1 =
      pairShift v (Fin.cons (α := fun _ => WilsonSlicePair a n) p q x.1) := by
    induction x.1 using Fin.cases <;> rfl
  unfold pinnedHistoryLink
  rw [node]
  rfl

theorem forward_shift (v : Row a n) (x : Row a n) (b : Flat a) :
    forward a x b + v = forward a (x+v) b := by
  unfold forward; abel

theorem small_loop_shift (v : Row a n) (X : Leaf SUtwo a n) (f : SmallFace a n) :
    smallLoop a (fun e => X (tileShift v e)) f = smallLoop a X (f.1+v,f.2) := by
  simp only [smallLoop,tileShift,forward_shift]

private theorem face_support_low (j : Fin N) (f : SmallFace a n) :
    pinnedInteractionSupport (N := N) (.inr (j,.inr (.inl f))) =
      ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),(forward a f.1 f.2.val.2,f.2.val.1),
        (f.1,f.2.val.2)} : Finset (Tile a n)).image (fun e => (j.castSucc,e)) := rfl

private theorem face_support_high (j : Fin N) (f : SmallFace a n) :
    pinnedInteractionSupport (N := N) (.inr (j,.inr (.inr f))) =
      ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),(forward a f.1 f.2.val.2,f.2.val.1),
        (f.1,f.2.val.2)} : Finset (Tile a n)).image (fun e => (j.succ,e)) := rfl

/-- Supports move with the interaction. -/
private theorem face_links_shift (v : Row a n) (f : SmallFace a n) :
    ({((f.1+v,f.2).1,(f.1+v,f.2).2.val.1),(forward a (f.1+v,f.2).1 (f.1+v,f.2).2.val.1,(f.1+v,f.2).2.val.2),
      (forward a (f.1+v,f.2).1 (f.1+v,f.2).2.val.2,(f.1+v,f.2).2.val.1),((f.1+v,f.2).1,(f.1+v,f.2).2.val.2)} :
        Finset (Tile a n)) =
      ({(f.1,f.2.val.1),(forward a f.1 f.2.val.1,f.2.val.2),(forward a f.1 f.2.val.2,f.2.val.1),
        (f.1,f.2.val.2)} : Finset (Tile a n)).image (tileShift v) := by
  classical
  simp only [Finset.image_insert,Finset.image_singleton,tileShift,forward_shift]

/-- Supports move with the interaction. -/
theorem pinned_interaction_support_shift (v : Row a n) (i : PinnedInteraction N a n) :
    pinnedInteractionSupport (interactionShift v i) =
      (pinnedInteractionSupport i).image (linkShift v) := by
  classical
  rcases i with u|⟨j,e|f|f⟩
  · ext x
    simp only [interactionShift,pinnedInteractionSupport,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨e,rfl⟩
      refine ⟨(Fin.last N,(e.1-v,e.2)),⟨_,rfl⟩,?_⟩
      simp [linkShift,tileShift]
    · rintro ⟨_,⟨e,rfl⟩,rfl⟩
      exact ⟨tileShift v e,rfl⟩
  · ext x
    simp [interactionShift,pinnedInteractionSupport,linkShift]
  · rw [show interactionShift v (.inr (j,.inr (.inl f))) = .inr (j,.inr (.inl (f.1+v,f.2))) from rfl,
      face_support_low,face_support_low,Finset.image_image,face_links_shift,Finset.image_image]
    rfl
  · rw [show interactionShift v (.inr (j,.inr (.inr f))) = .inr (j,.inr (.inr (f.1+v,f.2))) from rfl,
      face_support_high,face_support_high,Finset.image_image,face_links_shift,Finset.image_image]
    rfl


theorem interaction_shift_neg (v : Row a n) (i : PinnedInteraction N a n) :
    interactionShift v (interactionShift (-v) i) = i := by
  rcases i with u|⟨j,e|f|f⟩ <;> simp [interactionShift,tileShift]

theorem mem_image_link_shift (v : Row a n) (R : Finset (PinnedLink N a n)) (x : PinnedLink N a n) :
    linkShift v x ∈ R.image (linkShift v) ↔ x ∈ R := by
  classical
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
    rwa [← link_shift_injective v e]
  · exact Finset.mem_image_of_mem _

theorem pinned_cut_interactions_shift (v : Row a n) (R : Finset (PinnedLink N a n))
    (i : PinnedInteraction N a n) :
    interactionShift v i ∈ pinnedCutInteractions (R.image (linkShift v)) ↔ i ∈ pinnedCutInteractions R := by
  classical
  simp only [pinnedCutInteractions,Finset.mem_filter,Finset.mem_univ,true_and,
    pinned_interaction_support_shift]
  constructor
  · rintro ⟨⟨u,hu,uin⟩,⟨w,hw,wout⟩⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨⟨x,hx,(mem_image_link_shift v R x).mp uin⟩,⟨y,hy,fun h => wout ((mem_image_link_shift v R y).mpr h)⟩⟩
  · rintro ⟨⟨x,hx,hin⟩,⟨y,hy,hout⟩⟩
    exact ⟨⟨_,Finset.mem_image_of_mem _ hx,(mem_image_link_shift v R x).mpr hin⟩,
      ⟨_,Finset.mem_image_of_mem _ hy,fun h => hout ((mem_image_link_shift v R y).mp h)⟩⟩

theorem spatial_mixed_price_shift (v : Row a n) (R : Finset (PinnedLink N a n)) (t : Fin (N+1))
    (f : SmallFace a n) (X Y : Leaf SUtwo a n) :
    spatialMixedPrice R t f (fun e => X (tileShift v e)) (fun e => Y (tileShift v e)) =
      spatialMixedPrice (R.image (linkShift v)) t (f.1+v,f.2) X Y := by
  classical
  have col (A B : Leaf SUtwo a n) :
      cutColouredLeaf R t (fun e => A (tileShift v e)) (fun e => B (tileShift v e)) =
        fun e => cutColouredLeaf (R.image (linkShift v)) t A B (tileShift v e) := by
    funext e
    unfold cutColouredLeaf
    have key : ((t,tileShift v e) : PinnedLink N a n) ∈ R.image (linkShift v) ↔ (t,e) ∈ R :=
      mem_image_link_shift v R (t,e)
    by_cases h : (t,e) ∈ R
    · rw [if_pos h,if_pos (key.mpr h)]
    · rw [if_neg h,if_neg (fun h' => h (key.mp h'))]
  unfold spatialMixedPrice
  rw [col,col,small_loop_shift,small_loop_shift,small_loop_shift,small_loop_shift]

/-- Each charge of the translated history is the charge of the
translated interaction on the original history, for the translated cut. -/
theorem pinned_interaction_log_charge_shift (β : ℝ) (v : Row a n) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (i : PinnedInteraction N a n) (hi : i ∈ pinnedCutInteractions R) (live : i ≠ .inl ()) :
    pinnedInteractionLogCharge β (pairShift v p) (fun k => pairShift v (q k)) R i =
      pinnedInteractionLogCharge β p q (R.image (linkShift v)) (interactionShift v i) := by
  classical
  rcases i with u|⟨j,e|f|f⟩
  · cases u; exact (live rfl).elim
  · obtain ⟨_,⟨x,hx,xin⟩,⟨y,hy,yout⟩⟩ := Finset.mem_filter.mp hi
    have hx' : x = (j.castSucc,e) ∨ x = (j.succ,e) := by simpa [pinnedInteractionSupport] using hx
    have hy' : y = (j.castSucc,e) ∨ y = (j.succ,e) := by simpa [pinnedInteractionSupport] using hy
    have cross : ((j.castSucc,e) ∈ R ↔ (j.succ,e) ∉ R) := by
      rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;> tauto
    have cross' : ((j.castSucc,tileShift v e) ∈ R.image (linkShift v) ↔
        (j.succ,tileShift v e) ∉ R.image (linkShift v)) := by
      rw [show ((j.castSucc,tileShift v e) : PinnedLink N a n) = linkShift v (j.castSucc,e) from rfl,
        show ((j.succ,tileShift v e) : PinnedLink N a n) = linkShift v (j.succ,e) from rfl,
        mem_image_link_shift,mem_image_link_shift]
      exact cross
    rw [pinned_temporal_log_charge_of_crossing β _ _ R j e cross,
      show interactionShift v (.inr (j,.inl e)) = .inr (j,.inl (tileShift v e)) from rfl,
      pinned_temporal_log_charge_of_crossing β _ _ _ j (tileShift v e) cross']
    unfold pinnedPlaquetteCrossing
    rw [pinned_history_link_shift,pinned_history_link_shift]
    rfl
  · rw [(pinned_spatial_log_charge_mixed β _ _ R j f).1,
      show interactionShift v (.inr (j,.inr (.inl f))) = .inr (j,.inr (.inl (f.1+v,f.2))) from rfl,
      (pinned_spatial_log_charge_mixed β p q _ j (f.1+v,f.2)).1,← spatial_mixed_price_shift]
    simp only [pinned_history_link_shift]
    rfl
  · rw [(pinned_spatial_log_charge_mixed β _ _ R j f).2,
      show interactionShift v (.inr (j,.inr (.inr f))) = .inr (j,.inr (.inr (f.1+v,f.2))) from rfl,
      (pinned_spatial_log_charge_mixed β p q _ j (f.1+v,f.2)).2,← spatial_mixed_price_shift]
    simp only [pinned_history_link_shift]
    rfl

/-- Translation covariance of the complete contour action: translating
the whole history is the same as translating the cut. -/
theorem pinned_contour_log_action_shift (β : ℝ) (v : Row a n) (p : WilsonSlicePair a n)
    (q : Fin N → WilsonSlicePair a n) (R : Finset (PinnedLink N a n))
    (term : ∀ e : Tile a n, (Fin.last N,e) ∉ R) :
    pinnedContourLogAction β (pairShift v p) (fun k => pairShift v (q k)) R =
      pinnedContourLogAction β p q (R.image (linkShift v)) := by
  classical
  unfold pinnedContourLogAction
  have img : pinnedCutInteractions (R.image (linkShift v)) =
      (pinnedCutInteractions R).image (interactionShift v) := by
    ext i'
    rw [Finset.mem_image]
    constructor
    · intro h
      refine ⟨interactionShift (-v) i',?_,interaction_shift_neg v i'⟩
      rw [← pinned_cut_interactions_shift v R,interaction_shift_neg]
      exact h
    · rintro ⟨i,hi,rfl⟩
      exact (pinned_cut_interactions_shift v R i).mpr hi
  rw [img,Finset.sum_image (fun x _ y _ h => interaction_shift_injective v h)]
  apply Finset.sum_congr rfl
  intro i hi
  apply pinned_interaction_log_charge_shift β v p q R i hi
  rintro rfl
  obtain ⟨⟨x,hx,xin⟩,_⟩ := (Finset.mem_filter.mp hi).2
  simp only [pinnedInteractionSupport,Finset.mem_image,Finset.mem_univ,true_and] at hx
  obtain ⟨e,rfl⟩ := hx
  exact term e xin

end

end Foundations.Substitutions.WilsonTick
