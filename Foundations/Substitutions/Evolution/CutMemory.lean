import Foundations.Substitutions.Evolution.TimingInformation

/-! # The state of a no-idle trajectory at a cut

A pending edge into the unfinished region records its remaining duration.
A compressed alternative stores only the arrivals which cannot be deduced
from an unfinished predecessor. All times are relative to the observation.
-/
namespace Foundations.Substitutions.Evolution.CutMemory
open CausalSectors BoundaryClock
open scoped Classical
noncomputable section
variable {n : ℕ} {S V : Finset (Addr n)} {u : Fin n → ℝ}
    {T U : Addr n → ℝ} {t s : ℝ}

def future (S : Finset (Addr n)) (T : Addr n → ℝ) (t : ℝ) : Finset (Addr n) :=
  S.filter fun x => t < T x

def pending (S : Finset (Addr n)) (u : Fin n → ℝ) (T : Addr n → ℝ)
    (t : ℝ) (x : Addr n) (j : Fin n) : ℝ :=
  if x ∈ S then max 0 (T x + u j - t) else 0

/-- Compare only the edges from the completed side into live sites. -/
def sameFront (S V : Finset (Addr n)) (u : Fin n → ℝ) (T U : Addr n → ℝ) (t s : ℝ) :=
  ∀ x, x ∉ future S T t → ∀ j : Fin n, x + Pi.single j 1 ∈ future S T t →
    pending S u T t x j = pending V u U s x j

/-- Even among missing or completed incoming sites, only a strictly
positive residual can determine a future date. -/
theorem front_le (legal : Legal S u T) {x : Addr n} {j : Fin n}
    (m : x + Pi.single j 1 ∈ future S T t) :
    pending S u T t x j ≤ T (x+Pi.single j 1) - t := by
  obtain ⟨y,lt⟩ := Finset.mem_filter.mp m
  unfold pending
  split
  · rename_i hx
    have h := legal.2 _ hx _ y
    exact max_le (by linarith) (by linarith)
  · linarith

theorem from_front_le (legal : Legal V u U) (tight : NoIdle S u T)
    (now : 0 ≤ t) (same : future S T t = future V U s)
    (front : sameFront S V u T U t s) :
    ∀ y ∈ future S T t, T y - t ≤ U y - s := by
  intro y hy
  let bad := (future S T t).filter (fun z => U z - s < T z - t)
  by_contra! gt
  have mem : y ∈ bad := Finset.mem_filter.mpr ⟨hy,gt⟩
  obtain ⟨z,hz,least⟩ := Finset.exists_min_image bad CausalSectors.grade ⟨y,mem⟩
  obtain ⟨live,late⟩ := Finset.mem_filter.mp hz
  obtain ⟨zs,zt⟩ := Finset.mem_filter.mp live
  obtain ⟨v,vs,j,e,forced⟩ := tight z zs (now.trans_lt zt)
  have other : z ∈ future V U s := same ▸ live
  by_cases left : v ∈ future S T t
  · have earlier : T v - t ≤ U v - s := by
      by_contra! wrong
      have cmp := least v (Finset.mem_filter.mpr ⟨left,wrong⟩)
      rw [e] at cmp
      have step : CausalSectors.grade (v+Pi.single j 1) = CausalSectors.grade v + 1 := by
        simp [CausalSectors.grade,Pi.single_apply,Finset.sum_add_distrib]
      omega
    have vm : v ∈ future V U s := same ▸ left
    have h := legal.2 v (Finset.mem_filter.mp vm).1 j (e ▸ (Finset.mem_filter.mp other).1)
    rw [← e] at h
    linarith
  have edge : v + Pi.single j 1 ∈ future S T t := e ▸ live
  have h := front_le (t := s) legal (same ▸ edge)
  rw [← front v left j edge,pending,if_pos vs,← e] at h
  linarith only [late,forced,le_trans (le_max_right _ _) h]

/-- Sufficient Markov data for two cuts, even at different clock origins. -/
theorem from_front (a : Legal S u T) (b : NoIdle S u T)
    (c : Legal V u U) (d : NoIdle V u U) (now : 0 ≤ t) (then' : 0 ≤ s)
    (same : future S T t = future V U s) (front : sameFront S V u T U t s) :
    ∀ y ∈ future S T t, T y - t = U y - s := by
  have back : sameFront V S u U T s t := by
    intro x hx j m
    rw [← same] at hx m
    exact (front x hx j m).symm
  intro y hy
  exact le_antisymm (from_front_le c b now same front y hy)
    (from_front_le a d then' same.symm back y (same ▸ hy))

/-- The canonical record at a receiver is zero whenever an unfinished
predecessor already forces its date. -/
def pinned (R : Finset (Addr n)) (u : Fin n → ℝ) (T : Addr n → ℝ)
    (t : ℝ) (y : Addr n) :=
  if ∃ x ∈ R, ∃ j : Fin n, y = x + Pi.single j 1 ∧ T y = T x + u j then 0
  else T y - t

theorem pinned_le (R : Finset (Addr n)) (u : Fin n → ℝ) (T : Addr n → ℝ)
    (t : ℝ) {y : Addr n} (lt : t < T y) :
    pinned R u T t y ≤ T y - t := by
  unfold pinned
  split <;> linarith

theorem pinned_on_front (tight : NoIdle S u T) (now : 0 ≤ t)
    {y : Addr n} (live : y ∈ future S T t)
    (nz : pinned (future S T t) u T t y ≠ 0) :
    ∃ x ∈ S, x ∉ future S T t ∧ ∃ j : Fin n, y = x + Pi.single j 1 ∧
      pending S u T t x j = T y - t := by
  obtain ⟨ys,lt⟩ := Finset.mem_filter.mp live
  obtain ⟨x,xs,j,e,h⟩ := tight y ys (now.trans_lt lt)
  refine ⟨x,xs,?_,j,e,?_⟩
  · exact fun m => nz (if_pos ⟨x,m,j,e,h⟩)
  rw [pending,if_pos xs,← h,max_eq_right (sub_nonneg.mpr lt.le)]

theorem pinned_controls (legal : Legal V u U) (same : future S T t = future V U s)
    (agree : ∀ y ∈ future S T t, pinned (future S T t) u T t y = pinned (future S T t) u U s y) :
    ∀ y ∈ future S T t, T y - t ≤ U y - s := by
  intro y hy
  let R := future S T t
  let bad := R.filter (fun z => U z - s < T z - t)
  by_contra! gt
  have mem : y ∈ bad := Finset.mem_filter.mpr ⟨hy,gt⟩
  obtain ⟨z,hz,least⟩ := Finset.exists_min_image bad CausalSectors.grade ⟨y,mem⟩
  obtain ⟨live,late⟩ := Finset.mem_filter.mp hz
  have other : z ∈ future V U s := same ▸ live
  obtain ⟨zs,lt⟩ := Finset.mem_filter.mp other
  have low := (agree z live).trans_le (pinned_le R u U s lt)
  by_cases h : ∃ x ∈ R, ∃ j : Fin n, z = x + Pi.single j 1 ∧ T z = T x + u j
  · obtain ⟨x,m,j,e,hit⟩ := h
    have earlier : T x - t ≤ U x - s := by
      by_contra! wrong
      have cmp := least x (Finset.mem_filter.mpr ⟨m,wrong⟩)
      rw [e] at cmp
      have step : CausalSectors.grade (x+Pi.single j 1) = CausalSectors.grade x + 1 := by
        simp [CausalSectors.grade,Pi.single_apply,Finset.sum_add_distrib]
      omega
    have vm : x ∈ future V U s := same ▸ m
    have bound := legal.2 x (Finset.mem_filter.mp vm).1 j (e ▸ zs)
    rw [← e] at bound
    linarith
  have e : pinned R u T t z = T z - t := if_neg h
  exact late.not_ge (e.symm.trans_le low)

theorem same_prediction_iff (a : Legal S u T) (b : Legal V u U)
    (same : future S T t = future V U s) :
    (∀ y ∈ future S T t, T y - t = U y - s) ↔
      ∀ y ∈ future S T t, pinned (future S T t) u T t y =
        pinned (future S T t) u U s y := by
  let R := future S T t
  constructor
  · intro eq y hy
    have test : (∃ x ∈ R, ∃ j : Fin n, y = x + Pi.single j 1 ∧ T y = T x + u j) ↔
        (∃ x ∈ R, ∃ j : Fin n, y = x + Pi.single j 1 ∧ U y = U x + u j) := by
      constructor <;> rintro ⟨x,hx,j,e,h⟩ <;>
        exact ⟨x,hx,j,e,by linarith only [eq y hy,eq x hx,h]⟩
    change pinned R u T t y = pinned R u U s y
    rw [pinned,pinned,if_congr test rfl (eq y hy)]
  · intro eq y hy
    have rev : ∀ z ∈ future V U s, pinned (future V U s) u U s z =
        pinned (future V U s) u T t z := by
      rw [← same]
      exact fun z h => (eq z h).symm
    exact le_antisymm (pinned_controls b same eq y hy)
      (pinned_controls a same.symm rev y (same ▸ hy))

/-- A replay uses a nonnegative release date at each unfinished site.
The site waits for this date and all unfinished predecessors. -/
def Replay (R : Finset (Addr n)) (u : Fin n → ℝ) (release D : Addr n → ℝ) :=
  Legal R u D ∧ ∀ y ∈ R, 0 ≤ release y ∧ release y ≤ D y ∧
    (D y = release y ∨ ∃ x ∈ R, ∃ j : Fin n, y = x + Pi.single j 1 ∧ D y = D x + u j)

def remaining (T : Addr n → ℝ) (t : ℝ) (y : Addr n) := T y - t

theorem remaining_legal (legal : Legal S u T) :
    Legal (future S T t) u (remaining T t) := by
  constructor
  · exact fun y h => sub_nonneg.mpr (Finset.mem_filter.mp h).2.le
  intro x hx j hy
  unfold remaining
  linarith only [legal.2 x (Finset.mem_filter.mp hx).1 j (Finset.mem_filter.mp hy).1]

theorem replay_pinned (legal : Legal S u T) :
    Replay (future S T t) u (pinned (future S T t) u T t) (remaining T t) := by
  refine ⟨remaining_legal legal,fun y hy => ?_⟩
  have pos := sub_pos.mpr (Finset.mem_filter.mp hy).2
  unfold pinned remaining
  split
  · rename_i h
    obtain ⟨x,hx,j,e,eq⟩ := h
    exact ⟨le_rfl,pos.le,Or.inr ⟨x,hx,j,e,by linarith only [eq]⟩⟩
  exact ⟨pos.le,le_rfl,.inl rfl⟩

/-- Minimal among release-date representations with the same edge costs. -/
theorem pinned_le_release {release : Addr n → ℝ}
    (ok : Replay (future S T t) u release (remaining T t)) :
    ∀ y ∈ future S T t, pinned (future S T t) u T t y ≤ release y := by
  intro y hy
  obtain ⟨nn,_,eq⟩ := ok.2 y hy
  unfold pinned
  split
  · exact nn
  rename_i no
  rcases eq with h|⟨x,hx,j,e,d⟩
  · exact h.le
  unfold remaining at d
  exact False.elim (no ⟨x,hx,j,e,by linarith only [d]⟩)

/-- The release times can be computed using just the pending edges,
before compressing. -/
def boundaryRelease (S : Finset (Addr n)) (u : Fin n → ℝ) (T : Addr n → ℝ)
    (t : ℝ) (y : Addr n) : ℝ :=
  let f := fun j : Fin n =>
    let x := y - Pi.single j 1
    if x ∈ future S T t then 0 else pending S u T t x j
  (insert (0 : ℝ) (Finset.univ.image f)).max' (Finset.insert_nonempty _ _)

theorem replay_boundary (legal : Legal S u T) (tight : NoIdle S u T) (now : 0 ≤ t) :
    Replay (future S T t) u (boundaryRelease S u T t) (remaining T t) := by
  refine ⟨remaining_legal legal,fun y hy => ?_⟩
  let f := fun j : Fin n =>
    let x := y - Pi.single j 1
    if x ∈ future S T t then 0 else pending S u T t x j
  let values := insert (0 : ℝ) (Finset.univ.image f)
  have ne : values.Nonempty := Finset.insert_nonempty _ _
  have up : boundaryRelease S u T t y ≤ remaining T t y := by
    apply Finset.max'_le
    intro q hq
    rcases Finset.mem_insert.mp hq with eq|im
    · rw [eq]; exact (remaining_legal legal).1 y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp im
    change f j ≤ _
    dsimp only [f]
    split
    · exact (remaining_legal legal).1 y hy
    have m : y - Pi.single j 1 + Pi.single j 1 ∈ future S T t := by simpa
    have e := front_le legal m
    rw [sub_add_cancel] at e
    exact e
  refine ⟨Finset.le_max' values 0 (Finset.mem_insert_self _ _),up,?_⟩
  obtain ⟨ys,lt⟩ := Finset.mem_filter.mp hy
  obtain ⟨x,xs,j,e,eq⟩ := tight y ys (now.trans_lt lt)
  by_cases hx : x ∈ future S T t
  · exact .inr ⟨x,hx,j,e,by unfold remaining; linarith only [eq]⟩
  left
  apply le_antisymm _ up
  have seen : f j ∈ values := Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h := Finset.le_max' values (f j) seen
  have key : f j = remaining T t y := by
    dsimp only [f]
    rw [show y-Pi.single j 1 = x by rw [e,add_sub_cancel_right],if_neg hx,
      pending,if_pos xs,← eq,max_eq_right (sub_nonneg.mpr lt.le)]
    rfl
  exact key.symm.trans_le h

/-- With a fixed release vector all legal replays agree. -/
theorem replay_unique {R : Finset (Addr n)} {release : Addr n → ℝ}
    (a : Replay R u release T) (b : Replay R u release U) :
    ∀ y ∈ R, T y = U y := by
  suffices le : ∀ V W : Addr n → ℝ, Replay R u release V → Replay R u release W →
      ∀ z ∈ R, V z ≤ W z from fun y hy =>
        le_antisymm (le T U a b y hy) (le U T b a y hy)
  intro V W av bw z hz
  let bad := R.filter (fun w => W w < V w)
  by_contra! low
  have mem : z ∈ bad := Finset.mem_filter.mpr ⟨hz,low⟩
  obtain ⟨y,hy,minimal⟩ := Finset.exists_min_image bad CausalSectors.grade ⟨z,mem⟩
  obtain ⟨yr,late⟩ := Finset.mem_filter.mp hy
  rcases (av.2 y yr).2.2 with root|⟨x,hx,j,e,hit⟩
  · exact late.not_ge (root.trans_le (bw.2 y yr).2.1)
  have edge := bw.1.2 x hx j (e ▸ yr)
  rw [← e] at edge
  have earlier : W x < V x := by linarith only [edge,late,hit]
  have m := minimal x (Finset.mem_filter.mpr ⟨hx,earlier⟩)
  rw [e] at m
  have g : CausalSectors.grade (x+Pi.single j 1) = CausalSectors.grade x + 1 := by
    simp [CausalSectors.grade,Pi.single_apply,Finset.sum_add_distrib]
  omega

end
end Foundations.Substitutions.Evolution.CutMemory
