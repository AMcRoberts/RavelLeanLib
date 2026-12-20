import Foundations.Substitutions.Evolution.BoundaryClock

/-! # Duration and propagation of an interaction after actual root flips

Dates are compared on the same chart before and after removing a set of
roots. Coordinates, time units and all other inputs are fixed.
-/
namespace Foundations.Substitutions.Evolution.BoundaryPulse
open CausalSectors CausalResponse BoundaryClock PisotSpec.NonunitReturnSeparation
noncomputable section
open scoped Classical
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ} {x y a b : Addr n}

/-- For any deadline, compare with the cut on which every root was
completed. Only the uncompleted roots can impose additional constraints. -/
theorem deadline (A : Set (Addr n)) (hx : x ∈ nextCut S) (t : ℝ) :
    date (recut S A) u x ≤ t ↔ date (nextCut S) u x ≤ t ∧
    ∀ r ∈ Roots S, r ≤ x → t < observedLength u x - observedLength u r → r ∈ A := by
  constructor
  · intro done
    constructor
    · obtain ⟨z,hz,zx,e⟩ := first_attained (nextCut S) u hx
      have mem : z ∈ recut S A :=
        Finset.mem_filter.mpr ⟨(in_next.mp hz).1,.inl (in_next.mp hz).2⟩
      unfold date at *
      linarith only [e,done,first_le (u := u) mem zx]
    · intro r hr rx late
      by_contra no
      have m : r ∈ recut S A := Finset.mem_filter.mpr ⟨hr.1,.inr no⟩
      unfold date at done
      linarith only [first_le (u := u) m rx,late,done]
  · rintro ⟨ready,roots⟩
    have m : x ∈ recut S A :=
      Finset.mem_filter.mpr ⟨(in_next.mp hx).1,.inl (in_next.mp hx).2⟩
    obtain ⟨z,hz,zx,e⟩ := first_attained _ u m
    obtain ⟨zs,keep⟩ := Finset.mem_filter.mp hz
    rw [date,e]
    by_cases h : z ∈ Roots S
    · exact le_of_not_gt fun late => (keep.resolve_left (not_not.mpr h)) (roots z h zx late)
    · unfold date at ready
      linarith only [ready,first_le (u := u) (in_next.mpr ⟨zs,h⟩) zx]

/-- Exact mixed derivative in the two binary preparations with all
other roots advanced. The right endpoint is open. -/
theorem pulse (hx : x ∈ nextCut S)
    (ha : a ∈ Roots S) (ax : a ≤ x) (hb : b ∈ Roots S) (bx : b ≤ x) (t : ℝ) :
    mixed (fun i j => if date (recut S (prepare (Roots S) a b i j)) u x ≤ t
        then 1 else 0) =
      if date (nextCut S) u x ≤ t ∧
         t < observedLength u x - max (observedLength u a) (observedLength u b)
      then 1 else 0 := by
  let H := observedLength u
  have rule (i j) : date (recut S (prepare (Roots S) a b i j)) u x ≤ t ↔
      date (nextCut S) u x ≤ t ∧ (t < H x - H a → i = true) ∧
      (t < H x - H b → j = true) := by
    rw [deadline _ hx]
    refine and_congr_right fun _ => ⟨fun h => ⟨fun l => (h a ha ax l).2.1 rfl,
      fun l => (h b hb bx l).2.2 rfl⟩,?_⟩
    rintro ⟨hi,hj⟩ z hz _ l
    exact ⟨hz,fun e => hi (e ▸ l),fun e => hj (e ▸ l)⟩
  have both : t < H x - max (H a) (H b) ↔ t < H x - H a ∧ t < H x - H b := by
    rcases le_total (H a) (H b) with h|h
    · rw [max_eq_right h]; constructor <;> intro e <;> first | linarith | constructor <;> linarith
    · rw [max_eq_left h]; constructor <;> intro e <;> first | linarith | constructor <;> linarith
  change _ = if date (nextCut S) u x ≤ t ∧ t < H x - max (H a) (H b) then 1 else 0
  by_cases start : date (nextCut S) u x ≤ t <;> by_cases left : t < H x - H a <;>
    by_cases right : t < H x - H b <;> simp [mixed,rule,both,start,left,right]

/-- Receiver-local width at any fixed source-height threshold. For
multiple sources take their greatest height. -/
def span (S : Finset (Addr n)) (u : Fin n → ℝ) (h : ℝ) (x : Addr n) :=
  max 0 (firstHeight (nextCut S) u x - h)

theorem narrows (hx : x ∈ nextCut S) (xy : x ≤ y) (h : ℝ) :
    span S u h y ≤ span S u h x := by
  obtain ⟨z,m,zx,e⟩ := first_attained _ u hx
  unfold span
  rw [e]
  exact max_le_max le_rfl (by linarith only [first_le (u := u) m (zx.trans xy)])

theorem no_revival (hx : x ∈ nextCut S) (xy : x ≤ y) {h : ℝ}
    (off : span S u h x = 0) : span S u h y = 0 :=
  le_antisymm ((narrows hx xy h).trans_eq off) (le_max_left _ _)

theorem blocked_iff (hx : x ∈ nextCut S) (h : ℝ) :
    span S u h x = 0 ↔ ∃ z ∈ nextCut S, z ≤ x ∧ observedLength u z ≤ h := by
  unfold span
  constructor
  · intro zero
    obtain ⟨z,m,zx,e⟩ := first_attained _ u hx
    exact ⟨z,m,zx,by linarith only [zero,e,le_max_right (0:ℝ) (firstHeight (nextCut S) u x-h)]⟩
  · rintro ⟨z,m,zx,le⟩
    exact max_eq_left (sub_nonpos.mpr ((first_le m zx).trans le))

/-- At a non-elementary advance, the old minimizing root and the
parent of the new minimum are distinct. Both are needed for the
earliest exposure. The second root wins by using a cheaper direction. -/
theorem switch (cut : ConvexCut S) (pos : ∀ i, 0 < u i) (hx : x ∈ nextCut S)
    (none : ∀ j, advance S u x ≠ u j) :
    ∃ a ∈ Roots S, ∃ b ∈ Roots S, ∃ j : Fin n, a ≠ b ∧ a ≤ x ∧ b ≤ x ∧
      firstHeight S u x = observedLength u a ∧
      firstHeight (nextCut S) u x = observedLength u b + u j ∧
      span S u (max (observedLength u a) (observedLength u b)) x = u j ∧
      ∀ k : Fin n, a + Pi.single k 1 ≤ x →
        observedLength u b - observedLength u a + u j < u k := by
  obtain ⟨a,ha,ax,old⟩ := first_root pos (in_next.mp hx).1
  obtain ⟨b,hb,j,_,le,new⟩ := boundary_witness cut pos hx
  have bx := (edge_lt (show Edge b (b + Pi.single j 1) from ⟨j,rfl⟩)).le.trans le
  have order := first_le (u := u) hb.1 bx
  have shift : advance S u x = observedLength u b - observedLength u a + u j := by
    rw [advance_eq,new,old]; ring
  refine ⟨a,ha,b,hb,j,?_,ax,bx,old,new,?_,?_⟩
  · rintro rfl; exact none j (by simpa using shift)
  · rw [old] at order
    rw [span,new,max_eq_right order,add_sub_cancel_left,max_eq_right (pos j).le]
  · intro k avail
    have mem := cut a ha.1 x (in_next.mp hx).1 _ (edge_lt (show Edge a (a+Pi.single k 1)
      from ⟨k,rfl⟩)).le avail
    have upper : advance S u x ≤ u k :=
      (boundary_min cut pos hx).2 ⟨a,ha,k,mem,avail,by rw [old]; ring⟩
    rw [← shift]
    exact upper.lt_of_ne (none k)

/-- For a fixed set of sources the closure of the pulse travels by the
edge cost. Its opening also pays for the decrease in boundary height. -/
theorem propagation (hx : x ∈ nextCut S) (k : Fin n) (h : ℝ) :
    let z := x + Pi.single k 1
    let wait := firstHeight (nextCut S) u x - firstHeight (nextCut S) u z
    0 ≤ wait ∧
    date (nextCut S) u z = date (nextCut S) u x + u k + wait ∧
    observedLength u z - h = (observedLength u x - h) + u k ∧
    span S u h z = max 0 (span S u h x - wait) := by
  let z := x + Pi.single k 1
  have xz : x ≤ z := (edge_lt (show Edge x z from ⟨k,rfl⟩)).le
  obtain ⟨v,hv,le,eq⟩ := first_attained _ u hx
  have order : firstHeight (nextCut S) u z ≤ firstHeight (nextCut S) u x :=
    (first_le hv (le.trans xz)).trans_eq eq.symm
  refine ⟨sub_nonneg.mpr order,?_,?_,?_⟩
  · rw [date,date,weight_step]; ring
  · rw [weight_step]; ring
  · change span S u h z = _
    unfold span
    by_cases active : h ≤ firstHeight (nextCut S) u x
    · rw [max_eq_right (sub_nonneg.mpr active)]
      congr 1
      ring
    rw [max_eq_left (sub_nonpos.mpr (order.trans (le_of_not_ge active))),
        max_eq_left (sub_nonpos.mpr (le_of_not_ge active)),
        max_eq_left (sub_nonpos.mpr (sub_nonneg.mpr order))]

/-- A source of height at most h blocks the pulse exactly when one
of its immediate successors of height at most h can reach x. -/
theorem blocked_at_source (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) (h : ℝ) :
    span S u h x = 0 ↔
      ∃ r ∈ Roots S, r ≤ x ∧ ∃ j : Fin n, r j < x j ∧ observedLength u r + u j ≤ h := by
  constructor
  · intro off
    obtain ⟨r,hr,j,_,le,e⟩ := boundary_witness cut pos hx
    have rx := (edge_lt (show Edge r (r + Pi.single j 1) from ⟨j,rfl⟩)).le.trans le
    have up : r j + 1 ≤ x j := by simpa using le j
    have bound := le_max_right (0 : ℝ) (firstHeight (nextCut S) u x - h)
    change firstHeight (nextCut S) u x - h ≤ span S u h x at bound
    exact ⟨r,hr,rx,j,by omega,by linarith⟩
  · rintro ⟨r,hr,rx,j,lt,early⟩
    have up : r < r + Pi.single j 1 := edge_lt ⟨j,rfl⟩
    have le : r + Pi.single j 1 ≤ x := by
      intro k
      by_cases eq : k = j
      · subst k; simp; omega
      simpa [eq] using rx k
    have mem := cut r hr.1 x (in_next.mp hx).1 _ up.le le
    apply (blocked_iff hx h).mpr
    exact ⟨_,in_next.mpr ⟨mem,fun root => root.2 r hr.1 up⟩,le,by rw [weight_step]; exact early⟩

/-- The maximum possible pulse is at the first common receiver.
This statement concerns any fixed finite nonempty source set. -/
theorem strongest_at_join (cut : ConvexCut S) (sources : Finset (Addr n))
    (ne : sources.Nonempty) (many : 1 < sources.card)
    (root : ∀ a ∈ sources, a ∈ Roots S) (past : ∀ a ∈ sources, a ≤ x)
    (hx : x ∈ S) (h : ℝ) :
    let meet := sources.sup' ne id
    meet ∈ nextCut S ∧ span S u h x ≤ span S u h meet := by
  let z := sources.sup' ne id
  have zx : z ≤ x := Finset.sup'_le ne id past
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp many
  have az : a ≤ z := Finset.le_sup' id ha
  have bz : b ≤ z := Finset.le_sup' id hb
  have lt : a < z := az.lt_of_ne (fun eq => (root a ha).2 b (root b hb).1
    ((bz.trans eq.ge).lt_of_ne (Ne.symm ab)))
  have mem : z ∈ nextCut S := in_next.mpr
    ⟨cut a (root a ha).1 x hx z az zx,fun r => r.2 a (root a ha).1 lt⟩
  exact ⟨mem,narrows mem zx h⟩

end
end Foundations.Substitutions.Evolution.BoundaryPulse
