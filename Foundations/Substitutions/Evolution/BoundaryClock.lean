import Foundations.Substitutions.Evolution.RefinementClock

/-! # Timing an intervention by removing the completed roots

The active set lies in one integer chart. No amplitude or advance time
is given as input. The clock uses positive directional durations and
the earliest legal parallel schedule. -/
namespace Foundations.Substitutions.Evolution.BoundaryClock
open CausalSectors PisotSpec.NonunitReturnSeparation
noncomputable section
open scoped Classical
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ} {x a b : Addr n}

def Roots (S : Finset (Addr n)) : Set (Addr n) :=
  {v | v ∈ S ∧ ∀ w ∈ S, ¬ w < v}

def ConvexCut (S : Finset (Addr n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ y, a ≤ y → y ≤ b → y ∈ S

def Edge (a b : Addr n) : Prop := ∃ j : Fin n, b = a + Pi.single j 1

theorem edge_lt (e : Edge a b) : a < b := by
  obtain ⟨j,rfl⟩ := e
  have pos : (0 : Addr n) < Pi.single j 1 := by
    refine lt_of_le_not_ge ?_ ?_
    · intro i
      simp [Pi.single_apply]; split <;> simp
    · intro h
      have := h j
      simp at this
  exact lt_add_of_pos_right a pos

theorem first_step (ab : a < b) : ∃ y, Edge a y ∧ y ≤ b := by
  obtain ⟨j,lt⟩ : ∃ j, a j < b j := by
    by_contra! ge
    exact ab.not_ge ge
  refine ⟨_,⟨j,rfl⟩,fun i => ?_⟩
  by_cases h : i = j
  · subst i
    simp
    omega
  · simpa [Pi.single_apply,h,Ne.symm h] using ab.le i

theorem weight_step (u : Fin n → ℝ) (a : Addr n) (j : Fin n) :
    observedLength u (a + Pi.single j 1) = observedLength u a + u j := by
  simp [observedLength,Pi.single_apply,mul_add,Finset.sum_add_distrib]

theorem height_strict (pos : ∀ i, 0 < u i) : StrictMono (observedLength u) := by
  intro v w lt
  obtain ⟨y,⟨j,rfl⟩,le⟩ := first_step lt
  refine lt_of_lt_of_le (b := observedLength u (v + Pi.single j 1)) ?_ ?_
  · rw [weight_step]; exact lt_add_of_pos_right _ (pos j)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Int.cast_le.mpr (le i)) (pos i).le

/-- An admissible date is nonnegative and respects the local travel time. -/
def Legal (S : Finset (Addr n)) (u : Fin n → ℝ) (T : Addr n → ℝ) :=
  (∀ y ∈ S, 0 ≤ T y) ∧
  ∀ a ∈ S, ∀ j : Fin n, a + Pi.single j 1 ∈ S → T a + u j ≤ T (a + Pi.single j 1)

theorem propagate {a b : Addr n} (cut : ConvexCut S) {T : Addr n → ℝ} (legal : Legal S u T)
    (ha : a ∈ S) (hb : b ∈ S) (le : a ≤ b) :
    T a + (observedLength u b - observedLength u a) ≤ T b := by
  by_cases same : a = b
  · subst b; simp
  obtain ⟨y,e,ly⟩ := first_step (lt_of_le_of_ne le same)
  have mem := cut a ha b hb y (edge_lt e).le ly
  obtain ⟨j,rfl⟩ := e
  have edge := legal.2 a ha j mem
  have next := propagate cut legal mem hb ly
  rw [weight_step] at next
  linarith
termination_by (CausalSectors.grade b - CausalSectors.grade a).toNat
decreasing_by
  have step : CausalSectors.grade (a+Pi.single j 1) = CausalSectors.grade a + 1 := by
    simp [CausalSectors.grade,Pi.single_apply,Finset.sum_add_distrib]
  have small : CausalSectors.grade (a+Pi.single j 1) ≤ CausalSectors.grade b := Finset.sum_le_sum (fun i _ => ly i)
  omega

def past (S : Finset (Addr n)) (x : Addr n) := S.filter (· ≤ x)

def firstHeight (S : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) :=
  if h : (past S x).Nonempty then (past S x).inf' h (observedLength u) else observedLength u x

def date (S : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) :=
  observedLength u x - firstHeight S u x

theorem first_le (mem : a ∈ S) (le : a ≤ x) :
    firstHeight S u x ≤ observedLength u a := by
  have m : a ∈ past S x := Finset.mem_filter.mpr ⟨mem,le⟩
  rw [firstHeight,dif_pos (show (past S x).Nonempty from ⟨a,m⟩)]
  exact Finset.inf'_le _ m

theorem first_attained (S : Finset (Addr n)) (u : Fin n → ℝ) (hx : x ∈ S) :
    ∃ y ∈ S, y ≤ x ∧ firstHeight S u x = observedLength u y := by
  have ne : (past S x).Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,le_rfl⟩⟩
  obtain ⟨y,m,e⟩ := Finset.exists_mem_eq_inf' ne (observedLength u)
  obtain ⟨ys,le⟩ := Finset.mem_filter.mp m
  exact ⟨y,ys,le,by rw [firstHeight,dif_pos ne,e]⟩

theorem first_root (pos : ∀ i, 0 < u i) (hx : x ∈ S) :
    ∃ y ∈ Roots S, y ≤ x ∧ firstHeight S u x = observedLength u y := by
  obtain ⟨y,m,le,e⟩ := first_attained S u hx
  refine ⟨y,⟨m,?_⟩,le,e⟩
  intro z hz lt
  exact (height_strict pos lt).not_ge (e ▸ first_le (u := u) hz (lt.le.trans le))

theorem date_legal (S : Finset (Addr n)) (u : Fin n → ℝ) :
    Legal S u (date S u) := by
  refine ⟨fun y h => sub_nonneg.mpr (first_le h le_rfl),?_⟩
  intro y hy j _
  obtain ⟨z,m,le,e⟩ := first_attained S u hy
  have h := first_le (u := u) m (le.trans (edge_lt (show Edge y (y+Pi.single j 1) from ⟨j,rfl⟩)).le)
  unfold date
  rw [weight_step]
  linarith

theorem date_least (cut : ConvexCut S) {T : Addr n → ℝ} (legal : Legal S u T)
    (hx : x ∈ S) : date S u x ≤ T x := by
  obtain ⟨a,ha,le,e⟩ := first_attained S u hx
  have h := propagate cut legal ha hx le
  rw [date,e]
  linarith [legal.1 a ha]

/-- Remove only completed roots. Other active events stay in the cut. -/
def recut (S : Finset (Addr n)) (A : Set (Addr n)) :=
  S.filter (fun y => y ∉ Roots S ∨ y ∉ A)

theorem recut_convex (cut : ConvexCut S) (A : Set (Addr n)) : ConvexCut (recut S A) := by
  intro v hv w hw y vy yw
  obtain ⟨vs,rest⟩ := Finset.mem_filter.mp hv
  have ys := cut v vs w (Finset.mem_filter.mp hw).1 y vy yw
  refine Finset.mem_filter.mpr ⟨ys,?_⟩
  rcases vy.eq_or_lt with eq|lt
  · exact eq ▸ rest
  · exact .inl (fun root => root.2 v vs lt)

def nextCut (S : Finset (Addr n)) := recut S Set.univ

theorem in_next : a ∈ nextCut S ↔ a ∈ S ∧ a ∉ Roots S := by
  simp [nextCut,recut]

def advance (S : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) :=
  date S u x - date (nextCut S) u x

theorem advance_eq :
    advance S u x = firstHeight (nextCut S) u x - firstHeight S u x := by
  unfold advance date
  ring

/-- The least-height event remaining in the receiver's past is itself
an immediate successor of an old root. -/
theorem boundary_witness (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) :
    ∃ a ∈ Roots S, ∃ j : Fin n, a + Pi.single j 1 ∈ S ∧
      a + Pi.single j 1 ≤ x ∧ firstHeight (nextCut S) u x = observedLength u a + u j := by
  obtain ⟨y,hy,le,e⟩ := first_root pos hx
  obtain ⟨ym,old⟩ := in_next.mp hy.1
  obtain ⟨a,ha,lt⟩ : ∃ a ∈ S, a < y := by
    by_contra! no
    exact old ⟨ym,no⟩
  have minimal : ∀ z ∈ S, z < y → z ∈ Roots S := by
    intro z hz zy
    by_contra bad
    exact hy.2 z (in_next.mpr ⟨hz,bad⟩) zy
  obtain ⟨z,edge,zy⟩ := first_step lt
  have az := edge_lt edge
  have hz := cut a ha y ym z az.le zy
  have eq : z = y := zy.eq_or_lt.resolve_right (fun h => (minimal z hz h).2 a ha az)
  obtain ⟨j,step⟩ := edge
  have same : y = a + Pi.single j 1 := eq.symm.trans step
  exact ⟨a,minimal a ha lt,j,same ▸ ym,same ▸ le,by rw [e,same,weight_step]⟩

/-- The local one-step formula is exact, even when the minimizing
edge begins at a different root from the old minimizing root. -/
theorem boundary_min (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) :
    IsLeast {h : ℝ | ∃ a ∈ Roots S, ∃ j : Fin n, a + Pi.single j 1 ∈ S ∧
        a + Pi.single j 1 ≤ x ∧ h = observedLength u a + u j - firstHeight S u x}
      (advance S u x) := by
  obtain ⟨a,ha,j,m,le,e⟩ := boundary_witness cut pos hx
  rw [advance_eq]
  refine ⟨⟨a,ha,j,m,le,by rw [e]⟩,?_⟩
  rintro _ ⟨v,hv,k,mk,small,rfl⟩
  have up : v < v + Pi.single k 1 := edge_lt ⟨k,rfl⟩
  have mem := in_next.mpr ⟨mk,fun h => h.2 v hv.1 up⟩
  have cost := first_le (u := u) mem small
  rw [weight_step] at cost
  linarith only [cost]

theorem between_edges (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) :
    ∃ j k : Fin n, u j ≤ advance S u x ∧ advance S u x ≤ u k := by
  obtain ⟨a,ha,j,_,le,e⟩ := boundary_witness cut pos hx
  obtain ⟨xs,xn⟩ := in_next.mp hx
  obtain ⟨r,hr,rx,first⟩ := first_root pos xs
  obtain ⟨v,edge,vx⟩ := first_step (rx.lt_of_ne (fun eq => xn (eq ▸ hr)))
  have rv := edge_lt edge
  have vm := cut r hr.1 x xs v rv.le vx
  obtain ⟨k,rfl⟩ := edge
  refine ⟨j,k,?_,?_⟩
  · have ar := (edge_lt (show Edge a (a+Pi.single j 1) from ⟨j,rfl⟩)).le.trans le
    rw [advance_eq,e]
    linarith only [first_le (u := u) ha.1 ar]
  · apply (boundary_min cut pos hx).2
    exact ⟨r,hr,k,vm,vx,by rw [first]; ring⟩

/-- For an arbitrary mask the all-completed deadline is met iff
the mask includes every root below the newly exposed height. -/
theorem recut_gate (A : Set (Addr n)) (hx : x ∈ nextCut S) :
    date (recut S A) u x ≤ date (nextCut S) u x ↔
    ∀ a ∈ Roots S, a ≤ x → observedLength u a < firstHeight (nextCut S) u x → a ∈ A := by
  unfold date
  rw [sub_le_sub_iff_left]
  constructor
  · intro le a ha ax h
    by_contra no
    have mem : a ∈ recut S A := Finset.mem_filter.mpr ⟨ha.1,.inr no⟩
    exact h.not_ge (le.trans (first_le mem ax))
  · intro all
    have mx : x ∈ recut S A :=
      Finset.mem_filter.mpr ⟨(in_next.mp hx).1,.inl (in_next.mp hx).2⟩
    obtain ⟨y,m,le,e⟩ := first_attained _ u mx
    rw [e]
    obtain ⟨ys,keep⟩ := Finset.mem_filter.mp m
    by_cases root : y ∈ Roots S
    · exact le_of_not_gt (fun lt => keep.resolve_left (not_not.mpr root) (all y root le lt))
    · exact first_le (in_next.mpr ⟨ys,root⟩) le

/-- A constant advance by the shortest edge never predicts a necessary
source which the actual recut loses. -/
theorem fixed_subset (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) {δ : ℝ} (small : ∀ j, δ ≤ u j)
    (early : observedLength u a - firstHeight S u x < δ) :
    observedLength u a < firstHeight (nextCut S) u x := by
  obtain ⟨j,_,lo,_⟩ := between_edges cut pos hx
  rw [advance_eq] at lo
  linarith [small j]

/-- At a positive completion date some incoming dependency is tight.
Together with legality this says to fire as soon as all inputs arrive. -/
def NoIdle (S : Finset (Addr n)) (u : Fin n → ℝ) (T : Addr n → ℝ) :=
  ∀ x ∈ S, 0 < T x → ∃ y ∈ S, ∃ j : Fin n, x = y + Pi.single j 1 ∧ T x = T y + u j

theorem last_step (ab : a < b) : ∃ y, a ≤ y ∧ Edge y b := by
  obtain ⟨j,lt⟩ : ∃ j, a j < b j := by
    by_contra! ge
    exact ab.not_ge ge
  refine ⟨b - Pi.single j 1,?_,j,(sub_add_cancel _ _).symm⟩
  intro i
  by_cases h : i = j
  · subst i; simp; omega
  · simpa [Pi.single_apply,h,Ne.symm h] using ab.le i

theorem date_no_idle (cut : ConvexCut S) (u : Fin n → ℝ) :
    NoIdle S u (date S u) := by
  intro y hy pos
  obtain ⟨r,hr,ry,e⟩ := first_attained S u hy
  have ne : r ≠ y := by
    intro eq
    rw [eq] at e
    simp [date,e] at pos
  obtain ⟨v,rv,edge⟩ := last_step (ry.lt_of_ne ne)
  have vy := edge_lt edge
  have mem := cut r hr y hy v rv vy.le
  obtain ⟨j,eq⟩ := edge
  refine ⟨v,mem,j,eq,?_⟩
  have ub := first_le (u := u) hr rv
  have tight := (date_legal S u).2 v mem j (eq ▸ hy)
  rw [← eq] at tight
  apply le_antisymm _ tight
  have step : observedLength u y = observedLength u v + u j := by rw [eq,weight_step]
  unfold date
  linarith only [step,ub,e]

/-- Uniqueness on the active cut. Values outside the cut are irrelevant. -/
theorem no_idle_unique (cut : ConvexCut S) {T : Addr n → ℝ}
    (legal : Legal S u T) (tight : NoIdle S u T) (hx : x ∈ S) :
    T x = date S u x := by
  let bad := S.filter (fun y => date S u y < T y)
  by_contra ne
  have mem : x ∈ bad :=
    Finset.mem_filter.mpr ⟨hx,(date_least cut legal hx).lt_of_ne (Ne.symm ne)⟩
  obtain ⟨y,hy,minimum⟩ := Finset.exists_min_image bad CausalSectors.grade ⟨x,mem⟩
  obtain ⟨ys,less⟩ := Finset.mem_filter.mp hy
  obtain ⟨v,vs,j,eq,h⟩ := tight y ys (((date_legal S u).1 y ys).trans_lt less)
  have le := (date_legal S u).2 v vs j (eq ▸ ys)
  rw [← eq] at le
  have vb : v ∈ bad := Finset.mem_filter.mpr ⟨vs,by linarith only [le,h,less]⟩
  have cmp := minimum v vb
  rw [eq] at cmp
  have add : CausalSectors.grade (v + Pi.single j 1) = CausalSectors.grade v + 1 := by
    simp [CausalSectors.grade,Pi.single_apply,Finset.sum_add_distrib]
  omega

/-- The two clocks can be computed locally and compared without
specifying any intervention duration. -/
theorem local_advance (cut : ConvexCut S) {T U : Addr n → ℝ}
    (legal : Legal S u T) (tight : NoIdle S u T)
    (newLegal : Legal (nextCut S) u U) (newTight : NoIdle (nextCut S) u U)
    (hx : x ∈ nextCut S) : T x - U x = advance S u x := by
  rw [no_idle_unique cut legal tight (in_next.mp hx).1,
    no_idle_unique (recut_convex cut Set.univ) newLegal newTight hx]
  rfl

/-- In an irreducible Pisot chart, a measured advance equal to an
elementary duration detects the direction between the two minimizing sites.
This criterion does not depend on a numerical tolerance. -/
theorem elementary_iff {σ : PisotSpec.Subst n} {β : ℝ} (det : σ.mat.det ≠ 0)
    (p : PisotSpec.IsPisotPoly σ.mat.charpoly β) (cost : σ.LengthVec β u)
    (old : firstHeight S u x = observedLength u a)
    (new : firstHeight (nextCut S) u x = observedLength u b)
    (j : Fin n) :
    advance S u x = u j ↔ b = a + Pi.single j 1 := by
  rw [advance_eq,old,new]
  constructor
  · intro eq
    apply RefinementClock.time_injective det p cost
    rw [weight_step]
    linarith
  · intro eq
    rw [eq,weight_step]; ring

end
end Foundations.Substitutions.Evolution.BoundaryClock
