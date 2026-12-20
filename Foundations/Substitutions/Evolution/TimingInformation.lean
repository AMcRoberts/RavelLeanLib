import Foundations.Substitutions.Evolution.BoundaryPulse

/-! # Information available at a dependency edge

The input arrives at the source date plus the travel time. Its wait is
the time until the receiver fires. Only comparisons of preparations
sharing a fixed cut, clock and edge are made here.
-/
namespace Foundations.Substitutions.Evolution.TimingInformation

open CausalSectors BoundaryClock BoundaryPulse PisotSpec.NonunitReturnSeparation
noncomputable section
open scoped Classical
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ}
  {x y : Addr n} {A B : Set (Addr n)}

def lag (S : Finset (Addr n)) (u : Fin n → ℝ) (A : Set (Addr n)) (x : Addr n) :=
  date (recut S A) u x - date (nextCut S) u x

def wait (S : Finset (Addr n)) (u : Fin n → ℝ) (A : Set (Addr n)) (x y : Addr n) :=
  date (recut S A) u y - (date (recut S A) u x +
    (observedLength u y - observedLength u x))

theorem retained (hx : x ∈ nextCut S) (A : Set (Addr n)) : x ∈ recut S A :=
  Finset.mem_filter.mpr ⟨(in_next.mp hx).1,Or.inl (in_next.mp hx).2⟩

theorem lag_nonneg (hx : x ∈ nextCut S) : 0 ≤ lag S u A x := by
  apply sub_nonneg.mpr
  exact ((deadline A hx _).mp (le_refl (date (recut S A) u x))).1

theorem wait_nonneg (cut : ConvexCut S) (hx : x ∈ nextCut S) (hy : y ∈ nextCut S)
    (xy : x ≤ y) : 0 ≤ wait S u A x y :=
  sub_nonneg.mpr (propagate (recut_convex cut A) (date_legal _ _)
    (retained hx A) (retained hy A) xy)

/-- No additional uncompleted root enters the past between x and y.
For a family of interventions this holds throughout the common future
of the controlled sources, with the other roots completed. -/
def noNew (S : Finset (Addr n)) (A : Set (Addr n)) (x y : Addr n) : Prop :=
  ∀ r ∈ Roots S, r ≤ y → r ∉ A → r ≤ x

theorem max_rule (cut : ConvexCut S) (hx : x ∈ nextCut S) (hy : y ∈ nextCut S)
    (xy : x ≤ y) (fixed : noNew S A x y) :
    date (recut S A) u y = max (date (nextCut S) u y)
      (date (recut S A) u x + (observedLength u y - observedLength u x)) := by
  apply le_antisymm
  · apply (deadline _ hy _).mpr
    refine ⟨le_max_left _ _,?_⟩
    intro r hr ry late
    by_contra absent
    have rx := fixed r hr ry absent
    have old := ((deadline A hx _).mp (le_refl (date (recut S A) u x))).2 r hr rx
    have bound := le_of_not_gt (mt old absent)
    have lower := le_max_right (date (nextCut S) u y) (date (recut S A) u x + (observedLength u y - observedLength u x))
    linarith only [lower,late,bound]
  · exact max_le (sub_nonneg.mp (lag_nonneg hy)) (sub_nonneg.mp (wait_nonneg cut hx hy xy))

/-- A fixed downstream delay clips all the preparations at exactly
the same threshold. The amount clipped is the change in waiting time. -/
theorem split (cut : ConvexCut S) (hx : x ∈ nextCut S) (hy : y ∈ nextCut S)
    (xy : x ≤ y) (fixed : noNew S A x y) :
    let d := wait S u Set.univ x y
    lag S u A y = max 0 (lag S u A x - d) ∧
    d - wait S u A x y = min (lag S u A x) d := by
  have eq := max_rule (u := u) cut hx hy xy fixed
  unfold wait lag
  change _ = max 0 (_ - (date (nextCut S) u y - (date (nextCut S) u x + _))) ∧
    date (nextCut S) u y - (date (nextCut S) u x + _) - _ = _
  change date (recut S A) u y = max _ _ at eq
  unfold nextCut at *
  rcases le_total (date (recut S Set.univ) u y)
      (date (recut S A) u x + (observedLength u y - observedLength u x)) with lo|hi
  · rw [max_eq_right lo] at eq
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left hi] at eq
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    constructor <;> linarith

/-- For fixed inputs, coalesced dates cannot be distinguished by another
date later in the same future. -/
theorem coalescence (cut : ConvexCut S) (hx : x ∈ nextCut S) (hy : y ∈ nextCut S)
    (xy : x ≤ y) (fa : noNew S A x y) (fb : noNew S B x y)
    (eq : date (recut S A) u x = date (recut S B) u x) :
    date (recut S A) u y = date (recut S B) u y := by
  rw [max_rule cut hx hy xy fa,max_rule cut hx hy xy fb,eq]

/-- The edge observable retains the upstream date exactly. This
identity requires no independence or no-new-input assumption. -/
theorem recover (S : Finset (Addr n)) (u : Fin n → ℝ) (A : Set (Addr n)) (x y : Addr n) :
    date (recut S A) u y - (observedLength u y - observedLength u x) - wait S u A x y =
      date (recut S A) u x := by
  unfold wait
  ring

theorem lost_distinction (eq : date (recut S A) u y = date (recut S B) u y) :
    wait S u A x y - wait S u B x y = date (recut S B) u x - date (recut S A) u x := by
  unfold wait
  rw [eq]
  ring

/-- A positive wait has a competing predecessor which arrives at the
receiver's completion time. -/
theorem competitor (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) (hy : y ∈ nextCut S) (edge : Edge x y)
    (h : 0 < wait S u A x y) :
    ∃ z ∈ recut S A, z ≠ x ∧ Edge z y ∧ wait S u A z y = 0 := by
  have px := (date_legal (recut S A) u).1 x (retained hx A)
  have lt := height_strict pos (edge_lt edge)
  unfold wait at h
  have py : 0 < date (recut S A) u y := by linarith only [h,px,lt]
  obtain ⟨z,m,j,e,exactTime⟩ :=
    date_no_idle (recut_convex cut A) u y (retained hy A) py
  have zero : wait S u A z y = 0 := by
    have step : observedLength u y = observedLength u z + u j := by rw [e,weight_step]
    unfold wait
    linarith only [step,exactTime]
  exact ⟨z,m,fun same => (ne_of_gt (show 0 < wait S u A x y from h)) (same ▸ zero),
    ⟨j,e⟩,zero⟩

/-- An internal face is produced by the first flip and consumed by the
second. Its presence on a cut is a binary observable. -/
def present (S : Finset (Addr n)) (u : Fin n → ℝ) (A : Set (Addr n))
    (x y : Addr n) (t : ℝ) : Prop :=
  date (recut S A) u x ≤ t ∧ t < date (recut S A) u y

theorem strict_edge (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) (hy : y ∈ nextCut S) (edge : Edge x y)
    (A : Set (Addr n)) :
    date (recut S A) u x < date (recut S A) u y := by
  have e := edge_lt edge
  have d := height_strict pos e
  have w := wait_nonneg (u := u) (A := A) cut hx hy e.le
  unfold wait at w
  linarith

/-- For equal output dates the distinguishing snapshots are precisely
the half-open interval between the two input dates. -/
theorem snapshot_iff (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) (hy : y ∈ nextCut S) (edge : Edge x y)
    (same : date (recut S A) u y = date (recut S B) u y)
    (t : ℝ) :
    (present S u A x y t ∧ ¬ present S u B x y t) ↔
      date (recut S A) u x ≤ t ∧ t < date (recut S B) u x := by
  have late := strict_edge cut pos hx hy edge B
  unfold present
  rw [same]
  exact ⟨fun h => ⟨h.1.1,lt_of_not_ge fun le => h.2 ⟨le,h.1.2⟩⟩,
    fun h => ⟨⟨h.1,h.2.trans late⟩,fun win => h.2.not_ge win.1⟩⟩

/-- A single edge observation is the difference of the two completion
indicators, so every linear combination of interventions transfers. -/
theorem face_identity (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (hx : x ∈ nextCut S) (hy : y ∈ nextCut S) (edge : Edge x y)
    (A : Set (Addr n)) (t : ℝ) :
    (if present S u A x y t then (1:ℤ) else 0) =
      (if date (recut S A) u x ≤ t then 1 else 0) -
      (if date (recut S A) u y ≤ t then 1 else 0) := by
  have lt := strict_edge cut pos hx hy edge A
  unfold present
  by_cases h : date (recut S A) u y ≤ t
  · simp [h,(lt.trans_le h).le,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem intervention_balance {ι : Type*} (choices : Finset ι)
    (weight : ι → ℤ) (mask : ι → Set (Addr n)) (cut : ConvexCut S)
    (pos : ∀ i, 0 < u i) (hx : x ∈ nextCut S) (hy : y ∈ nextCut S)
    (edge : Edge x y) (t : ℝ) :
    (∑ i ∈ choices, weight i * (if present S u (mask i) x y t then 1 else 0)) +
      (∑ i ∈ choices, weight i * (if date (recut S (mask i)) u y ≤ t then 1 else 0)) =
      ∑ i ∈ choices, weight i * (if date (recut S (mask i)) u x ≤ t then 1 else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [face_identity cut pos hx hy edge]
  ring

end
end Foundations.Substitutions.Evolution.TimingInformation
