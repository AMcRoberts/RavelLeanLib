import Foundations.Substitutions.Evolution.HingeTransit

/-! The activity integral of a normal three-cube and the independent
earliest-origin forecast of a previously controlling link. -/
namespace Foundations.Substitutions.Evolution.HingeActivity
open CausalSectors BoundaryClock PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {u : Fin n → ℝ} {S : Finset (Addr n)}

/-- a,b,c are the three sorted singleton dates. d,e,f are the three
sorted double dates. At c<d there is a six-wedge interval. -/
def activity (o a b c d e f z : ℝ) :=
  (a-o) + (min c d-b) + 4*max 0 (d-c) + (e-max c d) + (z-f)

theorem partition (o a b c d e f z : ℝ) :
    activity o a b c d e f z =
      (a-o)+(d-b)+(e-c)+(z-f)+2*max 0 (d-c) := by
  unfold activity
  rcases le_total c d with h|h
  · rw [min_eq_left h,max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    ring

theorem floor_bound {o a b c d e f z m : ℝ}
    (ha : o+m ≤ a) (hd : b+m ≤ d) (he : c+m ≤ e) (hz : f+m ≤ z) :
    4*m ≤ activity o a b c d e f z := by
  rw [partition]
  linarith [le_max_left (0:ℝ) (d-c)]

theorem shift_invariant (o a b c d e f z t : ℝ) :
    activity (o+t) (a+t) (b+t) (c+t) (d+t) (e+t) (f+t) (z+t) =
    activity o a b c d e f z := by
  rw [partition,partition,add_sub_add_right_eq_sub d c]
  ring

/-- A lower bound from one witnessed opening, with equality if that
opening and the receiver have the same first height. -/
theorem opening_bound (cut : ConvexCut S) {x y : Addr n} (hx : x ∈ S) (hy : y ∈ S)
    (xy : x ≤ y) :
    date S u x + (observedLength u y - observedLength u x) ≤ date S u y ∧
    (date S u x + (observedLength u y - observedLength u x) = date S u y ↔
       firstHeight S u x = firstHeight S u y) := by
  refine ⟨propagate cut (date_legal S u) hx hy xy,?_⟩
  unfold date
  constructor <;> intro h <;> linarith

/-- All the earliest seeds have zero date. The receiver's date is
the maximum translated time of those seeds in its past. -/
theorem source_reconstruction (pos : ∀ i, 0 < u i) {y : Addr n} (hy : y ∈ S) :
    IsGreatest {r : ℝ | ∃ x ∈ Roots S, x ≤ y ∧
      r = observedLength u y - observedLength u x} (date S u y) := by
  obtain ⟨x,hx,le,e⟩ := first_root pos hy
  constructor
  · exact ⟨x,hx,le,by rw [date,e]⟩
  · rintro _ ⟨v,hv,vy,rfl⟩
    exact sub_le_sub_left (first_le hv.1 vy) _

theorem root_iff {x : Addr n} (pos : ∀ i, 0 < u i) (hx : x ∈ S) :
    date S u x = 0 ↔ x ∈ Roots S := by
  constructor
  · intro e
    refine ⟨hx,fun v hv lt => ?_⟩
    have h := first_le (u:=u) hv lt.le
    have t := height_strict pos lt
    unfold date at e
    linarith
  · intro h
    obtain ⟨v,hv,le,e⟩ := first_attained S u hx
    have eq := le.eq_or_lt.resolve_right (h.2 v hv)
    rw [date,e,eq,sub_self]

theorem lead_forecast (u v w z : ℝ) :
    (z-w)-(v-u) = (u-w)-(v-z) := by ring
end
end Foundations.Substitutions.Evolution.HingeActivity
