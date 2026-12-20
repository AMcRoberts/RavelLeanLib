import Foundations.Substitutions.Evolution.RetainedDelay
import Foundations.Substitutions.Evolution.MemoryCurvature

/-! Two controlling inputs in a convex chart force a preceding
commuting square. Their final history marks agree exactly. -/
namespace Foundations.Substitutions.Evolution.HingeTransit
open CausalSectors BoundaryClock AncestryMemory
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {σ : Subst n} {β : ℝ} {u : Fin n → ℝ} {S : Finset (Addr n)}

theorem diamond (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cut : ConvexCut S)
    (x : Addr n) (i j : Fin n) (ne : i ≠ j)
    (a : x + Pi.single i 1 ∈ S) (b : x + Pi.single j 1 ∈ S)
    (l : firstHeight S u (x + Pi.single i 1) = firstHeight S u (x + Pi.single j 1)) :
    x ∈ S ∧ date S u (x + Pi.single i 1) = date S u x + u i ∧
      date S u (x + Pi.single j 1) = date S u x + u j := by
  obtain ⟨r,rs,ra,er⟩ := first_attained S u a
  obtain ⟨t,ts,tb,et⟩ := first_attained S u b
  have eq : r = t := by
    apply RefinementClock.time_injective det p cost
    exact er.symm.trans (l.trans et)
  subst t
  have rx : r ≤ x := by
    intro k
    by_cases h : k = i
    · subst k
      simpa [Pi.single_apply, ne, Ne.symm ne] using tb i
    · simpa [Pi.single_apply,h,Ne.symm h] using ra k
  have xa := (edge_lt (show Edge x (x + Pi.single i 1) from ⟨i,rfl⟩)).le
  have xs := cut r rs _ a x rx xa
  have fx : firstHeight S u x = observedLength u r := by
    refine le_antisymm (first_le rs rx) ?_
    obtain ⟨w,ws,wx,ew⟩ := first_attained S u xs
    rw [ew,← er]
    exact first_le ws (wx.trans xa)
  refine ⟨xs,?_,?_⟩ <;> unfold date <;> rw [weight_step,fx] <;> linarith

theorem two_inputs (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cut : ConvexCut S)
    (x y a b : Addr n) (i j : Fin n) (ne : i ≠ j)
    (ea : a = x + Pi.single i 1) (eb : b = x + Pi.single j 1)
    (ya : y = a + Pi.single j 1) (yb : y = b + Pi.single i 1)
    (sa : a ∈ S) (sb : b ∈ S) (sy : y ∈ S)
    (ta : date S u y = date S u a + u j) (tb : date S u y = date S u b + u i) :
    x ∈ S ∧ date S u a = date S u x + u i ∧ date S u b = date S u x + u j ∧
    mark S u a j = mark S u b i ∧
    date S u x < max (date S u a) (date S u b) := by
  have h := (RetainedDelay.tight_height j ya ta).symm.trans
    (RetainedDelay.tight_height i yb tb)
  have same : mark S u a j = mark S u b i := by
    have g : history S u y = mark S u a j := by
      rw [ya] at sy ta ⊢
      exact propagate_mark det p cost j sa sy ta
    rw [yb] at sy tb g
    exact g.symm.trans (propagate_mark det p cost i sb sy tb)
  subst a
  subst b
  obtain ⟨hx,u1,u2⟩ := diamond det p cost cut x i j ne sa sb h
  exact ⟨hx,u1,u2,same,lt_max_of_lt_left (by linarith [cost.1 i])⟩


/-- At a closing normal cube the last of its three incoming faces
opens the positive cone. All three have positive travel times. -/
def opening (a b c : ℝ) := max a (max b c)

theorem positive_window {a b c u v w z : ℝ}
    (ha : a + u ≤ z) (hb : b + v ≤ z) (hc : c + w ≤ z)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    0 < min u (min v w) ∧ min u (min v w) ≤ z - opening a b c := by
  unfold opening
  constructor
  · exact lt_min hu (lt_min hv hw)
  · rw [le_sub_comm]
    apply max_le
    · linarith [min_le_left u (min v w)]
    · apply max_le
      · linarith [min_le_right u (min v w),min_le_left v w]
      · linarith [min_le_right u (min v w),min_le_right v w]

/-- Split and reunion on the two axes. Both parents have already
fired by opening, and at most one can fire exactly at opening. -/
theorem split_before_open {r a b c u v : ℝ}
    (ha : a = r+u) (hb : b = r+v) (hu : 0 < u) (ne : u ≠ v) :
    r < opening a b c ∧ a ≤ opening a b c ∧ b ≤ opening a b c ∧
    (a < opening a b c ∨ b < opening a b c) ∧ a+v = b+u := by
  have x : a ≤ opening a b c := le_max_left _ _
  have y : b ≤ opening a b c := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨by linarith,x,y,?_,by linarith⟩
  by_contra! bad
  exact ne (by linarith [bad.1,bad.2])

theorem window_change (oldStart newStart oldEnd newEnd : ℝ) :
    (newEnd-newStart) - (oldEnd-oldStart) =
    (oldStart-newStart) - (oldEnd-newEnd) := by ring

/-- For changes of firing dates the new slack is determined by the
old slack, the producer advance, and the receiver advance. -/
theorem now_tight (oldP oldQ newP newQ cost : ℝ) :
    newP + cost = newQ ↔
    (oldQ-oldP-cost) + (oldP-newP) = oldQ-newQ := by
  constructor <;> intro h <;> linarith


/-- Every intermediate point on an extremal box inherits the
same earliest height, so each ordering of the steps is extremal. -/
theorem box_date (cut : ConvexCut S) (x y : Addr n) (sx : x ∈ S) (sy : y ∈ S)
    (h : firstHeight S u x = firstHeight S u y)
    (z : Addr n) (lo : x ≤ z) (hi : z ≤ y) :
    z ∈ S ∧ date S u z = date S u x + observedLength u z - observedLength u x := by
  have sz := cut x sx y sy z lo hi
  obtain ⟨v,hv,vx,ev⟩ := first_attained S u sx
  obtain ⟨w,hw,wz,ew⟩ := first_attained S u sz
  have a := first_le (u:=u) hv (vx.trans lo)
  have b := first_le (u:=u) hw (wz.trans hi)
  refine ⟨sz,?_⟩
  unfold date
  linarith

/-- Reflection of event dates about the midpoint of the box. -/
theorem reflect_dates (cut : ConvexCut S) (x y : Addr n) (sx : x ∈ S) (sy : y ∈ S)
    (h : firstHeight S u x = firstHeight S u y)
    (z w : Addr n) (xz : x ≤ z) (zy : z ≤ y) (xw : x ≤ w) (wy : w ≤ y)
    (comp : z+w=x+y) : date S u z + date S u w = date S u x + date S u y := by
  have e : observedLength u z + observedLength u w = observedLength u x + observedLength u y := by
    have add (a b : Addr n) : observedLength u (a+b) =
        observedLength u a + observedLength u b := by
      simp [observedLength, mul_add, Finset.sum_add_distrib]
    rw [← add,comp,add]
  have a := (box_date cut x y sx sy h z xz zy).2
  have b := (box_date cut x y sx sy h w xw wy).2
  have c := (box_date cut x y sx sy h y (xz.trans zy) le_rfl).2
  linarith

open MemoryCurvature

theorem reflected_deficit (u : ℕ → ℤ) :
    contrast (fun i => 1 - u (7-i)) = contrast u := by
  norm_num [contrast]
  ring

theorem total_curvature (h a b c : ℝ) :
    contrast (fun i => h - (![0,a,b,a+b,c,a+c,b+c,a+b+c] : Fin 8 → ℝ) ⟨i%8, by omega⟩) = 0 := by
  norm_num [contrast]
  ring


/-- All active upper faces have a common earliest origin, even when
there is more than one way to reach each producer. -/
theorem corner_from_inputs (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cut : ConvexCut S) (x y : Addr n)
    (sy : y ∈ S) (xy : x ≤ y)
    (cover : ∀ i, ∃ z ∈ S, z i ≤ x i ∧ firstHeight S u z = firstHeight S u y) :
    x ∈ S ∧ firstHeight S u x = firstHeight S u y := by
  obtain ⟨r,hr,ry,er⟩ := first_attained S u sy
  have rx : r ≤ x := by
    intro i
    obtain ⟨z,hz,zi,ez⟩ := cover i
    obtain ⟨v,hv,vz,ev⟩ := first_attained S u hz
    have h : r = v := by
      apply RefinementClock.time_injective det p cost
      exact er.symm.trans (ez.symm.trans ev)
    rw [h]
    exact (vz i).trans zi
  have hx := cut r hr y sy x rx xy
  refine ⟨hx,le_antisymm ?_ ?_⟩
  · rw [er]
    exact first_le hr rx
  · obtain ⟨w,hw,wx,ew⟩ := first_attained S u hx
    rw [ew]
    exact first_le hw (wx.trans xy)


/-- In the reflected seven intervals, the two extreme wedges have
deficit 1 for time a each, the two five-wedge sectors have deficit -1
for min(a,c-b), and the possible six-wedge interval has deficit -2. -/
theorem exposure_identity (a b c : ℝ) :
    2*a - 2*min a (c-b) - 2*max 0 (a+b-c) = 0 ∧
    2*a + 2*min a (c-b) + 4*max 0 (a+b-c) = 4*a + 2*max 0 (a+b-c) := by
  rcases le_total a (c-b) with e|e
  · rw [min_eq_left e,max_eq_left (by linarith : a+b-c ≤ 0)]
    constructor <;> ring
  · rw [min_eq_right e,max_eq_right (by linarith : 0 ≤ a+b-c)]
    constructor <;> ring

end
end Foundations.Substitutions.Evolution.HingeTransit
