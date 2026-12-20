import Foundations.Substitutions.Evolution.CarrierFeedback

/-! Route continuity on a moving cut. Arbitrary nonempty ordered blocks
may be read, with the direction chosen separately at every site. -/
namespace Foundations.Substitutions.Evolution.RouteContinuity
open CausalSectors BoundaryClock CarrierEntry CarrierContact CarrierFeedback AncestryMemory
open PisotSpec PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ}
  {x y p q : Addr n} {σ : Subst n} {β : ℝ}

/-- All sites between the winning root and its target have the
same origin, independent of which path visits them. -/
theorem corridor (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hy : y ∈ S) (hx : x ∈ S)
    (rx : origin S u y ≤ x) (xy : x ≤ y) :
    origin S u x = origin S u y := by
  obtain ⟨m,_,e⟩ := origin_spec u hy
  apply RefinementClock.time_injective det pol cost
  rw [← (origin_spec u hx).2.2]
  exact first_on_interval m hx rx xy e

/-- A strict switch cannot occur on an edge in this corridor. -/
theorem off_route (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hy : y ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (qy : q ≤ y) (i : Fin n) (step : q = p + Pi.single i 1)
    (wait : date S u p + u i < date S u q) : ¬ origin S u y ≤ p := by
  intro reach
  have e := (edge_lt (show Edge p q from ⟨i,step⟩)).le
  exact (switches det pol cost hp hq i step).mpr wait
    ((corridor det pol cost hy hp reach (e.trans qy)).trans
      (corridor det pol cost hy hq (reach.trans e) qy).symm)

/-- A route may cross any intermediate subcut, including a cut
between simultaneous, independent flips. -/
theorem crossing_edge (D : Addr n → Prop)
    (path : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Edge a b) x y)
    (start : D x) (finish : ¬D y) :
    ∃ a ∈ S, ∃ b ∈ S, Edge a b ∧ x ≤ a ∧ b ≤ y ∧ D a ∧ ¬D b := by
  induction path with
  | refl => contradiction
  | @tail b c path edge ih =>
    obtain ⟨hb,hc,e⟩ := edge
    by_cases db : D b
    · have xb : x ≤ b := by
        clear ih hb e db
        induction path with
        | refl => exact le_rfl
        | tail _ h h0 => exact h0.trans (edge_lt h.2.2).le
      exact ⟨b,hb,c,hc,e,xb,le_rfl,db,finish⟩
    · obtain ⟨v,hv,w,hw,ev,l,r,m,nw⟩ := ih db
      exact ⟨v,hv,w,hw,ev,l,r.trans (edge_lt e).le,m,nw⟩

theorem front_survives (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cut : ConvexCut S) (hy : y ∈ S)
    (D : Addr n → Prop) (begun : D (origin S u y)) (live : ¬ D y) :
    ∃ a ∈ S, ∃ b ∈ S, Edge a b ∧ D a ∧ ¬D b ∧
      origin S u a = origin S u y ∧ origin S u b = origin S u y ∧
      deadline S u a y = date S u y := by
  obtain ⟨m,le,_⟩ := origin_spec u hy
  obtain ⟨a,ha,b,hb,e,l,r,da,db⟩ := crossing_edge D (native_path cut m hy le) begun live
  have ab := (edge_lt e).le
  have same := corridor det pol cost hy ha l (ab.trans r)
  exact ⟨a,ha,b,hb,e,da,db,same,corridor det pol cost hy hb (l.trans ab) r,
    (winning_origin det pol cost hy a).mpr same⟩

/-- A known exterior and one oriented crossing bit per interior site
recover the entire completed ideal. No native edge need be observed. -/
def readBit (D : Addr n → Prop) (prev : Addr n → Addr n) (a : Addr n) : Prop :=
  D (prev a) ∧ ¬D a

theorem reconstruct (prev : Addr n → Addr n) (back : ∀ a ∈ S, prev a < a)
    (D E : Addr n → Prop) (outside : ∀ a, a ∉ S → (D a ↔ E a))
    (ld : ∀ a ∈ S, D a → D (prev a)) (le : ∀ a ∈ S, E a → E (prev a))
    (same : ∀ a ∈ S, readBit D prev a ↔ readBit E prev a) :
    ∀ a, D a ↔ E a := by
  classical
  let bad := S.filter (fun a => ¬(D a ↔ E a))
  intro a
  by_contra diff
  have ha : a ∈ S := by by_contra h; exact diff (outside a h)
  obtain ⟨v,hv,minimal⟩ := bad.exists_min_image CausalSectors.grade
    ⟨a,Finset.mem_filter.mpr ⟨ha,diff⟩⟩
  obtain ⟨mem,ne⟩ := Finset.mem_filter.mp hv
  have prior : D (prev v) ↔ E (prev v) := by
    by_contra wrong
    have pm : prev v ∈ S := by by_contra h; exact wrong (outside _ h)
    have lower := minimal (prev v) (Finset.mem_filter.mpr ⟨pm,wrong⟩)
    obtain ⟨w,⟨j,eq⟩,wv⟩ := first_step (back v mem)
    have small : CausalSectors.grade w ≤ CausalSectors.grade v :=
      Finset.sum_le_sum (fun i _ => wv i)
    have step : CausalSectors.grade w = CausalSectors.grade (prev v) + 1 := by
      rw [eq]; simp [CausalSectors.grade,Pi.single_apply,Finset.sum_add_distrib]
    omega
  have bit := same v mem
  unfold readBit at bit
  exact ne (by have := ld v mem; have := le v mem; tauto)

theorem ordered_back (w : Addr n → List (Fin n)) (nonempty : ∀ a ∈ S, w a ≠ []) :
    ∀ a ∈ S, a - counts (w a) < a := by
  intro a ha
  exact forward (fun _ => Set.univ) (.inr ⟨w a,Set.mem_univ _,nonempty a ha,
    (sub_add_cancel a _).symm⟩)


/-- Once an active prefix projects the true winner, every subsequent
producer of the same unfinished face still projects that winner. -/
theorem stays_winning (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hp : p ∈ S) (hq : q ∈ S) (hy : y ∈ S)
    (pq : p ≤ q) (qy : q ≤ y) (hit : deadline S u p y = date S u y) :
    deadline S u q y = date S u y := by
  have same := (winning_origin det pol cost hy p).mp hit
  have rp := (origin_spec u hp).2.1
  rw [same] at rp
  exact (winning_origin det pol cost hy q).mpr
    (corridor det pol cost hy hq (rp.trans pq) qy)

/-- A winning projection exists on a word precisely when its head can
finish on a winning native axis. This includes all longer prefixes. -/
theorem prefix_iff (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cut : ConvexCut S) (hy : y ∈ S)
    (j : Fin n) (tail : List (Fin n)) :
    (∃ l r, tail = l ++ r ∧ ∃ a ∈ S, y = a + counts (j::l) ∧
      deadline S u a y = date S u y) ↔ origin S u y j < y j := by
  constructor
  · rintro ⟨l,r,_,a,ha,e,hit⟩
    have same := (winning_origin det pol cost hy a).mp hit
    have lo := (origin_spec u ha).2.1 j
    rw [same] at lo
    have lt : a j < y j := by rw [e]; simp [counts]
    exact lo.trans_lt lt
  · intro h
    let a := y - Pi.single j (1:ℤ)
    have edge : y = a + Pi.single j 1 := (sub_add_cancel _ _).symm
    have ra : origin S u y ≤ a := by
      intro i
      by_cases e : i = j
      · rw [e]; simp [a]; omega
      · simpa [a,e] using (origin_spec u hy).2.1 i
    have ay := (edge_lt (show Edge a y from ⟨j,edge⟩)).le
    have ha := cut _ (origin_spec u hy).1 y hy a ra ay
    have single : counts [j] = Pi.single j 1 := by
      funext i
      by_cases g : i = j
      · subst i; simp [counts]
      · simp [counts,g,Ne.symm g]
    exact ⟨[],tail,rfl,a,ha,by rw [single]; exact edge,
      (winning_origin det pol cost hy a).mpr (corridor det pol cost hy ha ra ay)⟩
end
end Foundations.Substitutions.Evolution.RouteContinuity
