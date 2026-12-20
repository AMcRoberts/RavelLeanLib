import Foundations.Substitutions.Evolution.LocalRefinement

/-! Clock feedback from arbitrary collections of live descendant paths.
The set of exposed paths may depend on the entire evolving state.
Native unit edges are retained. -/
namespace Foundations.Substitutions.Evolution.CarrierFeedback
open CausalSectors BoundaryClock CarrierEntry AncestryMemory
open PisotSpec PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ} {T : Addr n → ℝ}
  {x y : Addr n}

/-- Any local selection of nonempty expanded words, with a separate
selection at each target. -/
def enabled (W : Addr n → Set (List (Fin n))) (x y : Addr n) :=
  Edge x y ∨ ∃ w ∈ W y, w ≠ [] ∧ y = x + counts w

theorem forward (W : Addr n → Set (List (Fin n))) (e : enabled W x y) : x < y := by
  rcases e with h|⟨w,_,ne,rfl⟩
  · exact edge_lt h
  · obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil ne
    refine lt_of_le_not_ge (fun i => ?_) (fun h => ?_)
    · simp [counts]
    · have := h a
      simp [counts] at this
      omega

def respects (S : Finset (Addr n)) (u : Fin n → ℝ) (T : Addr n → ℝ)
    (W : Addr n → Set (List (Fin n))) :=
  (∀ y ∈ S, 0 ≤ T y) ∧
  ∀ x ∈ S, ∀ y ∈ S, enabled W x y →
    T x + (observedLength u y - observedLength u x) ≤ T y

def attained (S : Finset (Addr n)) (u : Fin n → ℝ) (T : Addr n → ℝ)
    (W : Addr n → Set (List (Fin n))) :=
  ∀ y ∈ S, 0 < T y → ∃ x ∈ S, enabled W x y ∧
    T x + (observedLength u y - observedLength u x) = T y

theorem respects_iff (cut : ConvexCut S) (W : Addr n → Set (List (Fin n))) :
    respects S u T W ↔ Legal S u T := by
  constructor
  · intro h
    refine ⟨h.1,fun x hx j hy => ?_⟩
    simpa [weight_step] using h.2 x hx _ hy (.inl ⟨j,rfl⟩)
  · intro h
    exact ⟨h.1,fun _ hx _ hy e => propagate cut h hx hy (forward W e).le⟩

/-- A tight added path necessarily has a tight last native edge. -/
theorem attained_iff (cut : ConvexCut S) (legal : Legal S u T)
    (W : Addr n → Set (List (Fin n))) :
    attained S u T W ↔ NoIdle S u T := by
  constructor
  · intro h y hy positive
    obtain ⟨a,ha,e,eq⟩ := h y hy positive
    obtain ⟨b,ab,⟨j,edge⟩⟩ := last_step (forward W e)
    have hb := cut a ha y hy b ab (edge_lt (show Edge b y from ⟨j,edge⟩)).le
    have left := propagate cut legal ha hb ab
    subst y
    have right := legal.2 b hb j hy
    rw [weight_step] at eq
    exact ⟨b,hb,j,rfl,by linarith⟩
  · intro h y hy positive
    obtain ⟨a,ha,j,rfl,eq⟩ := h y hy positive
    exact ⟨a,ha,.inl ⟨j,rfl⟩,by rw [weight_step,eq]; ring⟩

/-- Even feedback chosen from the candidate clock has exactly the
original no-idle dynamics. No finiteness restriction on depth. -/
theorem feedback_iff (cut : ConvexCut S)
    (select : (Addr n → ℝ) → Addr n → Set (List (Fin n))) :
    (respects S u T (select T) ∧ attained S u T (select T)) ↔
      Legal S u T ∧ NoIdle S u T := by
  rw [respects_iff cut]
  exact and_congr_right fun h => attained_iff cut h _

theorem clock_fixed (cut : ConvexCut S)
    (select : (Addr n → ℝ) → Addr n → Set (List (Fin n)))
    (law : respects S u T (select T) ∧ attained S u T (select T))
    (hy : y ∈ S) : T y = date S u y := by
  obtain ⟨h,g⟩ := (feedback_iff cut select).mp law
  exact no_idle_unique cut h g hy

/-- An updated port strictly passes the leader precisely when its wait
exceeds the old deficit. A final win requires zero remaining slack. -/
theorem relay {p : Addr n} (hp : p ∈ S) (hx : x ∈ S)
    (i : Fin n) (step : x = p + Pi.single i 1) (y : Addr n) (lead : ℝ) :
    (lead < deadline S u x y ∧ deadline S u x y = date S u y) ↔
      (lead - deadline S u p y < date S u x - (date S u p + u i) ∧
       date S u x + (observedLength u y - observedLength u x) = date S u y) := by
  have jump := jump_eq_wait (u:=u) hp hx i step y
  rw [← via_parent hx]
  constructor <;> rintro ⟨h,g⟩ <;> exact ⟨by linarith,g⟩

theorem winning_origin {σ : Subst n} {β : ℝ} (det : σ.mat.det ≠ 0)
    (pol : IsPisotPoly σ.mat.charpoly β) (cost : σ.LengthVec β u)
    (hy : y ∈ S) (x : Addr n) :
    deadline S u x y = date S u y ↔ origin S u x = origin S u y := by
  have eq : date S u y = observedLength u (y - origin S u y) := (history_date u hy).symm
  rw [eq,deadline,(RefinementClock.time_injective det pol cost).eq_iff,sub_right_inj]


/-- This applies even to a schedule-dependent choice of descendant
constraints. The runner's unchanged mark cannot set the firing time. -/
theorem displaced_signal (cut : ConvexCut S)
    (select : (Addr n → ℝ) → Addr n → Set (List (Fin n)))
    (law : respects S u T (select T) ∧ attained S u T (select T))
    (hx : x ∈ S) (hy : y ∈ S) (xy : x ≤ y) {second : ℝ}
    (behind : second < deadline S u x y) :
    second < T y := by
  rw [clock_fixed cut select law hy]
  rw [via_parent hx] at behind
  exact behind.trans_le (propagate cut (date_legal S u) hx hy xy)

/-- The winning incoming axes are exactly the nonzero coordinates of
the winning displacement, among internal ports. -/
theorem winning_axis {σ : Subst n} {β : ℝ} (det : σ.mat.det ≠ 0)
    (pol : IsPisotPoly σ.mat.charpoly β) (cost : σ.LengthVec β u)
    (hx : x ∈ S) (hy : y ∈ S) (j : Fin n) (step : y = x + Pi.single j 1) :
    date S u x + u j = date S u y ↔ origin S u y j < y j := by
  have os := origin_spec u hy
  have earlier := origin_spec u hx
  have xy := (edge_lt (show Edge x y from ⟨j,step⟩)).le
  have e : observedLength u y = observedLength u x + u j := by rw [step,weight_step]
  have up : y j = x j + 1 := by rw [step]; simp
  constructor
  · intro eq
    have same : origin S u x = origin S u y := by
      apply (winning_origin det pol cost hy x).mp
      rw [via_parent hx,e]
      linarith
    rw [← same,up]
    exact lt_of_le_of_lt (earlier.2.1 j) (by omega)
  · intro lt
    have ox : origin S u y ≤ x := by
      intro i
      by_cases h : i = j
      · rw [h]; rw [up] at lt; exact Int.le_of_lt_add_one lt
      · have t := os.2.1 i
        have ei : y i = x i := by rw [step]; simp [h]
        exact t.trans ei.le
    have v := first_le (u:=u) os.1 ox
    have w := first_le (u:=u) earlier.1 (earlier.2.1.trans xy)
    unfold date
    linarith [os.2.2,earlier.2.2]

/-- Even if edges are withdrawn, one surviving route from the original
winning root already excludes the unchanged runner-up. The relation may
be the realized graph of one particular history. -/
theorem route_floor {R : Addr n → Addr n → Prop}
    (law : ∀ a b, R a b → T a + (observedLength u b - observedLength u a) ≤ T b)
    (path : Relation.ReflTransGen R x y) :
    T x + (observedLength u y - observedLength u x) ≤ T y := by
  induction path with
  | refl => simp
  | tail _ edge ih =>
    have bound := law _ _ edge
    linarith

/-- A genuinely earlier firing requires loss of *every* path from the
old origin, even allowing a new set of routes for each execution. -/
theorem must_disconnect {R : Addr n → Addr n → Prop}
    (hy : y ∈ S) (nonneg : ∀ a ∈ S, 0 ≤ T a)
    (law : ∀ a b, R a b → T a + (observedLength u b - observedLength u a) ≤ T b)
    (early : T y < date S u y) :
    ¬ Relation.ReflTransGen R (origin S u y) y := by
  intro path
  have low := route_floor law path
  obtain ⟨m,_,e⟩ := origin_spec u hy
  rw [date,e] at early
  linarith [nonneg _ m]

/-- A local replacement at x is downstream of the winning arrival.
Its root still reaches every further native target y in the convex cut. -/
theorem native_path {x y : Addr n} (cut : ConvexCut S) (hx : x ∈ S) (hy : y ∈ S) (xy : x ≤ y) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Edge a b) x y := by
  by_cases h : x = y
  · subst y; exact .refl
  obtain ⟨b,e,le⟩ := first_step (lt_of_le_of_ne xy h)
  have hb := cut x hx y hy b (edge_lt e).le le
  exact .head ⟨hx,hb,e⟩ (native_path cut hb hy le)
termination_by (CausalSectors.grade y - CausalSectors.grade x).toNat
decreasing_by
  obtain ⟨j,rfl⟩ := e
  have step : CausalSectors.grade (x+Pi.single j 1) = CausalSectors.grade x + 1 := by
    simp [CausalSectors.grade,Pi.single_apply,Finset.sum_add_distrib]
  have small : CausalSectors.grade (x+Pi.single j 1) ≤ CausalSectors.grade y := Finset.sum_le_sum (fun i _ => le i)
  omega
end
end Foundations.Substitutions.Evolution.CarrierFeedback
