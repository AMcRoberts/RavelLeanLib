import Foundations.Substitutions.Evolution.InternalObserver
import Foundations.Substitutions.Evolution.HingeTransit

/-! Single-history fronts on an oriented two-dimensional section.
The vector carried by an edge is the difference between the arriving
and the outgoing origin. Its height is a directly measurable wait. -/
namespace Foundations.Substitutions.Evolution.CarrierTracks
open CausalSectors BoundaryClock AncestryMemory InternalObserver
open PisotSpec PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ}
  {x a b c : Addr n} {σ : Subst n} {β : ℝ}

def charge (S : Finset (Addr n)) (u : Fin n → ℝ) (x y : Addr n) :=
  origin S u x - origin S u y

theorem reading (hx : x ∈ S) (ha : a ∈ S) (i : Fin n)
    (e : a = x + Pi.single i 1) :
    observedLength u (charge S u x a) = date S u a - date S u x - u i ∧
    0 ≤ observedLength u (charge S u x a) := by
  rw [charge,← read_duration hx ha i e]
  subst a
  exact ⟨rfl,by linarith [(date_legal S u).2 x hx i ha]⟩

/-- Opposite orientations have opposite sign. This equality survives
any additive projection, including finite-place quotients. -/
theorem balance (S : Finset (Addr n)) (u : Fin n → ℝ) (x a b c : Addr n) :
    charge S u x a - charge S u x b = charge S u b c - charge S u a c := by
  unfold charge
  abel

theorem projected {G : Type*} [AddCommGroup G] (f : Addr n →+ G)
    (S : Finset (Addr n)) (u : Fin n → ℝ) (x a b c : Addr n) :
    f (charge S u x a) - f (charge S u x b) =
      f (charge S u b c) - f (charge S u a c) := by
  rw [← map_sub,← map_sub,balance]

/-- A single undisturbed passage keeps both endpoints' identities.
The occupied interval translates as a whole by the transverse duration. -/
theorem travel (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u)
    (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (j : Fin n) (xb : b = x + Pi.single j 1) (ac : c = a + Pi.single j 1)
    (l : charge S u x b = 0) (r : charge S u a c = 0) :
    charge S u x a = charge S u b c ∧
    ∀ t, CarrierEntry.crossing (date S u) x a t ↔
      CarrierEntry.crossing (date S u) b c (t + u j) := by
  have eq := balance S u x a b c
  rw [l,r,sub_zero,sub_zero] at eq
  have f := (branch det pol cost hx hb j xb).mp (sub_eq_zero.mp l).symm
  have g := (branch det pol cost ha hc j ac).mp (sub_eq_zero.mp r).symm
  exact ⟨eq,fun t => by simp [CarrierEntry.crossing,f,g]⟩

/-- Split the outgoing waits into the signed incoming difference and
the additional delay paid by both. -/
theorem scattering (I J K L : ℝ) (flow : I-J=K-L) :
    K = max 0 (I-J) + min K L ∧ L = max 0 (J-I) + min K L := by
  rcases le_total K L with h|h
  · rw [min_eq_left h,max_eq_left (show I-J ≤ 0 by linarith),
      max_eq_right (show 0 ≤ J-I by linarith)]
    constructor <;> linarith
  · rw [min_eq_right h,max_eq_right (show 0 ≤ I-J by linarith),
      max_eq_left (show J-I ≤ 0 by linarith)]
    constructor <;> linarith

/-- A positive shared excess is supplied by an actual third direction. -/
theorem transverse (cut : ConvexCut S) (pos : ∀ i, 0 < u i)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (i j : Fin n) (bc : c = b + Pi.single i 1) (ac : c = a + Pi.single j 1)
    (excess : 0 < min (observedLength u (charge S u b c))
      (observedLength u (charge S u a c))) :
    ∃ p ∈ S, ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ c = p + Pi.single k 1 ∧
      date S u c = date S u p + u k := by
  rw [(reading hb hc i bc).1,(reading ha hc j ac).1,lt_min_iff] at excess
  have cp : 0 < date S u c := by linarith [(date_legal S u).1 b hb,pos i]
  obtain ⟨p,hp,k,e,t⟩ := date_no_idle cut u c hc cp
  refine ⟨p,hp,k,?_,?_,e,t⟩
  · intro h; subst k
    have eq : p = b := add_right_cancel (e.symm.trans bc)
    rw [eq] at t
    linarith
  · intro h; subst k
    have eq : p = a := add_right_cancel (e.symm.trans ac)
    rw [eq] at t
    linarith

/-- Two nonzero inputs cannot cancel exactly in the full chart. -/
theorem no_annihilation (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cut : ConvexCut S)
    (x c : Addr n) (i j : Fin n) (ne : i ≠ j)
    (ha : x + Pi.single i 1 ∈ S) (hb : x + Pi.single j 1 ∈ S)
    (incoming : charge S u x (x + Pi.single i 1) ≠ 0) :
    charge S u (x + Pi.single j 1) c - charge S u (x + Pi.single i 1) c ≠ 0 := by
  intro eq
  rw [charge,charge,sub_eq_zero,sub_left_inj] at eq
  have h : firstHeight S u (x + Pi.single i 1) = firstHeight S u (x + Pi.single j 1) := by
    rw [(origin_spec u ha).2.2,(origin_spec u hb).2.2,eq]
  obtain ⟨hx,t,_⟩ := HingeTransit.diamond det pol cost cut x i j ne ha hb h
  exact incoming (sub_eq_zero.mpr ((branch det pol cost hx ha i rfl).mpr t).symm)

/-- A finite experimental window. Completed cells are the complement of
the upward cones from the chosen seeds within the window. -/
def region (box roots : Finset (Addr n)) : Finset (Addr n) := by
  classical
  exact box.filter fun z => ∃ r ∈ roots, r ≤ z

theorem region_convex {box : Finset (Addr n)} (cv : ConvexCut box)
    (roots : Finset (Addr n)) : ConvexCut (region box roots) := by
  classical
  intro v hv w hw z vz zw
  obtain ⟨vm,r,m,rv⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨cv v vm w (Finset.mem_filter.mp hw).1 z vz zw,r,m,rv.trans vz⟩

/-- At a common future the earliest root height wins, derived using
the actual boundary clock over this preparation. -/
theorem cone_date {box roots : Finset (Addr n)} (pos : ∀ i, 0 < u i)
    (sub : roots ⊆ box) (hc : c ∈ box) (r : Addr n) (m : r ∈ roots) (rc : r ≤ c)
    (low : ∀ v ∈ roots, observedLength u r ≤ observedLength u v) :
    date (region box roots) u c = observedLength u c - observedLength u r := by
  classical
  have rm : r ∈ region box roots := Finset.mem_filter.mpr ⟨sub m,r,m,le_rfl⟩
  have cm : c ∈ region box roots := Finset.mem_filter.mpr ⟨hc,r,m,rc⟩
  obtain ⟨v,vm,_,eq⟩ := first_attained _ u cm
  obtain ⟨_,w,mw,wv⟩ := Finset.mem_filter.mp vm
  have h := le_antisymm (first_le (u:=u) rm rc)
    (eq.symm ▸ (low w mw).trans ((height_strict pos).monotone wv))
  exact congrArg (fun t => observedLength u c - t) h

/-- Interaction test using four legal seed preparations. The failure
of superposition is exactly the smaller incoming delay. -/
theorem mixed_date {box : Finset (Addr n)} (pos : ∀ i, 0 < u i)
    (o a b c : Addr n) (mo : o ∈ box) (ma : a ∈ box) (mb : b ∈ box) (mc : c ∈ box)
    (oc : o ≤ c) (ac : a ≤ c) (bc : b ≤ c)
    (ab : observedLength u a < observedLength u b)
    (bo : observedLength u b < observedLength u o) :
    date (region box {o,a,b}) u c - date (region box {o,a}) u c -
      date (region box {o,b}) u c + date (region box {o}) u c =
        -(observedLength u o - observedLength u b) := by
  have h₀ : ({o} : Finset (Addr n)) ⊆ box := by simp [mo]
  have h₁ : ({o,a} : Finset (Addr n)) ⊆ box := by simp [Finset.insert_subset_iff,mo,ma]
  have h₂ : ({o,b} : Finset (Addr n)) ⊆ box := by simp [Finset.insert_subset_iff,mo,mb]
  have h₃ : ({o,a,b} : Finset (Addr n)) ⊆ box := by simp [Finset.insert_subset_iff,mo,ma,mb]
  rw [cone_date pos h₃ mc a (by simp) ac (by simp [ab.le,(ab.trans bo).le]),
      cone_date pos h₁ mc a (by simp) ac (by simp [(ab.trans bo).le]),
      cone_date pos h₂ mc b (by simp) bc (by simp [bo.le]),
      cone_date pos h₀ mc o (by simp) oc (by simp)]
  ring
end
end Foundations.Substitutions.Evolution.CarrierTracks
