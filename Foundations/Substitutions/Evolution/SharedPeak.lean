import Foundations.Substitutions.Evolution.AncestryMemory

/-! # Two readings of one no-idle causal interval

The peak is a specified future receiver, not a second clock. The
reversible region is computed from its minimizing root. Outside that
region a backward extrapolation misses the actual accumulated wait.
-/
namespace Foundations.Substitutions.Evolution.SharedPeak
open CausalSectors BoundaryClock AncestryMemory PisotSpec PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ} {x y p : Addr n}

def mirror (r p x : Addr n) := r + p - x

theorem twice (r p x : Addr n) : mirror r p (mirror r p x) = x := by
  unfold mirror; abel

theorem reverse_edge {r : Addr n} (j : Fin n) :
    mirror r p x = mirror r p (x+Pi.single j 1) + Pi.single j 1 := by
  unfold mirror; abel

theorem inside {r : Addr n} (h : r ≤ x) (k : x ≤ p) :
    r ≤ mirror r p x ∧ mirror r p x ≤ p := by
  constructor <;> intro i
  · change r i ≤ r i + p i - x i
    linarith only [k i]
  · change r i + p i - x i ≤ p i
    linarith only [h i]

theorem height_add (a b : Addr n) :
    observedLength u (a+b) = observedLength u a + observedLength u b := by
  simp [observedLength,mul_add,Finset.sum_add_distrib]

/-- Knowing the active peak's ancestry is enough to place the entire
interval in the original prepared cut, without replaying its interior. -/
theorem interval_origin (inj : Function.Injective (observedLength u))
    (cut : ConvexCut S) (hp : p ∈ S) (lo : origin S u p ≤ x) (hi : x ≤ p) :
    x ∈ S ∧ origin S u x = origin S u p := by
  obtain ⟨rm,_,e⟩ := origin_spec u hp
  have hx := cut _ rm p hp x lo hi
  obtain ⟨xm,xl,xe⟩ := origin_spec u hx
  refine ⟨hx,inj (le_antisymm ?_ ?_)⟩
  · rw [← xe]
    exact first_le rm lo
  · rw [← e]
    exact first_le xm (xl.trans hi)

/-- The exact range where the uncorrected backward clock is valid. -/
theorem backward_iff (inj : Function.Injective (observedLength u))
    (hx : x ∈ S) (hp : p ∈ S) (hi : x ≤ p) :
    date S u x = date S u p - observedLength u (p-x) ↔ origin S u p ≤ x := by
  obtain ⟨rm,_,pe⟩ := origin_spec u hp
  obtain ⟨xm,xl,xe⟩ := origin_spec u hx
  rw [date,date,difference]
  constructor
  · intro eq
    have same := inj (show observedLength u (origin S u p) =
      observedLength u (origin S u x) by linarith only [pe,xe,eq])
    rwa [same]
  · intro lo
    have a := first_le (u := u) rm lo
    have b := first_le (u := u) xm (xl.trans hi)
    linarith only [pe,xe,a,b]

/-- One root fixes the observed histories in both directions.
The reflected history is exactly the remaining displacement to p. -/
theorem two_sided (inj : Function.Injective (observedLength u))
    (cut : ConvexCut S) (hp : p ∈ S) (lo : origin S u p ≤ x) (hi : x ≤ p) :
    let r := origin S u p
    let z := mirror r p x
    x ∈ S ∧ z ∈ S ∧ origin S u x = r ∧ origin S u z = r ∧
    history S u x = x-r ∧ history S u z = p-x ∧
    date S u x + date S u z = date S u p := by
  obtain ⟨hx,ex⟩ := interval_origin inj cut hp lo hi
  obtain ⟨a,b⟩ := inside lo hi
  obtain ⟨hz,ez⟩ := interval_origin inj cut hp a b
  have f : history S u x = x - origin S u p := by rw [history,ex]
  have g : history S u (mirror (origin S u p) p x) = p-x := by
    rw [history,ez,mirror]; abel
  refine ⟨hx,hz,ex,ez,f,g,?_⟩
  rw [← history_date u hx,← history_date u hz,← history_date u hp,f,g,
      ← height_add,history]
  congr 1
  abel

/-- A pair of incomparable observations can each be reconstructed
from the initial root or from the same final count vector. -/
theorem two_branches (inj : Function.Injective (observedLength u))
    (cut : ConvexCut S) (hp : p ∈ S)
    (a : origin S u p ≤ x) (b : x ≤ p) (c : origin S u p ≤ y) (d : y ≤ p) :
    let r := origin S u p
    history S u x = x-r ∧ history S u y = y-r ∧
    history S u x = history S u p - (p-x) ∧
    history S u y = history S u p - (p-y) := by
  have h := (interval_origin inj cut hp a b).2
  have k := (interval_origin inj cut hp c d).2
  dsimp only [history]
  rw [h,k]
  exact ⟨rfl,rfl,by abel,by abel⟩

/-- For an irreducible Pisot clock a peak's position and date
determine its controlling root across preparations. -/
theorem peak_root_iff {σ : Subst n} {β : ℝ} {V : Finset (Addr n)}
    (det : σ.mat.det ≠ 0) (pis : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (hp : p ∈ S) (hq : p ∈ V) :
    date S u p = date V u p ↔ origin S u p = origin V u p := by
  rw [date,date,(origin_spec u hp).2.2,(origin_spec u hq).2.2,sub_right_inj]
  exact (RefinementClock.time_injective det pis cost).eq_iff

end
end Foundations.Substitutions.Evolution.SharedPeak
