import Foundations.Substitutions.Evolution.SharedPeak

/-! # Common-root and common-peak descriptions of a fixed observation

The peak site, both observation sites, the local readouts and the
ensemble are fixed. A preparation is a cut. A peak label is the vector
of incoming counts at that site, with no observation of the branches
required. Independence here is a property of a finite ensemble.
-/
namespace Foundations.Substitutions.Evolution.PeakStatistics
open CausalSectors BoundaryClock AncestryMemory SharedPeak PisotSpec.NonunitReturnSeparation
open scoped Classical
noncomputable section

variable {I A B : Type*} {n : ℕ}

/-- Independence with equal weights on the finite preparation set. -/
def Independent [Fintype I] (hidden : I → A) (read : I → B) :=
  ∀ a b, (Finset.univ.filter fun i => hidden i = a ∧ read i = b).card * Fintype.card I =
    (Finset.univ.filter fun i => hidden i = a).card *
    (Finset.univ.filter fun i => read i = b).card

theorem determines_iff [Fintype I] (hidden : I → A) (read : I → B)
    (determines : ∀ i j, hidden i = hidden j → read i = read j) :
    Independent hidden read ↔ ∀ i j, read i = read j := by
  constructor
  · intro ind i j
    by_contra ne
    have eq := ind (hidden i) (read j)
    have empty : (Finset.univ.filter fun k => hidden k = hidden i ∧ read k = read j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨_,h,r⟩ := Finset.mem_filter.mp hk
      exact ne ((determines k i h).symm.trans r)
    have pa : 0 < (Finset.univ.filter fun k => hidden k = hidden i).card :=
      Finset.card_pos.mpr ⟨i,by simp⟩
    have pb : 0 < (Finset.univ.filter fun k => read k = read j).card :=
      Finset.card_pos.mpr ⟨j,by simp⟩
    rw [empty,Finset.card_empty,zero_mul] at eq
    exact (Nat.mul_pos pa pb).ne eq
  · intro fixed a b
    by_cases hit : ∃ i, read i = b
    · obtain ⟨i,e⟩ := hit
      have all (j) : read j = b := (fixed j i).trans e
      simp [all]
    push Not at hit
    simp [hit]

variable (cuts : I → Finset (Addr n)) (u : Fin n → ℝ) (p x y : Addr n)
    (left : Addr n → A) (right : Addr n → B)

def readings (i : I) :=
  (left (history (cuts i) u x), right (history (cuts i) u y))

/-- At a fixed site the two labels relabel the same events, with all
their multiplicities, even outside the region of tight arrivals. -/
theorem same_events (obs : I → A) (r : Addr n) (a : A) :
    {i | origin (cuts i) u p = r ∧ obs i = a} =
    {i | history (cuts i) u p = p-r ∧ obs i = a} := by
  ext i
  simp only [Set.mem_ofPred_eq,history,sub_right_inj]

theorem same_independence [Fintype I] (obs : I → A) :
    Independent (fun i => origin (cuts i) u p) obs ↔
    Independent (fun i => history (cuts i) u p) obs := by
  constructor
  · intro h z a
    have key (i) : history (cuts i) u p = z ↔ origin (cuts i) u p = p-z := by
      unfold history
      constructor
      · intro e; rw [← e, sub_sub_cancel]
      · intro e; rw [e,sub_sub_cancel]
    simpa only [key] using h (p-z) a
  · intro h r a
    simpa only [history,sub_right_inj] using h (p-r) a

/-- Two deterministic local readouts with either common label.
Both versions refer to the same run; no inverse evolution is assumed. -/
theorem two_models (inj : Function.Injective (observedLength u))
    (conv : ∀ i, ConvexCut (cuts i)) (peak : ∀ i, p ∈ cuts i)
    (xp : x ≤ p) (yp : y ≤ p)
    (rx : ∀ i, origin (cuts i) u p ≤ x) (ry : ∀ i, origin (cuts i) u p ≤ y)
    (i : I) :
    let r := origin (cuts i) u p
    let z := history (cuts i) u p
    readings cuts u x y left right i = (left (x-r),right (y-r)) ∧
    readings cuts u x y left right i = (left (z-(p-x)),right (z-(p-y))) := by
  obtain ⟨a,b,c,d⟩ := two_branches inj (conv i) (peak i) (rx i) xp (ry i) yp
  dsimp only [readings]
  exact ⟨by rw [a,b],by rw [c,d]⟩

theorem dependency [Fintype I] (inj : Function.Injective (observedLength u))
    (conv : ∀ i, ConvexCut (cuts i)) (peak : ∀ i, p ∈ cuts i)
    (xp : x ≤ p) (yp : y ≤ p)
    (rx : ∀ i, origin (cuts i) u p ≤ x) (ry : ∀ i, origin (cuts i) u p ≤ y) :
    let obs := readings cuts u x y left right
    (Independent (fun i => origin (cuts i) u p) obs ↔ ∀ i j, obs i = obs j) ∧
    (Independent (fun i => history (cuts i) u p) obs ↔ ∀ i j, obs i = obs j) := by
  let obs := readings cuts u x y left right
  have h := determines_iff (fun i => origin (cuts i) u p) obs (by
    intro i j eq
    have m := two_models cuts u p x y left right inj conv peak xp yp rx ry
    exact (m i).1.trans (by rw [eq]; exact (m j).1.symm))
  exact ⟨h,(same_independence cuts u p obs).symm.trans h⟩

end
end Foundations.Substitutions.Evolution.PeakStatistics
