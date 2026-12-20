import Foundations.Substitutions.Evolution.VisibleCarrier

/-! A list of origins on the old sheet suffices for one source removal.
Only the two smallest origin heights per producer are needed. -/
namespace Foundations.Substitutions.Evolution.CarrierSwitch
open CausalSectors CutMemory BoundaryClock AncestryMemory PisotSpec.NonunitReturnSeparation
noncomputable section
open scoped Classical
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ} {x : Addr n}

/-- Select the next origin once, before specifying which root to advance. -/
def backup (S : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) :=
  firstHeight (S.erase (origin S u x)) u x

theorem advance_one (r : Addr n) (hx : x ∈ S.erase r) :
    firstHeight (S.erase r) u x =
    if origin S u x = r then backup S u x else firstHeight S u x := by
  split
  · rename_i e
    unfold backup
    rw [e]
  · rename_i e
    obtain ⟨m,le,eq⟩ := origin_spec u (Finset.mem_erase.mp hx).2
    obtain ⟨v,hv,vx,h⟩ := first_attained _ u hx
    have upper := first_le (u := u) (Finset.mem_erase.mpr ⟨e,m⟩) le
    have lower := first_le (u := u) (Finset.mem_erase.mp hv).2 vx
    linarith

def switched (S : Finset (Addr n)) (u : Fin n → ℝ) (r x : Addr n)
    (j : Fin n) (t : ℝ) :=
  if x ∈ S ∧ x ≠ r then
    max 0 (observedLength u x -
      (if origin S u x = r then backup S u x else firstHeight S u x) + u j - t)
  else 0

theorem pending_eq (r x : Addr n) (j : Fin n) (t : ℝ) :
    pending (S.erase r) u (date (S.erase r) u) t x j =
      switched S u r x j t := by
  unfold pending switched
  by_cases h : x ∈ S.erase r
  · rw [if_pos h,if_pos (And.symm (Finset.mem_erase.mp h)),date,advance_one r h]
  · rw [if_neg h,if_neg (fun hx => h (Finset.mem_erase.mpr hx.symm))]

/-- Before advancing a root, the backup is precisely the minimum of
the remaining past, despite arbitrary multiplicity of the leading route. -/
theorem backup_spec (h : x ∈ S.erase (origin S u x)) :
    IsLeast {t : ℝ | ∃ v ∈ S, v ≤ x ∧ v ≠ origin S u x ∧ t = observedLength u v}
      (backup S u x) := by
  obtain ⟨v,hv,vx,e⟩ := first_attained _ u h
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
  constructor
  · exact ⟨v,mem,vx,ne,e⟩
  · rintro _ ⟨z,hm,le,other,rfl⟩
    exact first_le (Finset.mem_erase.mpr ⟨other,hm⟩) le

end
end Foundations.Substitutions.Evolution.CarrierSwitch
