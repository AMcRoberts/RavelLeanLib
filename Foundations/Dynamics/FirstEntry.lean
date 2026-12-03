import Mathlib

/-!
# First-entry sets

Generic first-hit decomposition for a sequence of sets.  The least-hit
operation is exposed only when the hit predicate is decidable; no classical
search is hidden in this module.
-/

namespace Foundations

def FirstEntry {Ω : Type*} (C : ℕ → Set Ω) (k : ℕ) : Set Ω :=
  {x | x ∈ C k ∧ ∀ j < k, x ∉ C j}

@[simp] theorem mem_firstEntry {Ω : Type*} {C : ℕ → Set Ω} {k : ℕ} {x : Ω} :
    x ∈ FirstEntry C k ↔ x ∈ C k ∧ ∀ j < k, x ∉ C j := Iff.rfl

theorem exists_firstEntry {Ω : Type*} {C : ℕ → Set Ω} {x : Ω}
    [DecidablePred (fun k => x ∈ C k)]
    (h : ∃ k, x ∈ C k) : ∃ k, x ∈ FirstEntry C k := by
  let k := Nat.find h
  refine ⟨k, Nat.find_spec h, ?_⟩
  intro j hj hmem
  exact (Nat.find_min h hj) hmem

theorem firstEntry_unique {Ω : Type*} {C : ℕ → Set Ω} {x : Ω} {j k : ℕ}
    (hj : x ∈ FirstEntry C j) (hk : x ∈ FirstEntry C k) : j = k := by
  rcases hj with ⟨hjC, hjmin⟩
  rcases hk with ⟨hkC, hkmin⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hkmin j hlt hjC
  · exact hjmin k hgt hkC

theorem firstEntry_disjoint {Ω : Type*} {C : ℕ → Set Ω} {j k : ℕ}
    (hjk : j ≠ k) : Disjoint (FirstEntry C j) (FirstEntry C k) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  exact hjk (firstEntry_unique hxj hxk)

def FirstEntryAlong {Ω : Type*} (C : ℕ → Set Ω) (N : ℕ → ℕ) (k : ℕ) : Set Ω :=
  FirstEntry (fun j => C (N j)) k

theorem firstEntryAlong_disjoint {Ω : Type*} (C : ℕ → Set Ω) (N : ℕ → ℕ)
    {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (FirstEntryAlong C N j) (FirstEntryAlong C N k) := by
  simpa [FirstEntryAlong] using (firstEntry_disjoint (C := fun i => C (N i)) hjk)

end Foundations
