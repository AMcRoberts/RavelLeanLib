import Mathlib

/-!
# Contact pruning keeps every trap

The cylinder machine (`--cylinder`) prunes candidate overlaps to the greatest set in which
every node has a parent (contact graph, parent step `t = β t' + pos(p') - pos(p)`).
This file proves that the pruning never changes a trap verdict.

* `exists_cycle_of_forever`: in a finite graph, a node of a successor-closed set `N`
  (each node of `N` has a child in `N`) reaches a node of `N` lying on a cycle inside `N`.
  Applied to `N` = overlaps that never reach coincidence.
* `cycleSet_backClosed`: the nodes of a cycle form a back-closed set (each has a parent in it).
* `backClosed_survives`: a back-closed set survives any pruning that removes only nodes
  with no parent left alive.
-/

namespace ContactPruning

variable {V : Type*} (R : V → V → Prop)

/-- `A` is back-closed: every node of `A` has a parent in `A` (`R p v` : `v` is a child of `p`). -/
def BackClosed (A : Set V) : Prop := ∀ v ∈ A, ∃ p ∈ A, R p v

/-- The nodes on a cycle through `u`, in both directions. -/
def cycleSet (u : V) : Set V := {w | Relation.TransGen R w u ∧ Relation.TransGen R u w}

theorem mem_cycleSet_self {u : V} (hu : Relation.TransGen R u u) : u ∈ cycleSet R u :=
  ⟨hu, hu⟩

theorem cycleSet_backClosed {u : V} (hu : Relation.TransGen R u u) :
    BackClosed R (cycleSet R u) := by
  intro w ⟨hwu, huw⟩
  obtain ⟨p, hup, hpw⟩ := Relation.TransGen.tail'_iff.mp huw
  refine ⟨p, ⟨Relation.TransGen.head hpw hwu, ?_⟩, hpw⟩
  rcases Relation.ReflTransGen.cases_tail hup with h | ⟨q, huq, hqp⟩
  · exact h ▸ hu
  · exact Relation.TransGen.tail' huq hqp

/-- In a finite graph, a successor-closed set contains a cycle reachable from each of its nodes. -/
theorem exists_cycle_of_forever [Finite V] (N : Set V) (hN : ∀ v ∈ N, ∃ w ∈ N, R v w)
    {t : V} (ht : t ∈ N) :
    ∃ u ∈ N, Relation.ReflTransGen R t u ∧ Relation.TransGen R u u := by
  classical
  let step : N → N := fun v => ⟨(hN v.1 v.2).choose, (hN v.1 v.2).choose_spec.1⟩
  have hstep : ∀ v : N, R v.1 (step v).1 := fun v => (hN v.1 v.2).choose_spec.2
  let f : ℕ → N := fun k => step^[k] ⟨t, ht⟩
  have hf : ∀ k, R (f k).1 (f (k + 1)).1 := by
    intro k
    simp only [f, Function.iterate_succ_apply']
    exact hstep _
  have reach : ∀ i k, Relation.ReflTransGen R (f i).1 (f (i + k)).1 := by
    intro i k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih => exact Relation.ReflTransGen.tail ih (hf (i + k))
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨(f i).1, (f i).2, by simpa [f] using reach 0 i, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have := Relation.TransGen.head' (hf i) (reach (i + 1) k)
    rw [show i + 1 + k = i + k + 1 by omega] at this
    simpa [hfij] using this
  · refine ⟨(f j).1, (f j).2, by simpa [f] using reach 0 j, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have := Relation.TransGen.head' (hf j) (reach (j + 1) k)
    rw [show j + 1 + k = j + k + 1 by omega] at this
    simpa [hfij] using this

/-- Pruning invariant: a step that removes `v` from the alive set `P` only when no parent of `v`
is alive never removes a node of a back-closed `A ⊆ P`. -/
theorem backClosed_survives {A P : Set V} (hA : BackClosed R A) (hAP : A ⊆ P) {v : V}
    (hv : v ∈ A) : ∃ p ∈ P, R p v := by
  obtain ⟨p, hp, hpv⟩ := hA v hv
  exact ⟨p, hAP hp, hpv⟩

/-- Iterated pruning: if each round removes only nodes without an alive parent, every back-closed
subset of the initial candidates is alive in every round. -/
theorem backClosed_subset_prune {A : Set V} (hA : BackClosed R A) (P : ℕ → Set V)
    (h0 : A ⊆ P 0)
    (hstep : ∀ k v, v ∈ P k → v ∉ P (k + 1) → ∀ p ∈ P k, ¬ R p v) : ∀ k, A ⊆ P k := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro v hv
    by_contra hnot
    obtain ⟨p, hp, hpv⟩ := hA v hv
    exact hstep k v (ih hv) hnot p (ih hp) hpv

/-- Trap verdict preserved: `V` is the candidate set (all alive initially). If a candidate `t`
never reaches coincidence (it lies in a successor-closed set `N`), every pruning round still
contains a node of `N` reachable from `t` and lying on a cycle. -/
theorem trap_survives_prune [Finite V] (N : Set V) (hN : ∀ v ∈ N, ∃ w ∈ N, R v w)
    {t : V} (ht : t ∈ N) (P : ℕ → Set V) (h0 : P 0 = Set.univ)
    (hstep : ∀ k v, v ∈ P k → v ∉ P (k + 1) → ∀ p ∈ P k, ¬ R p v) :
    ∃ u ∈ N, Relation.ReflTransGen R t u ∧ Relation.TransGen R u u ∧ ∀ k, u ∈ P k := by
  obtain ⟨u, huN, htu, hu⟩ := exists_cycle_of_forever R N hN ht
  exact ⟨u, huN, htu, hu, fun k => backClosed_subset_prune R (cycleSet_backClosed R hu) P
    (by rw [h0]; exact Set.subset_univ _) hstep k (mem_cycleSet_self R hu)⟩

end ContactPruning
