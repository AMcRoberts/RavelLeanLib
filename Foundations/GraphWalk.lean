import Mathlib

/-!
# Infinite walks in finite directed graphs

This file deliberately uses a bare directed relation rather than `GIFS`.
-/

namespace Foundations
namespace GraphIFS

/-- Adjacent vertices of a finite list follow the directed edge relation. -/
def AdjacentChain {α : Type*} (r : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => r a b ∧ AdjacentChain r (b :: t)

@[simp] theorem adjacentChain_nil {α : Type*} (r : α → α → Prop) :
    AdjacentChain r [] := trivial

@[simp] theorem adjacentChain_singleton {α : Type*} (r : α → α → Prop) (a : α) :
    AdjacentChain r [a] := trivial

theorem adjacentChain_cons {α : Type*} {r : α → α → Prop} {a b : α} {t : List α} :
    AdjacentChain r (a :: b :: t) ↔ r a b ∧ AdjacentChain r (b :: t) := Iff.rfl

variable {V : Type*}

/-- An infinite directed walk starting at a specified vertex. -/
structure InfWalk (step : V → V → Prop) (v : V) where
  state : ℕ → V
  state_zero : state 0 = v
  advance : ∀ n, step (state n) (state (n + 1))

/-- A choice of one outgoing edge at every vertex gives an infinite walk. -/
theorem exists_infWalk_of_forall_out (step : V → V → Prop)
    [Fintype V] [DecidableEq V] [DecidableRel step]
    (hout : ∀ v : V, ∃ v', step v v') (v : V) :
    Nonempty (InfWalk step v) := by
  classical
  choose next hnext using hout
  let w : ℕ → V := fun n => Nat.rec v (fun _ x => next x) n
  exact ⟨{ state := w
           state_zero := rfl
           advance := fun n => hnext (w n) }⟩

/-- Infinitely many finite walks force an infinite walk in a finite graph.

The finite-branching König argument is intentionally left as a named
dependency for the later development.
-/
theorem exists_infWalk_of_infinite_reach (step : V → V → Prop)
    [Fintype V] [DecidableEq V] [DecidableRel step] (v : V)
    (hreach : {w : List V | w ≠ [] ∧ w.head? = some v ∧ AdjacentChain step w}.Infinite) :
    Nonempty (InfWalk step v) := by
  let Good : V → Prop := fun x =>
    {w : List V | w ≠ [] ∧ w.head? = some x ∧ AdjacentChain step w}.Infinite
  have extend : ∀ x, Good x → ∃ y, step x y ∧ Good y := by
    intro x hx
    obtain ⟨l, hl⟩ := hx.nonempty
    letI : Inhabited V := ⟨l.head hl.1⟩
    let W : Set (List V) := {w | w ≠ [] ∧ w.head? = some x ∧ AdjacentChain step w}
    let A : Set (List V) := W \ {[x]}
    have hA : A.Infinite := (show W.Infinite from hx).diff (Set.finite_singleton _)
    letI : Infinite A := Set.infinite_coe_iff.mpr hA
    let f : A → V := fun w => w.1.tail.headI
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
    obtain ⟨w, hw⟩ := hy.nonempty
    have hwW : w.1 ∈ W := w.2.1
    have hwhead : w.1.head? = some x := hwW.2.1
    have hwne : w.1 ≠ [x] := by
      intro e
      exact w.2.2 (by simpa [e])
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hwhead
    rw [ht] at hwW hwhead hwne
    have htx : t ≠ [] := by
      intro e
      apply hwne
      simp [e]
    obtain ⟨z, t', ht'⟩ : ∃ z t', t = z :: t' := by
      cases t with
      | nil => exact False.elim (htx rfl)
      | cons z t' => exact ⟨z, t', rfl⟩
    rw [ht'] at htx hwW
    have hyz : y = z := by
      simpa [f, ht, ht', List.headI] using hw.symm
    subst z
    have hxy : step x y := by
      simpa [f, List.headI] using (adjacentChain_cons.mp hwW.2.2).1
    have htail : {q : List V | q ≠ [] ∧ q.head? = some y ∧ AdjacentChain step q}.Infinite := by
      let g : (f ⁻¹' ({y} : Set V)) → List V := fun q => q.1.1.tail
      apply Set.infinite_of_injective_forall_mem (f := g)
      · intro a b hab
        apply Subtype.ext
        have ha := (a.1).2.1.2.1
        have hb := (b.1).2.1.2.1
        obtain ⟨la, hla⟩ := List.head?_eq_some_iff.mp ha
        obtain ⟨lb, hlb⟩ := List.head?_eq_some_iff.mp hb
        have htails : a.1.1.tail = b.1.1.tail := by simpa [g] using hab
        apply Subtype.ext
        rw [hla, hlb]
        have : la = lb := by simpa [hla, hlb] using htails
        exact congrArg (List.cons x) this
      · intro q
        have hqA := q.1.2
        have hqW := hqA.1
        have hqhead := hqW.2.1
        have hqchain := hqW.2.2
        have hqfiber : f q.1 = y := by
          simpa only [Set.mem_preimage, Set.mem_singleton_iff] using q.2
        have hqval : q.1.1.tail.headI = y := by simpa [f] using hqfiber
        obtain ⟨qt, hqt⟩ := List.head?_eq_some_iff.mp hqhead
        have htail_eq : q.1.1.tail = qt := by simpa [hqt]
        have hqval' : qt.headI = y := by simpa [htail_eq] using hqval
        have hqtne : qt ≠ [] := by
          intro hqt0
          apply q.1.2.2
          rw [hqt, hqt0]
          rfl
        obtain ⟨u, hu⟩ : ∃ u, qt = y :: u := by
          cases qt with
          | nil => exact False.elim (hqtne rfl)
          | cons c u =>
            have hcy : c = y := by simpa [List.headI] using hqval'
            exact ⟨u, by simp [hcy]⟩
        have hqtail : q.1.1.tail ≠ [] := by
          simpa [htail_eq] using hqtne
        have hyhead : q.1.1.tail.head? = some y := by
          rw [htail_eq, hu]
          simp
        have hychain : AdjacentChain step q.1.1.tail := by
          have hqchain' : AdjacentChain step (x :: y :: u) := by simpa [hqt, hu] using hqchain
          rw [htail_eq, hu]
          exact (adjacentChain_cons.mp hqchain').2
        exact ⟨hqtail, hyhead, hychain⟩
    exact ⟨y, hxy, htail⟩
  let T := {x : V // Good x}
  letI : Fintype T := Fintype.ofFinite T
  let r : T → T → Prop := fun a b => step a.1 b.1
  letI : DecidableRel r := fun a b => inferInstance
  have hout : ∀ a : T, ∃ b : T, r a b := by
    intro a
    obtain ⟨b, hab, hb⟩ := extend a.1 a.2
    exact ⟨⟨b, hb⟩, hab⟩
  obtain ⟨p⟩ := exists_infWalk_of_forall_out r hout (⟨v, hreach⟩ : T)
  have hzero : (fun n => (p.state n).1) 0 = v := congrArg Subtype.val p.state_zero
  have hadv : ∀ n, step ((fun n => (p.state n).1) n) ((fun n => (p.state n).1) (n + 1)) := by
    intro n
    exact p.advance n
  exact ⟨{ state := fun n => (p.state n).1, state_zero := hzero, advance := hadv }⟩

/-- Vertices reachable from `seed` which have an outgoing edge. -/
def SubgraphNodes (step : V → V → Prop) (seed : Set V) : Set V :=
  {v | (∃ s ∈ seed, Relation.ReflTransGen step s v) ∧ ∃ v', step v v'}

theorem subgraphNodes_nonempty_iff (step : V → V → Prop)
    [Fintype V] [DecidableEq V] [DecidableRel step] (seed : Set V) :
    (SubgraphNodes step seed).Nonempty ↔
      ∃ s ∈ seed, ∃ v', Relation.ReflTransGen step s v' ∧ ∃ v'', step v' v'' := by
  constructor
  · rintro ⟨v, ⟨s, hs, hreach⟩, hout⟩
    exact ⟨s, hs, v, hreach, hout⟩
  · rintro ⟨s, hs, v, hreach, v', hv'⟩
    exact ⟨v, ⟨s, hs, hreach⟩, v', hv'⟩

theorem node_has_infWalk_of_no_sink (step : V → V → Prop)
    [Fintype V] [DecidableEq V] [DecidableRel step] (S : Set V)
    (hS : ∀ v ∈ S, ∃ v' ∈ S, step v v') (v : V) (hv : v ∈ S) :
    Nonempty (InfWalk step v) := by
  let T := {x : V // x ∈ S}
  let r : T → T → Prop := fun a b => step a.1 b.1
  letI : Fintype T := Fintype.ofFinite T
  letI : DecidableRel r := fun a b => inferInstance
  have hout : ∀ a : T, ∃ b : T, r a b := by
    intro a
    obtain ⟨b, hb, hab⟩ := hS a.1 a.2
    exact ⟨⟨b, hb⟩, hab⟩
  obtain ⟨p⟩ := exists_infWalk_of_forall_out r hout (⟨v, hv⟩ : T)
  refine ⟨⟨(fun n => (p.state n).1), ?_, ?_⟩⟩
  · exact congrArg Subtype.val p.state_zero
  · intro n
    exact p.advance n

end GraphIFS
end Foundations
