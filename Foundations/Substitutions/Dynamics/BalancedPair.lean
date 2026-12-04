import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.Substitutions.Dynamics.FiniteStrand
import Foundations.Substitutions.Dynamics.BalancedState

/-! Reusable balanced-pair cuts, reduction, and offspring relations. -/

namespace Foundations.Substitutions.Dynamics

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.BalancedEnumeration

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! -------------------------------------------------------------------------
§17. Balanced cuts: the exact combinatorics behind irreducible pieces
------------------------------------------------------------------------- -/

/-- Equal abelianization.  For a bubble this is exactly equality of the two
endpoint displacements. -/
def ParikhEquivalent (u v : List A) : Prop :=
  WordSubstitution.parikh u = WordSubstitution.parikh v

theorem ParikhEquivalent.substituteWord (σ : Substitution A)
    {u v : List A} (h : ParikhEquivalent u v) :
    ParikhEquivalent (WordSubstitution.substituteWord σ u) (WordSubstitution.substituteWord σ v) := by
  unfold ParikhEquivalent at h ⊢
  rw [parikh_substituteWord_eq_mulVec, parikh_substituteWord_eq_mulVec, h]

/-- Two words are balanced exactly when their simple strands from the same
basepoint have the same endpoint. -/
theorem parikhEquivalent_iff_endpoint_eq
    (x : StrandLattice A) (u v : List A) :
    ParikhEquivalent u v ↔
      (FiniteStrand.mk x u).endpoint = (FiniteStrand.mk x v).endpoint := by
  unfold ParikhEquivalent FiniteStrand.endpoint
  constructor
  · intro h
    funext a
    simp [wordVector, congrFun h a]
  · intro h
    funext a
    have ha := congrFun h a
    simp only [Pi.add_apply, wordVector] at ha
    exact_mod_cast (add_left_cancel ha)

/-- A synchronous balanced cut: after the first `k` letters, the two simple
strands meet at the same lattice vertex. -/
def IsBalancedCut (u v : List A) (k : ℕ) : Prop :=
  k ≤ u.length ∧ k ≤ v.length ∧
    WordSubstitution.parikh (u.take k) = WordSubstitution.parikh (v.take k)

theorem isBalancedCut_iff_vertex_eq
    (x : StrandLattice A) (u v : List A) (k : ℕ)
    (hu : k ≤ u.length) (hv : k ≤ v.length) :
    IsBalancedCut u v k ↔
      (FiniteStrand.mk x u).vertex k = (FiniteStrand.mk x v).vertex k := by
  simp only [IsBalancedCut, hu, hv, true_and, FiniteStrand.vertex]
  constructor
  · intro h
    funext a
    simp [wordVector, congrFun h a]
  · intro h
    funext a
    have ha := congrFun h a
    simp only [Pi.add_apply, wordVector] at ha
    exact_mod_cast (add_left_cancel ha)

omit [Fintype A] in
/-- There is always a balanced cut at zero. -/
@[simp] theorem balancedCut_zero (u v : List A) :
    IsBalancedCut u v 0 := by
  simp [IsBalancedCut]

omit [Fintype A] in
/-- For equal-length words, endpoint balance is exactly a balanced cut at
the common terminal index. -/
theorem balancedCut_length_iff
    (u v : List A) (hlen : u.length = v.length) :
    IsBalancedCut u v u.length ↔ ParikhEquivalent u v := by
  have h1 : u.take v.length = u := by rw [← hlen]; exact List.take_length
  have h2 : v.take u.length = v := by rw [hlen]; exact List.take_length
  simp [IsBalancedCut, ParikhEquivalent, h1, h2, hlen]

/-- An irreducible balanced pair: the two nonempty words have the same Parikh vector
and admit no nontrivial earlier balanced cut.  This is the combinatorial atom used by the
balanced-pair algorithm. -/
def IsIrreducibleBalancedPair (u v : List A) : Prop :=
  ParikhEquivalent u v ∧
  u ≠ [] ∧ v ≠ [] ∧
  ∀ k, 0 < k → k < u.length → ¬ IsBalancedCut u v k

/-! -------------------------------------------------------------------------
Earliest-cut decomposition into irreducible balanced pairs
------------------------------------------------------------------------- -/

/-- Split a balanced pair successively at its earliest positive balanced cuts. -/
def reducePair (u v : List A) : List (List A × List A) :=
  go u v [] [] []
where
  go : List A → List A → List A → List A →
      List (List A × List A) → List (List A × List A)
  | [], [], _, _, acc => acc.reverse
  | a :: us, b :: vs, curU, curV, acc =>
      let curU' := curU ++ [a]
      let curV' := curV ++ [b]
      if WordSubstitution.parikh curU' = WordSubstitution.parikh curV' then
        go us vs [] [] ((curU', curV') :: acc)
      else
        go us vs curU' curV' acc
  | _, _, _, _, acc => acc.reverse

/-- Generalized invariant-carrying form of `reducePair_mem_parikhEquivalent`:
proved directly by structural induction on `us` (casing on `vs` to match
`go`'s three real patterns), with the accumulator `acc` left fully
universal and carrying its own "everything already emitted is balanced"
invariant.  This is the form that actually admits induction — the original
top-level statement fixes `curU = curV = acc = []`, which is too specific
for `go`'s own recursion to generalize over on its own. -/
theorem reducePair_go_mem_parikhEquivalent :
    ∀ (us vs curU curV : List A) (acc : List (List A × List A)),
      (∀ q ∈ acc, ParikhEquivalent q.1 q.2) →
      ∀ p ∈ reducePair.go us vs curU curV acc, ParikhEquivalent p.1 p.2 := by
  intro us
  induction us with
  | nil =>
    intro vs curU curV acc hacc p hp
    cases vs with
    | nil => simp only [reducePair.go] at hp; exact hacc p (List.mem_reverse.mp hp)
    | cons b vs => simp only [reducePair.go] at hp; exact hacc p (List.mem_reverse.mp hp)
  | cons a us ih =>
    intro vs curU curV acc hacc p hp
    cases vs with
    | nil => simp only [reducePair.go] at hp; exact hacc p (List.mem_reverse.mp hp)
    | cons b vs =>
      simp only [reducePair.go] at hp
      split_ifs at hp with hbal
      · exact ih vs [] [] ((curU ++ [a], curV ++ [b]) :: acc)
          (by intro q hq
              rcases List.mem_cons.mp hq with h | h
              · rw [h]; exact hbal
              · exact hacc q h) p hp
      · exact ih vs (curU ++ [a]) (curV ++ [b]) acc hacc p hp

/-- Every emitted piece is balanced.  This is a direct invariant of the
algorithm, not a specification wrapper. -/
theorem reducePair_mem_parikhEquivalent
    (u v : List A) (p : List A × List A)
    (hp : p ∈ reducePair u v) :
    ParikhEquivalent p.1 p.2 :=
  reducePair_go_mem_parikhEquivalent u v [] [] [] (by simp) p hp

/-- Generalized invariant-carrying form of `reducePair_mem_nonempty`,
following `reducePair_go_mem_parikhEquivalent` exactly. -/
theorem reducePair_go_mem_nonempty :
    ∀ (us vs curU curV : List A) (acc : List (List A × List A)),
      (∀ q ∈ acc, q.1 ≠ [] ∧ q.2 ≠ []) →
      ∀ p ∈ reducePair.go us vs curU curV acc, p.1 ≠ [] ∧ p.2 ≠ [] := by
  intro us
  induction us with
  | nil =>
    intro vs curU curV acc hacc p hp
    cases vs with
    | nil => simp only [reducePair.go] at hp; exact hacc p (List.mem_reverse.mp hp)
    | cons b vs => simp only [reducePair.go] at hp; exact hacc p (List.mem_reverse.mp hp)
  | cons a us ih =>
    intro vs curU curV acc hacc p hp
    cases vs with
    | nil => simp only [reducePair.go] at hp; exact hacc p (List.mem_reverse.mp hp)
    | cons b vs =>
      simp only [reducePair.go] at hp
      split_ifs at hp with hbal
      · exact ih vs [] [] ((curU ++ [a], curV ++ [b]) :: acc)
          (by intro q hq
              rcases List.mem_cons.mp hq with h | h
              · rw [h]; exact ⟨by simp, by simp⟩
              · exact hacc q h) p hp
      · exact ih vs (curU ++ [a]) (curV ++ [b]) acc hacc p hp

/-- Every emitted piece is nonempty on both sides. -/
theorem reducePair_mem_nonempty
    (u v : List A) (p : List A × List A)
    (hp : p ∈ reducePair u v) :
    p.1 ≠ [] ∧ p.2 ≠ [] :=
  reducePair_go_mem_nonempty u v [] [] [] (by simp) p hp


/-! -------------------------------------------------------------------------
Substitution transports balanced cuts and therefore balanced decomposition
------------------------------------------------------------------------- -/

omit [Fintype A] in
/-- Equal Parikh vectors imply equal substituted lengths.  This is needed to
show that a balanced cut expands to a synchronous cut after substitution. -/
theorem substituteWord_length_eq_of_parikhEquivalent
    (σ : Substitution A) {u v : List A}
    (h : ParikhEquivalent u v) :
    (WordSubstitution.substituteWord σ u).length = (WordSubstitution.substituteWord σ v).length := by
  rw [substitution_length_identity, substitution_length_identity]
  have hperm : u.Perm v := List.perm_iff_count.mpr (fun a => congrFun h a)
  exact (hperm.map (fun b => (σ b).length)).sum_eq

/-- A balanced cut expands to a balanced cut in the substituted words. -/
theorem substituteWord_preserves_balancedCut
    (σ : Substitution A) (u v : List A) (k : ℕ)
    (hcut : IsBalancedCut u v k) :
    IsBalancedCut (WordSubstitution.substituteWord σ u) (WordSubstitution.substituteWord σ v)
      (substitutedCut σ u k) := by
  rcases hcut with ⟨hku, hkv, hpar⟩
  have hlen :
      substitutedCut σ u k = substitutedCut σ v k := by
    unfold substitutedCut
    exact substituteWord_length_eq_of_parikhEquivalent σ hpar
  refine ⟨?_, ?_, ?_⟩
  · have heq : WordSubstitution.substituteWord σ u =
        WordSubstitution.substituteWord σ (u.take k) ++ WordSubstitution.substituteWord σ (u.drop k) := by
      rw [← WordSubstitution.substituteWord_append, List.take_append_drop]
    rw [substitutedCut, heq, List.length_append]
    omega
  · have heq : WordSubstitution.substituteWord σ v =
        WordSubstitution.substituteWord σ (v.take k) ++ WordSubstitution.substituteWord σ (v.drop k) := by
      rw [← WordSubstitution.substituteWord_append, List.take_append_drop]
    rw [hlen, substitutedCut, heq, List.length_append]
    omega
  · rw [take_substituteWord_eq_substituteWord_take σ u k hku]
    rw [hlen, take_substituteWord_eq_substituteWord_take σ v k hkv]
    exact (ParikhEquivalent.substituteWord σ hpar)

/-! -------------------------------------------------------------------------
Offspring: the non-vacuous graph generated by substitution + irreducible split
------------------------------------------------------------------------- -/

def BalancedChild (σ : Substitution A)
    (p q : List A × List A) : Prop :=
  q ∈ reducePair (WordSubstitution.substituteWord σ p.1) (WordSubstitution.substituteWord σ p.2)


theorem balancedChild_balanced (σ : Substitution A)
    {p q : List A × List A} (hq : BalancedChild σ p q) :
    ParikhEquivalent q.1 q.2 :=
  reducePair_mem_parikhEquivalent _ _ q hq

/-- Positive-length offspring relation.  This is the mathematical reachability
relation explored by the bounded BFS; queue order and resource caps are deliberately
not part of the definition. -/
def BalancedOffspring (σ : Substitution A)
    (p q : List A × List A) : Prop :=
  Relation.TransGen (BalancedChild σ) p q

theorem balancedOffspring_balanced (σ : Substitution A)
    {p q : List A × List A}
    (h : BalancedOffspring σ p q) :
    ParikhEquivalent q.1 q.2 := by
  induction h with
  | single hpq => exact balancedChild_balanced σ hpq
  | tail hpq hqr ihr => exact balancedChild_balanced σ hqr

omit [Fintype A] in
/-! The Barge–Kwapisz seed is balanced for purely abelian reasons. -/
theorem ij_ji_balanced (i j : A) :
    ParikhEquivalent [i, j] [j, i] := by
  funext a
  simp only [ParikhEquivalent, WordSubstitution.parikh, List.count_cons, List.count_nil]
  by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj] <;> omega

end Foundations.Substitutions.Dynamics
