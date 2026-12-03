import Mathlib
import Foundations.Substitutions.Dynamics.BalancedPair
import Foundations.Substitutions.Dynamics.BalancedState

namespace Foundations.Substitutions.Dynamics

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.BalancedEnumeration

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace BalancedEnumeration

/-- One step of the balanced-pair algorithm used in the dominant-contracting-substitution literature:
substitute both words and split the resulting pair at the earliest balanced cuts.  In the
present proof chain this is the finite offspring operation used in the Barge--Kwapisz
balanced-pair argument. -/
def children (σ : Substitution A) (p : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)) : List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)) :=
  reducePair (substituteWord σ p.1) (substituteWord σ p.2)

/-- One finite expansion round, retaining old states and adding every genuine
child.  Deduplication changes storage only, not reachability. -/
def closureStep (σ : Substitution A)
    (states : List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A))) : List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)) :=
  (states ++ states.flatMap (children σ)).eraseDups

/-- `n` breadth-expansion rounds.  This is directly evaluable and returns the
states themselves rather than a boolean summary. -/
def closureApprox (σ : Substitution A)
    (seeds : List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A))) : ℕ → List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A))
  | 0 => seeds.eraseDups
  | n + 1 => closureStep σ (closureApprox σ seeds n)

theorem mem_closureStep
    (σ : Substitution A) {states : List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A))}
    {p : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)} (hp : p ∈ states) :
    p ∈ closureStep σ states := by
  simp [closureStep, hp]

theorem closureApprox_mono
    (σ : Substitution A) (seeds : List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A))) (n : ℕ) :
    ∀ p, p ∈ closureApprox σ seeds n →
      p ∈ closureApprox σ seeds (n + 1) := by
  intro p hp
  exact mem_closureStep σ hp

/-- Every generated child is an actual `BalancedChild`; enumeration therefore
cannot manufacture graph edges absent from the mathematical offspring graph. -/
theorem child_mem_closureStep
    (σ : Substitution A) {states : List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A))}
    {p q : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (hp : p ∈ states) (hq : q ∈ children σ p) :
    q ∈ closureStep σ states ∧ BalancedChild σ p q := by
  constructor
  · simp only [closureStep, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    right
    exact ⟨p, hp, hq⟩
  · simpa [BalancedChild, children] using hq

/-- Seeds persist through every finite closure approximation. -/
theorem seed_mem_closureApprox
    (σ : Substitution A) (seeds : List (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)))
    {p : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)} (hp : p ∈ seeds) (n : ℕ) :
    p ∈ closureApprox σ seeds n := by
  induction n with
  | zero => simpa [closureApprox] using hp
  | succ n ih =>
      exact closureApprox_mono σ seeds n p ih

/-- A finite, proof-relevant closure certificate for the balanced-pair graph.
This is the shape an executable search or Lean enumeration should ultimately emit: the
finite state set, membership of the seed, and closure under every real child. -/
structure FiniteOffspringCertificate (σ : Substitution A)
    (seed : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)) where
  states : Finset (Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A))
  seed_mem : seed ∈ states
  child_closed : ∀ p ∈ states, ∀ q, BalancedChild σ p q → q ∈ states

/-- A closed finite certificate contains every positive-length offspring of
its seed, not merely the states reached up to a chosen search depth. -/
theorem FiniteOffspringCertificate.contains_offspring
    {σ : Substitution A} {seed q : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (C : FiniteOffspringCertificate σ seed)
    (h : BalancedOffspring σ seed q) :
    q ∈ C.states := by
  induction h with
  | single hsq =>
      exact C.child_closed seed C.seed_mem _ hsq
  | tail hab hbc ih =>
      exact C.child_closed _ ih _ hbc

/-- Consequently a finite closure certificate is an actual finiteness proof
for the Barge offspring set. -/
theorem FiniteOffspringCertificate.offspring_finite
    {σ : Substitution A} {seed : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (C : FiniteOffspringCertificate σ seed) :
    Set.Finite {q | BalancedOffspring σ seed q} := by
  refine C.states.finite_toSet.subset ?_
  intro q hq
  exact C.contains_offspring hq


/-- A finite offspring certificate enhanced by an explicit decreasing rank.
Every noncoincidence state has a child of smaller rank, so finite descent
constructs a path to coincidence rather than merely reporting a boolean. -/
structure CoincidenceCertificate (σ : Substitution A)
    (seed : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)) extends FiniteOffspringCertificate σ seed where
  rank : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A) → ℕ
  terminal : ∀ p ∈ states, rank p = 0 →
    IsCoincidence p
  descend : ∀ p ∈ states, 0 < rank p →
    ∃ q, BalancedChild σ p q ∧ q ∈ states ∧ rank q < rank p

/-- The rank certificate gives an explicit offspring path from every stored
state to a coincidence state. -/
theorem CoincidenceCertificate.reaches_coincidence
    {σ : Substitution A} {seed : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (C : CoincidenceCertificate σ seed)
    {p : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)} (hp : p ∈ C.states) :
    ∃ q, Relation.ReflTransGen (BalancedChild σ) p q ∧
      IsCoincidence q := by
  induction h : C.rank p using Nat.strong_induction_on generalizing p with
  | h n ih =>
      by_cases hz : n = 0
      · refine ⟨p, Relation.ReflTransGen.refl, C.terminal p hp ?_⟩
        simpa [h] using hz
      · have hn : 0 < n := Nat.pos_of_ne_zero hz
        rcases C.descend p hp (by simpa [h] using hn) with ⟨q,hpq,hq,hr⟩
        have hrn : C.rank q < n := by simpa [h] using hr
        rcases ih (C.rank q) hrn hq rfl with ⟨r,hqr,hcoin⟩
        exact ⟨r, Relation.ReflTransGen.tail Relation.ReflTransGen.refl hpq |>.trans hqr,
          hcoin⟩

def ReachesCoincidence (σ : Substitution A)
    (p : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)) : Prop :=
  ∃ q, Relation.ReflTransGen (BalancedChild σ) p q ∧
    IsCoincidence q

theorem CoincidenceCertificate.all_states_reach
    {σ : Substitution A} {seed : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (C : CoincidenceCertificate σ seed) :
    ∀ p ∈ C.states, ReachesCoincidence σ p := by
  intro p hp
  exact C.reaches_coincidence hp

theorem CoincidenceCertificate.seed_reaches
    {σ : Substitution A} {seed : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (C : CoincidenceCertificate σ seed) :
    ReachesCoincidence σ seed :=
  C.reaches_coincidence C.seed_mem

/-- Every genuine offspring of a certified seed reaches coincidence: closure
puts it in the finite state set, then the rank descent supplies the path. -/
theorem CoincidenceCertificate.offspring_reaches
    {σ : Substitution A} {seed q : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (C : CoincidenceCertificate σ seed)
    (hq : BalancedOffspring σ seed q) :
    ReachesCoincidence σ q := by
  exact C.reaches_coincidence (C.toFiniteOffspringCertificate.contains_offspring hq)


end BalancedEnumeration

end Foundations.Substitutions.Dynamics
