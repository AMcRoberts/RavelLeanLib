import Mathlib
import Foundations.RauzySubstitutionCombinatorics

/-!
# Finite escape / Condition-(F) condensation descent certificates

Abstract order-theoretic machinery, independent of any specific substitution:

* `FiniteEscape.Certificate` — proof-relevant finite-escape semantics for a
  directed graph (every non-terminal vertex strictly decreases a rank
  function along `next`, forcing termination).
* `ConditionFDescent.Certificate` — the dual-closure form used to prove a
  monotone map `dual : Set V → Set V` reaches a target `lower` set from an
  arbitrary point of `target` in finitely many steps, together with the
  "anchored"/bounded-condensation replay forms used to discharge such a
  certificate from an explicit finite forward walk, and dual-walk address
  witnesses converting a finite verified walk into the bounded descent needed for
  geometric anchored descent.

The order-theoretic termination lemma itself is elementary.  Its role in this project is
to express the finite-descent form of Minervino--Thuswaldner geometric anchored descent, and
the analogous finite balanced-pair reachability argument used in Barge--Kwapisz.
-/

namespace Foundations
namespace FiniteEscape

/-- Proof-relevant finite-escape semantics for a directed graph. -/
structure Certificate (V : Type*) where
  next : V → Set V
  terminal : V → Prop
  rank : V → ℕ
  rank_zero_terminal : ∀ v, rank v = 0 → terminal v
  decreases : ∀ v w, w ∈ next v → ¬ terminal v → rank w < rank v

def Certificate.AvoidsTerminalFor {V : Type*}
    (C : Certificate V) : ℕ → V → Prop
  | 0, _ => True
  | n + 1, v =>
      ¬ C.terminal v ∧ ∃ w, w ∈ C.next v ∧ C.AvoidsTerminalFor n w

theorem Certificate.avoiding_length_le_rank
    {V : Type*} (C : Certificate V) {n : ℕ} {v : V}
    (h : C.AvoidsTerminalFor n v) :
    n ≤ C.rank v := by
  induction n generalizing v with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      rcases h with ⟨hv, w, hvw, hw⟩
      have hwrank : C.rank w < C.rank v := C.decreases v w hvw hv
      have hn : n ≤ C.rank w := ih hw
      omega

theorem Certificate.no_avoiding_run_past_rank
    {V : Type*} (C : Certificate V) (v : V) :
    ¬ C.AvoidsTerminalFor (C.rank v + 1) v := by
  intro h
  have hle := C.avoiding_length_le_rank h
  omega

theorem Certificate.no_avoiding_run_of_uniform_bound
    {V : Type*} (C : Certificate V) (B : ℕ)
    (hB : ∀ v, C.rank v ≤ B) (v : V) :
    ¬ C.AvoidsTerminalFor (B + 1) v := by
  intro h
  have hle := C.avoiding_length_le_rank h
  have hv := hB v
  omega

theorem Certificate.rank_pos_of_nonterminal
    {V : Type*} (C : Certificate V) {v : V}
    (hv : ¬ C.terminal v) :
    0 < C.rank v := by
  by_contra h
  have hz : C.rank v = 0 := Nat.eq_zero_of_not_pos h
  exact hv (C.rank_zero_terminal v hz)

theorem Certificate.no_nonterminal_self_loop
    {V : Type*} (C : Certificate V) {v : V}
    (hv : ¬ C.terminal v) :
    v ∉ C.next v := by
  intro hloop
  have hlt := C.decreases v v hloop hv
  exact (Nat.lt_irrefl _ hlt)

structure CondensationCertificate (V S : Type*) where
  next : V → Set V
  terminal : V → Prop
  component : V → S
  height : S → ℕ
  height_zero_terminal : ∀ v, height (component v) = 0 → terminal v
  same_component_terminal : ∀ v w, w ∈ next v →
    component w = component v → terminal v
  cross_component_decreases : ∀ v w, w ∈ next v →
    component w ≠ component v → height (component w) < height (component v)

def CondensationCertificate.toCertificate
    {V S : Type*} (C : CondensationCertificate V S) : Certificate V where
  next := C.next
  terminal := C.terminal
  rank v := C.height (C.component v)
  rank_zero_terminal := C.height_zero_terminal
  decreases := by
    intro v w hvw hv
    by_cases hsame : C.component w = C.component v
    · exact False.elim (hv (C.same_component_terminal v w hvw hsame))
    · exact C.cross_component_decreases v w hvw hsame

@[simp] theorem CondensationCertificate.toCertificate_rank
    {V S : Type*} (C : CondensationCertificate V S) (v : V) :
    C.toCertificate.rank v = C.height (C.component v) := rfl

@[simp] theorem CondensationCertificate.toCertificate_terminal
    {V S : Type*} (C : CondensationCertificate V S) (v : V) :
    C.toCertificate.terminal v = C.terminal v := rfl

theorem CondensationCertificate.avoiding_length_le_height
    {V S : Type*} (C : CondensationCertificate V S)
    {n : ℕ} {v : V}
    (h : C.toCertificate.AvoidsTerminalFor n v) :
    n ≤ C.height (C.component v) := by
  exact C.toCertificate.avoiding_length_le_rank h

theorem CondensationCertificate.no_avoiding_run_past_height
    {V S : Type*} (C : CondensationCertificate V S) (v : V) :
    ¬ C.toCertificate.AvoidsTerminalFor
      (C.height (C.component v) + 1) v := by
  exact C.toCertificate.no_avoiding_run_past_rank v

end FiniteEscape
end Foundations


namespace Foundations
namespace ConditionFDescent

open Foundations.RauzySubstitutionCombinatorics
open Foundations.FiniteEscape

structure Certificate (V : Type*)
    (dual : Set V → Set V) (lower target : Set V) where
  rank : V → ℕ
  dual_mono : Monotone dual
  lower_subset_target : lower ⊆ target
  dual_target_subset : dual target ⊆ target
  rank_zero_lower : ∀ q, q ∈ target → rank q = 0 → q ∈ lower
  predecessor : ∀ q, q ∈ target → 0 < rank q →
    ∃ p, p ∈ target ∧ rank p < rank q ∧ q ∈ dual ({p} : Set V)

theorem Certificate.iterate_lower_subset_target
    {V : Type*} {dual : Set V → Set V} {lower target : Set V}
    (C : Certificate V dual lower target) :
    ∀ n : ℕ, dual^[n] lower ⊆ target := by
  intro n
  induction n with
  | zero => simpa using C.lower_subset_target
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using
        (Set.Subset.trans (C.dual_mono ih) C.dual_target_subset)

theorem Certificate.exists_finite_dual_address
    {V : Type*} {dual : Set V → Set V} {lower target : Set V}
    (C : Certificate V dual lower target)
    {q : V} (hq : q ∈ target) :
    ∃ n : ℕ, q ∈ dual^[n] lower := by
  let P : ℕ → Prop := fun r =>
    ∀ q : V, C.rank q = r → q ∈ target → ∃ n : ℕ, q ∈ dual^[n] lower
  have hP : ∀ r : ℕ, P r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro q hr hq
        by_cases hz : r = 0
        · have hzrank : C.rank q = 0 := hr.trans hz
          refine ⟨0, ?_⟩
          simpa using C.rank_zero_lower q hq hzrank
        · have hpos : 0 < C.rank q := by
            rw [hr]
            exact Nat.pos_of_ne_zero hz
          rcases C.predecessor q hq hpos with ⟨p, hp, hprank, hqp⟩
          have hprank' : C.rank p < r := by simpa [hr] using hprank
          rcases ih (C.rank p) hprank' p rfl hp with ⟨n, hpn⟩
          refine ⟨n + 1, ?_⟩
          have hsingle : ({p} : Set V) ⊆ dual^[n] lower := by
            intro y hy
            have hyp : y = p := Set.mem_singleton_iff.mp hy
            subst y
            exact hpn
          have himage : dual ({p} : Set V) ⊆ dual (dual^[n] lower) :=
            C.dual_mono hsingle
          have hq' : q ∈ dual (dual^[n] lower) := himage hqp
          simpa only [Function.iterate_succ_apply'] using hq'
  exact hP (C.rank q) q rfl hq

theorem Certificate.anchoredDescentCoverage
    {E B : Type*}
    {dual : Set (E × B) → Set (E × B)}
    {lowerFaces translationSet : Set (E × B)}
    (C : Certificate (E × B) dual lowerFaces translationSet) :
    anchoredDescentCoverage dual lowerFaces translationSet := by
  apply (anchoredDescentCoverage_iff_finite_depth dual lowerFaces translationSet).2
  intro q
  constructor
  · exact C.exists_finite_dual_address
  · rintro ⟨n, hn⟩
    exact C.iterate_lower_subset_target n hn

structure AnchoredCertificate (V : Type*)
    (dual : Set V → Set V) (lower target : Set V) where
  rank : V → ℕ
  dual_mono : Monotone dual
  lower_subset_target : lower ⊆ target
  dual_target_subset : dual target ⊆ target
  rank_zero_address : ∀ q, q ∈ target → rank q = 0 →
    ∃ n : ℕ, q ∈ dual^[n] lower
  predecessor : ∀ q, q ∈ target → 0 < rank q →
    ∃ p, p ∈ target ∧ rank p < rank q ∧ q ∈ dual ({p} : Set V)

def Certificate.toAnchored
    {V : Type*} {dual : Set V → Set V} {lower target : Set V}
    (C : Certificate V dual lower target) :
    AnchoredCertificate V dual lower target where
  rank := C.rank
  dual_mono := C.dual_mono
  lower_subset_target := C.lower_subset_target
  dual_target_subset := C.dual_target_subset
  rank_zero_address := by
    intro q hq hr
    refine ⟨0, ?_⟩
    simpa using C.rank_zero_lower q hq hr
  predecessor := C.predecessor

theorem AnchoredCertificate.iterate_lower_subset_target
    {V : Type*} {dual : Set V → Set V} {lower target : Set V}
    (C : AnchoredCertificate V dual lower target) :
    ∀ n : ℕ, dual^[n] lower ⊆ target := by
  intro n
  induction n with
  | zero => simpa using C.lower_subset_target
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using
        (Set.Subset.trans (C.dual_mono ih) C.dual_target_subset)

theorem AnchoredCertificate.exists_finite_dual_address
    {V : Type*} {dual : Set V → Set V} {lower target : Set V}
    (C : AnchoredCertificate V dual lower target)
    {q : V} (hq : q ∈ target) :
    ∃ n : ℕ, q ∈ dual^[n] lower := by
  let P : ℕ → Prop := fun r =>
    ∀ q : V, C.rank q = r → q ∈ target → ∃ n : ℕ, q ∈ dual^[n] lower
  have hP : ∀ r : ℕ, P r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro q hr hq
        by_cases hz : r = 0
        · have hzrank : C.rank q = 0 := hr.trans hz
          exact C.rank_zero_address q hq hzrank
        · have hpos : 0 < C.rank q := by
            rw [hr]
            exact Nat.pos_of_ne_zero hz
          rcases C.predecessor q hq hpos with ⟨p, hp, hprank, hqp⟩
          have hprank' : C.rank p < r := by simpa [hr] using hprank
          rcases ih (C.rank p) hprank' p rfl hp with ⟨n, hpn⟩
          refine ⟨n + 1, ?_⟩
          have hsingle : ({p} : Set V) ⊆ dual^[n] lower := by
            intro y hy
            have hyp : y = p := Set.mem_singleton_iff.mp hy
            subst y
            exact hpn
          have himage : dual ({p} : Set V) ⊆ dual (dual^[n] lower) :=
            C.dual_mono hsingle
          have hq' : q ∈ dual (dual^[n] lower) := himage hqp
          simpa only [Function.iterate_succ_apply'] using hq'
  exact hP (C.rank q) q rfl hq

theorem AnchoredCertificate.anchoredDescentCoverage
    {E B : Type*}
    {dual : Set (E × B) → Set (E × B)}
    {lowerFaces translationSet : Set (E × B)}
    (C : AnchoredCertificate (E × B) dual lowerFaces translationSet) :
    anchoredDescentCoverage dual lowerFaces translationSet := by
  apply (anchoredDescentCoverage_iff_finite_depth dual lowerFaces translationSet).2
  intro q
  constructor
  · exact C.exists_finite_dual_address
  · rintro ⟨n, hn⟩
    exact C.iterate_lower_subset_target n hn

/-- A quantitative version of the finite-address theorem.  If every rank-zero
state has a lower-face address of length at most `terminalDepth`, then a state
of escape rank `r` has an address of length at most `terminalDepth + r`.
This is the semantic form of the finite SCC/condensation diagnostics emitted by
exact Condition-(F) computations. -/
theorem AnchoredCertificate.exists_finite_dual_address_le
    {V : Type*} {dual : Set V → Set V} {lower target : Set V}
    (C : AnchoredCertificate V dual lower target)
    (terminalDepth : ℕ)
    (hterminal : ∀ q, q ∈ target → C.rank q = 0 →
      ∃ n : ℕ, n ≤ terminalDepth ∧ q ∈ dual^[n] lower)
    {q : V} (hq : q ∈ target) :
    ∃ n : ℕ, n ≤ terminalDepth + C.rank q ∧ q ∈ dual^[n] lower := by
  let P : ℕ → Prop := fun r =>
    ∀ q : V, C.rank q = r → q ∈ target →
      ∃ n : ℕ, n ≤ terminalDepth + r ∧ q ∈ dual^[n] lower
  have hP : ∀ r : ℕ, P r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro q hr hq
        by_cases hz : r = 0
        · have hzrank : C.rank q = 0 := hr.trans hz
          rcases hterminal q hq hzrank with ⟨n, hn, hmem⟩
          refine ⟨n, ?_, hmem⟩
          simpa [hz] using hn
        · have hpos : 0 < C.rank q := by
            rw [hr]
            exact Nat.pos_of_ne_zero hz
          rcases C.predecessor q hq hpos with ⟨p, hp, hprank, hqp⟩
          have hprank' : C.rank p < r := by simpa [hr] using hprank
          rcases ih (C.rank p) hprank' p rfl hp with ⟨n, hn, hpn⟩
          refine ⟨n + 1, ?_, ?_⟩
          · omega
          · have hsingle : ({p} : Set V) ⊆ dual^[n] lower := by
              intro y hy
              have hyp : y = p := Set.mem_singleton_iff.mp hy
              subst y
              exact hpn
            have himage : dual ({p} : Set V) ⊆ dual (dual^[n] lower) :=
              C.dual_mono hsingle
            have hq' : q ∈ dual (dual^[n] lower) := himage hqp
            simpa only [Function.iterate_succ_apply'] using hq'
  exact hP (C.rank q) q rfl hq

/-- If the exact escape computation also bounds the rank on the translation
set, the geometric anchored-descent address depth is uniformly bounded.  This is a
proof-relevant bridge from a finite condensation certificate to a global
finite search horizon. -/
theorem AnchoredCertificate.exists_finite_dual_address_le_global
    {V : Type*} {dual : Set V → Set V} {lower target : Set V}
    (C : AnchoredCertificate V dual lower target)
    (terminalDepth maxRank : ℕ)
    (hterminal : ∀ q, q ∈ target → C.rank q = 0 →
      ∃ n : ℕ, n ≤ terminalDepth ∧ q ∈ dual^[n] lower)
    (hrank : ∀ q, q ∈ target → C.rank q ≤ maxRank)
    {q : V} (hq : q ∈ target) :
    ∃ n : ℕ, n ≤ terminalDepth + maxRank ∧ q ∈ dual^[n] lower := by
  rcases C.exists_finite_dual_address_le terminalDepth hterminal hq with
    ⟨n, hn, hmem⟩
  exact ⟨n, hn.trans (Nat.add_le_add_left (hrank q hq) terminalDepth), hmem⟩

def AnchoredCertificate.ofFiniteEscape
    {V : Type*}
    {dual : Set V → Set V} {lower target : Set V}
    (E : FiniteEscape.Certificate V)
    (dual_mono : Monotone dual)
    (lower_subset_target : lower ⊆ target)
    (dual_target_subset : dual target ⊆ target)
    (rank_zero_address : ∀ q, q ∈ target → E.rank q = 0 →
      ∃ n : ℕ, q ∈ dual^[n] lower)
    (positive_rank_nonterminal : ∀ q, q ∈ target → 0 < E.rank q →
      ¬ E.terminal q)
    (predecessor_step : ∀ q, q ∈ target → 0 < E.rank q →
      ∃ p, p ∈ target ∧ p ∈ E.next q ∧ q ∈ dual ({p} : Set V)) :
    AnchoredCertificate V dual lower target where
  rank := E.rank
  dual_mono := dual_mono
  lower_subset_target := lower_subset_target
  dual_target_subset := dual_target_subset
  rank_zero_address := rank_zero_address
  predecessor := by
    intro q hq hrank
    rcases predecessor_step q hq hrank with ⟨p, hp, hpnext, hqdual⟩
    exact ⟨p, hp,
      E.decreases q p hpnext (positive_rank_nonterminal q hq hrank), hqdual⟩

def AnchoredCertificate.ofCondensation
    {V S : Type*}
    {dual : Set V → Set V} {lower target : Set V}
    (C : FiniteEscape.CondensationCertificate V S)
    (dual_mono : Monotone dual)
    (lower_subset_target : lower ⊆ target)
    (dual_target_subset : dual target ⊆ target)
    (height_zero_address : ∀ q, q ∈ target →
      C.height (C.component q) = 0 →
        ∃ n : ℕ, q ∈ dual^[n] lower)
    (positive_height_nonterminal : ∀ q, q ∈ target →
      0 < C.height (C.component q) → ¬ C.terminal q)
    (predecessor_step : ∀ q, q ∈ target →
      0 < C.height (C.component q) →
        ∃ p, p ∈ target ∧ p ∈ C.next q ∧
          q ∈ dual ({p} : Set V)) :
    AnchoredCertificate V dual lower target := by
  exact AnchoredCertificate.ofFiniteEscape C.toCertificate
    dual_mono lower_subset_target dual_target_subset
    height_zero_address positive_height_nonterminal predecessor_step

theorem anchoredDescentCoverage_ofCondensation
    {E B S : Type*}
    {dual : Set (E × B) → Set (E × B)}
    {lowerFaces translationSet : Set (E × B)}
    (C : FiniteEscape.CondensationCertificate (E × B) S)
    (dual_mono : Monotone dual)
    (lower_subset_target : lowerFaces ⊆ translationSet)
    (dual_target_subset : dual translationSet ⊆ translationSet)
    (height_zero_address : ∀ q, q ∈ translationSet →
      C.height (C.component q) = 0 →
        ∃ n : ℕ, q ∈ dual^[n] lowerFaces)
    (positive_height_nonterminal : ∀ q, q ∈ translationSet →
      0 < C.height (C.component q) → ¬ C.terminal q)
    (predecessor_step : ∀ q, q ∈ translationSet →
      0 < C.height (C.component q) →
        ∃ p, p ∈ translationSet ∧ p ∈ C.next q ∧
          q ∈ dual ({p} : Set (E × B))) :
    anchoredDescentCoverage dual lowerFaces translationSet := by
  exact (AnchoredCertificate.ofCondensation C dual_mono
    lower_subset_target dual_target_subset height_zero_address
    positive_height_nonterminal predecessor_step).anchoredDescentCoverage

/-- Proof-relevant payload for replaying an exact finite SCC/condensation
computation into geometric anchored descent.  Unlike a Boolean classifier, it
retains the terminal lower-face addresses and a global escape-height bound, so
Lean can recover both the theorem and an explicit search horizon. -/
structure BoundedCondensationReplay
    (V S : Type*) (dual : Set V → Set V) (lower target : Set V) where
  graph : FiniteEscape.CondensationCertificate V S
  dual_mono : Monotone dual
  lower_subset_target : lower ⊆ target
  dual_target_subset : dual target ⊆ target
  terminalDepth : ℕ
  maxHeight : ℕ
  height_le : ∀ q, q ∈ target → graph.height (graph.component q) ≤ maxHeight
  height_zero_address : ∀ q, q ∈ target →
    graph.height (graph.component q) = 0 →
      ∃ n : ℕ, n ≤ terminalDepth ∧ q ∈ dual^[n] lower
  positive_height_nonterminal : ∀ q, q ∈ target →
    0 < graph.height (graph.component q) → ¬ graph.terminal q
  predecessor_step : ∀ q, q ∈ target →
    0 < graph.height (graph.component q) →
      ∃ p, p ∈ target ∧ p ∈ graph.next q ∧ q ∈ dual ({p} : Set V)

namespace BoundedCondensationReplay

/-- Forget the quantitative fields and obtain the semantic descending
Condition-(F) certificate. -/
def toAnchored
    {V S : Type*} {dual : Set V → Set V} {lower target : Set V}
    (R : BoundedCondensationReplay V S dual lower target) :
    AnchoredCertificate V dual lower target :=
  AnchoredCertificate.ofCondensation R.graph R.dual_mono
    R.lower_subset_target R.dual_target_subset
    (fun q hq hz => by
      rcases R.height_zero_address q hq hz with ⟨n, _hn, hmem⟩
      exact ⟨n, hmem⟩)
    R.positive_height_nonterminal R.predecessor_step

/-- Every target state in a replay certificate has a dual address whose depth
is bounded by the sum of the terminal-address horizon and the maximum SCC
height. -/
theorem address_depth_le
    {V S : Type*} {dual : Set V → Set V} {lower target : Set V}
    (R : BoundedCondensationReplay V S dual lower target)
    {q : V} (hq : q ∈ target) :
    ∃ n : ℕ, n ≤ R.terminalDepth + R.maxHeight ∧ q ∈ dual^[n] lower := by
  let C := R.toAnchored
  have hterminal : ∀ q, q ∈ target → C.rank q = 0 →
      ∃ n : ℕ, n ≤ R.terminalDepth ∧ q ∈ dual^[n] lower := by
    intro q hq hz
    exact R.height_zero_address q hq hz
  have hrank : ∀ q, q ∈ target → C.rank q ≤ R.maxHeight := by
    intro q hq
    exact R.height_le q hq
  exact C.exists_finite_dual_address_le_global
    R.terminalDepth R.maxHeight hterminal hrank hq

/-- The replay certificate proves geometric anchored descent itself. -/
theorem anchoredDescentCoverage
    {E B S : Type*}
    {dual : Set (E × B) → Set (E × B)}
    {lowerFaces translationSet : Set (E × B)}
    (R : BoundedCondensationReplay (E × B) S dual lowerFaces translationSet) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      dual lowerFaces translationSet :=
  R.toAnchored.anchoredDescentCoverage

end BoundedCondensationReplay

end ConditionFDescent
end Foundations

namespace Foundations
namespace ConditionFDescent

/-- A forward walk for a set-valued dual substitution.  The list stores the
successive states after `start`; every entry is required to lie in the dual
image of the singleton previous state. -/
def DualWalk {V : Type*} (dual : Set V → Set V) : V → List V → Prop
  | _, [] => True
  | q, r :: rs => r ∈ dual ({q} : Set V) ∧ DualWalk dual r rs

namespace DualWalk

/-- Endpoint of a finite dual walk. -/
def endpoint {V : Type*} : V → List V → V
  | q, [] => q
  | _, r :: rs => endpoint r rs

/-- **A checked finite graph path is an actual dual address.**  If the start
state belongs to `lower` and every listed transition is a true singleton dual
transition, monotonicity promotes the endpoint to the corresponding iterate
of `lower`. -/
theorem endpoint_mem_iterate
    {V : Type*} {dual : Set V → Set V} (hmono : Monotone dual)
    {lower : Set V} {start : V} {tail : List V}
    (hstart : start ∈ lower) (hwalk : DualWalk dual start tail) :
    endpoint start tail ∈ dual^[tail.length] lower := by
  induction tail generalizing start lower with
  | nil =>
      simpa [endpoint]
  | cons r rs ih =>
      rcases hwalk with ⟨hr, hrest⟩
      have hsingle : ({start} : Set V) ⊆ lower := by
        intro x hx
        have hx' : x = start := Set.mem_singleton_iff.mp hx
        subst x
        exact hstart
      have hr' : r ∈ dual lower := (hmono hsingle) hr
      have hih := ih (start := r) (lower := dual lower) hr' hrest
      simpa only [endpoint, List.length_cons, Function.iterate_succ_apply] using hih

end DualWalk

/-- Proof-relevant finite dual address serialized exactly as an initial
lower-face state followed by a checked list of one-step successor states. -/
structure DualAddressWitness
    {V : Type*} (dual : Set V → Set V) (lower : Set V) (q : V) where
  start : V
  tail : List V
  start_mem : start ∈ lower
  walk : DualWalk dual start tail
  endpoint_eq : DualWalk.endpoint start tail = q

namespace DualAddressWitness

/-- Replay a serialized address into the semantic dual iterate. -/
theorem mem_iterate
    {V : Type*} {dual : Set V → Set V} {lower : Set V} {q : V}
    (W : DualAddressWitness dual lower q) (hmono : Monotone dual) :
    q ∈ dual^[W.tail.length] lower := by
  have h := DualWalk.endpoint_mem_iterate hmono W.start_mem W.walk
  simpa only [W.endpoint_eq] using h

end DualAddressWitness

/-- A finite dual address carrying an externally checked global depth bound.
This is the exact object emitted by shortest-path/SCC diagnostics. -/
structure BoundedDualAddressWitness
    {V : Type*} (dual : Set V → Set V) (lower : Set V)
    (q : V) (maxDepth : ℕ) extends DualAddressWitness dual lower q where
  depth_le : tail.length ≤ maxDepth

namespace BoundedDualAddressWitness

/-- A bounded serialized walk supplies precisely the proposition expected by
`BoundedCondensationReplay.height_zero_address`. -/
theorem exists_mem_iterate_le
    {V : Type*} {dual : Set V → Set V} {lower : Set V}
    {q : V} {maxDepth : ℕ}
    (W : BoundedDualAddressWitness dual lower q maxDepth)
    (hmono : Monotone dual) :
    ∃ n : ℕ, n ≤ maxDepth ∧ q ∈ dual^[n] lower := by
  exact ⟨W.tail.length, W.depth_le, W.toDualAddressWitness.mem_iterate hmono⟩

end BoundedDualAddressWitness

/-- Turn proof-relevant shortest terminal walks directly into the terminal
address field required by a condensation replay.  This is deliberately a
standalone theorem so an exact graph dump need only provide states, edges and
length bounds; no iterate arithmetic has to be reconstructed by hand. -/
theorem height_zero_address_of_bounded_walks
    {V S : Type*} {dual : Set V → Set V} {lower target : Set V}
    (graph : Foundations.FiniteEscape.CondensationCertificate V S)
    (hmono : Monotone dual) (terminalDepth : ℕ)
    (walk : ∀ q, q ∈ target → graph.height (graph.component q) = 0 →
      BoundedDualAddressWitness dual lower q terminalDepth) :
    ∀ q, q ∈ target → graph.height (graph.component q) = 0 →
      ∃ n : ℕ, n ≤ terminalDepth ∧ q ∈ dual^[n] lower := by
  intro q hq hz
  exact (walk q hq hz).exists_mem_iterate_le hmono

end ConditionFDescent
end Foundations
