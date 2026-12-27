import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics.FiniteEdgeCoincidence
import Foundations.NaturalExtensionDynamics
import Foundations.RauzySubstitutionCombinatorics

namespace Foundations.Substitutions.Dynamics
namespace CoincidenceWitness

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.LevelNaturality

variable {A : Type*} [Fintype A] [DecidableEq A]

@[simp] theorem iterateStrand_succ (σ : Substitution A) (n : ℕ)
    (γ : FiniteStrand A) :
    iterateStrand σ (n + 1) γ =
      substituteStrand σ (iterateStrand σ n γ) := by
  simp [iterateStrand, Function.iterate_succ_apply']

/-- Proof-relevant prefix strong-coincidence data in the standard Rauzy/Arnoux--Ito
form: two substitution iterates contain the same terminal letter after prefixes with
equal abelianization.  Storing the decompositions and Parikh equality makes a computed
coincidence witness directly usable as a proof of the mathematical condition. -/
structure Prefix (σ : Substitution A) (a b : A) where
  depth : ℕ
  terminal : A
  leftA : List A
  rightA : List A
  leftB : List A
  rightB : List A
  firstDecomp :
    substituteIterate σ depth a = leftA ++ (terminal :: rightA)
  secondDecomp :
    substituteIterate σ depth b = leftB ++ (terminal :: rightB)
  equalPrefixParikh : parikh leftA = parikh leftB

/-- The order-one positive strong-coincidence condition, stated directly with
the Foundations substitution and Parikh APIs. -/
def PositiveOrderOne (σ : Substitution A) (a b : A) : Prop :=
  ∃ k : ℕ, ∃ (ha : k < (σ a).length) (hb : k < (σ b).length),
    (σ a)[k] = (σ b)[k] ∧
      parikh ((σ a).take k) = parikh ((σ b).take k)

/-- Positive strong coincidence for every pair of letters, allowing the
coincidence to occur after a pair-dependent substitution iterate. -/
def PositiveAll (σ : Substitution A) : Prop :=
  ∀ a b : A, ∃ n : ℕ,
    PositiveOrderOne (substituteIterate σ n) a b

/-- The simple finite strand carried by a word and based at the origin. -/
def wordStrand (w : List A) : FiniteStrand A :=
  ⟨0, w⟩

@[simp] theorem wordStrand_word (w : List A) :
    (wordStrand w).word = w := rfl

@[simp] theorem wordStrand_vertex (w : List A) (k : ℕ) :
    (wordStrand w).vertex k = wordVector (w.take k) := by
  funext a
  simp [wordStrand, FiniteStrand.vertex]

omit [Fintype A] in
/-- Equal Parikh vectors are exactly equality of the corresponding lattice
positions. -/
theorem wordVector_eq_of_parikh_eq
    {u v : List A} (h : parikh u = parikh v) :
    wordVector u = wordVector v := by
  funext a
  show (parikh u a : ℤ) = (parikh v a : ℤ)
  exact_mod_cast congrFun h a

/-- A proof-relevant prefix certificate produces an actual common labeled
edge in the Barge--Kwapisz finite-strand model. -/
theorem Prefix.sharesEdge
    {σ : Substitution A} {a b : A}
    (w : Prefix σ a b) :
    (wordStrand (substituteIterate σ w.depth a)).SharesEdge
      (wordStrand (substituteIterate σ w.depth b)) := by
  let k := w.leftA.length
  let l := w.leftB.length
  let e : LabeledEdge A :=
    ⟨wordVector w.leftA, w.terminal⟩
  refine ⟨k, l, e, ?_, ?_⟩
  · unfold FiniteStrand.edgeAt
    have hk : k < (substituteIterate σ w.depth a).length := by
      rw [w.firstDecomp]
      simp [k]
    have htake :
        (substituteIterate σ w.depth a).take k = w.leftA := by
      rw [w.firstDecomp]
      simp [k]
    have hget :
        (substituteIterate σ w.depth a)[k] = w.terminal := by
      simp only [w.firstDecomp, k, List.getElem_append_right, le_refl,
        Nat.sub_self, List.getElem_cons_zero]
    simp [hk, e, k, wordStrand_vertex, htake, hget]
  · unfold FiniteStrand.edgeAt
    have hl : l < (substituteIterate σ w.depth b).length := by
      rw [w.secondDecomp]
      simp [l]
    have htake :
        (substituteIterate σ w.depth b).take l = w.leftB := by
      rw [w.secondDecomp]
      simp [l]
    have hget :
        (substituteIterate σ w.depth b)[l] = w.terminal := by
      simp only [w.secondDecomp, l, List.getElem_append_right, le_refl,
        Nat.sub_self, List.getElem_cons_zero]
    simp [hl, e, l, wordStrand_vertex, htake, hget]
    exact wordVector_eq_of_parikh_eq w.equalPrefixParikh.symm

/-- The direct order-one predicate has the same geometric consequence: its
common indexed letter is a common labeled edge because the preceding Parikh
vectors put both edges at the same lattice vertex. -/
theorem positiveOrderOne_sharesEdge
    {σ : Substitution A} {a b : A}
    (h : PositiveOrderOne σ a b) :
    (wordStrand (σ a)).SharesEdge (wordStrand (σ b)) := by
  rcases h with ⟨k, ha, hb, hletter, hparikh⟩
  let e : LabeledEdge A :=
    ⟨wordVector ((σ a).take k), (σ a)[k]⟩
  refine ⟨k, k, e, ?_, ?_⟩
  · simp [FiniteStrand.edgeAt, ha, e, wordStrand_vertex]
  · simp [FiniteStrand.edgeAt, hb, e, wordStrand_vertex]
    constructor
    · exact wordVector_eq_of_parikh_eq hparikh.symm
    · exact hletter.symm

/-- Iterating strand substitution on a one-letter strand gives exactly the
origin-based strand of the corresponding substitution iterate. -/
theorem iterateStrand_singleton
    (σ : Substitution A) (n : ℕ) (a : A) :
    iterateStrand σ n (wordStrand [a]) =
      wordStrand (substituteIterate σ n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterateStrand_succ, ih]
      ext <;> simp [wordStrand, substituteStrand, substituteIterate,
        incidenceMatrixInt]

/-- Positive strong coincidence for all letters supplies the exact eventual
edge-coincidence relation consumed by the Barge coincidence development. -/
theorem positiveAll_eventuallyEdgeCoincident
    (σ : Substitution A) (h : PositiveAll σ) (a b : A) :
    EventuallyEdgeCoincident σ (wordStrand [a]) (wordStrand [b]) := by
  rcases h a b with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [iterateStrand_singleton, iterateStrand_singleton]
  exact positiveOrderOne_sharesEdge hn

/-- Sharing a labeled edge gives an exact equation for the difference of the
two strand basepoints in terms of the two prefixes ending at that edge.  The
index bounds are proof-relevant binders, so the label equality is genuinely
well-typed rather than relying on elaborator inference from a conjunction. -/
theorem base_sub_eq_prefix_difference_of_sharesEdge
    {γ η : FiniteStrand A}
    (h : γ.SharesEdge η) :
    ∃ k l, ∃ hk : k < γ.word.length, ∃ hl : l < η.word.length,
      γ.word[k]'hk = η.word[l]'hl ∧
      γ.base - η.base =
        wordVector (η.word.take l) - wordVector (γ.word.take k) := by
  rcases h with ⟨k, l, e, hk, hl⟩
  have hklt : k < γ.word.length := by
    unfold FiniteStrand.edgeAt at hk
    split at hk
    · assumption
    · cases hk
  have hllt : l < η.word.length := by
    unfold FiniteStrand.edgeAt at hl
    split at hl
    · assumption
    · cases hl
  have hedge :
      LabeledEdge.mk (γ.vertex k) (γ.word[k]'hklt) =
        LabeledEdge.mk (η.vertex l) (η.word[l]'hllt) := by
    unfold FiniteStrand.edgeAt at hk hl
    rw [dif_pos hklt] at hk
    rw [dif_pos hllt] at hl
    simp only [Option.some.injEq] at hk hl
    exact hk.trans hl.symm
  have hv : γ.vertex k = η.vertex l :=
    congrArg LabeledEdge.start hedge
  have hlabel : γ.word[k]'hklt = η.word[l]'hllt :=
    congrArg LabeledEdge.label hedge
  refine ⟨k, l, hklt, hllt, hlabel, ?_⟩
  have hv' :
      γ.base + wordVector (γ.word.take k) =
        η.base + wordVector (η.word.take l) := by
    simpa [FiniteStrand.vertex] using hv
  funext a
  have ha := congrFun hv' a
  dsimp at ha ⊢
  omega

/-- The basepoint of an inflated strand is the exact iterated incidence image
of its original basepoint. -/
theorem iterateStrand_base
    (σ : Substitution A) (n : ℕ) (γ : FiniteStrand A) :
    (iterateStrand σ n γ).base =
      LevelNaturality.advance (incidenceMatrixInt σ) n γ.base := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [iterateStrand_succ]
      simp only [substituteStrand]
      rw [ih]
      rfl

/-- Therefore eventual geometric coincidence gives an exact prefix
displacement after some incidence iterate.  This is the hard source equation
that the legality/return theorem must absorb into `Σ`. -/
theorem advance_base_difference_eq_prefix_difference_of_eventualCoincidence
    (σ : Substitution A)
    {γ η : FiniteStrand A}
    (h : EventuallyEdgeCoincident σ γ η) :
    ∃ n k l,
      ∃ hk : k < (iterateStrand σ n γ).word.length,
      ∃ hl : l < (iterateStrand σ n η).word.length,
      (iterateStrand σ n γ).word[k]'hk =
        (iterateStrand σ n η).word[l]'hl ∧
      LevelNaturality.advance (incidenceMatrixInt σ) n
          (γ.base - η.base) =
        wordVector ((iterateStrand σ n η).word.take l) -
          wordVector ((iterateStrand σ n γ).word.take k) := by
  rcases h with ⟨n, hn⟩
  rcases base_sub_eq_prefix_difference_of_sharesEdge hn with
    ⟨k, l, hk, hl, hlabel, hbase⟩
  refine ⟨n, k, l, hk, hl, hlabel, ?_⟩
  rw [LevelNaturality.advance_sub]
  rw [← iterateStrand_base σ n γ, ← iterateStrand_base σ n η]
  exact hbase

end CoincidenceWitness
end Foundations.Substitutions.Dynamics
