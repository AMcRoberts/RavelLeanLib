import Mathlib
import Foundations.WordSubstitution
import Foundations.WordCombinatorics
import Foundations.Substitutions.Dynamics.BargeKwapiszCore
import Foundations.Substitutions.Dynamics.CoincidenceWitness
import Foundations.Substitutions.Dynamics.FiniteStrand
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
open Foundations
open Foundations.WordSubstitution
open Foundations.WordCombinatorics
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators

namespace Foundations.Substitutions.Dynamics.CoincidenceGrowth

/-! A finite strong-coincidence witness can be substituted further to produce a common
contiguous block at higher levels.  This file proves the occurrence-preservation and
inflation lemmas needed to pass from a local prefix coincidence to common substituted
blocks, following the standard substitution-dynamics use of strong coincidence. -/

open Foundations.WordSubstitution
open Foundations.WordCombinatorics

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Contiguous occurrence written with explicit prefix and suffix witnesses. -/
def WordOccurs (u w : List A) : Prop :=
  ∃ pre suf : List A, w = pre ++ u ++ suf

namespace WordOccurs

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- A member of a word gives a singleton contiguous occurrence. -/
theorem singleton_of_mem {a : A} {w : List A} (ha : a ∈ w) :
    WordOccurs [a] w := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨[], w, by simp⟩
      · rcases ih ha with ⟨pre, suf, hpre⟩
        refine ⟨b :: pre, suf, ?_⟩
        simp only [List.cons_append]
        rw [hpre]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- Substitution preserves contiguous occurrence and substitutes the whole
occurring block, not just one selected letter. -/
theorem substitute (σ : Substitution A) {u w : List A}
    (h : WordOccurs u w) :
    WordOccurs (substituteWord σ u) (substituteWord σ w) := by
  rcases h with ⟨pre, suf, rfl⟩
  refine ⟨substituteWord σ pre, substituteWord σ suf, ?_⟩
  simp only [substituteWord_append, List.append_assoc]

/-- Every iterated substitution preserves an occurrence. -/
theorem iterate (σ : Substitution A) {u w : List A}
    (h : WordOccurs u w) :
    ∀ n : ℕ, WordOccurs (sIterWord σ n u) (sIterWord σ n w)
  | 0 => by simpa [sIterWord] using h
  | n + 1 => by
      rw [sIterWord_succ, sIterWord_succ]
      simpa [substituteWord] using (iterate σ h n).substitute σ

end WordOccurs

/-- The word component of strand inflation is exactly ordinary iterated word
substitution. -/
theorem iterateStrand_word_eq_sIterWord
    (σ : Substitution A) (n : ℕ) (γ : FiniteStrand A) :
    (iterateStrand σ n γ).word = sIterWord σ n γ.word := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Foundations.Substitutions.Dynamics.CoincidenceWitness.iterateStrand_succ]
      change substituteWord σ (iterateStrand σ n γ).word = _
      rw [ih, sIterWord_succ]
      rfl

omit [Nonempty A] in
/-- A common labelled edge exposes a letter which occurs in both underlying
finite strand words. -/
theorem common_letter_of_sharesEdge
    {γ η : FiniteStrand A} (h : γ.SharesEdge η) :
    ∃ a : A, WordOccurs [a] γ.word ∧ WordOccurs [a] η.word := by
  rcases h with ⟨k, l, e, hk, hl⟩
  have hklt : k < γ.word.length := by
    unfold FiniteStrand.edgeAt at hk
    split at hk <;> simp_all
  have hllt : l < η.word.length := by
    unfold FiniteStrand.edgeAt at hl
    split at hl <;> simp_all
  have hlabel : γ.word[k] = η.word[l] := by
    unfold FiniteStrand.edgeAt at hk hl
    rw [dif_pos hklt] at hk
    rw [dif_pos hllt] at hl
    simp only [Option.some.injEq] at hk hl
    exact congrArg LabeledEdge.label (hk.trans hl.symm)
  refine ⟨γ.word[k], WordOccurs.singleton_of_mem (List.getElem_mem ..), ?_⟩
  apply WordOccurs.singleton_of_mem
  rw [hlabel]
  exact List.getElem_mem ..

/-- **A coincidence inflates to a common substituted block at every later
level.**  This is the source-paper strengthening of mere edge persistence:
the two inflated strands contain the same block `σ^n(a)` for one common
coincidence letter `a`. -/
theorem common_inflated_block_of_sharesEdge
    (σ : Substitution A) {γ η : FiniteStrand A}
    (h : γ.SharesEdge η) :
    ∃ a : A, ∀ n : ℕ,
      WordOccurs (sIterWord σ n [a]) (iterateStrand σ n γ).word ∧
      WordOccurs (sIterWord σ n [a]) (iterateStrand σ n η).word := by
  obtain ⟨a, hγ, hη⟩ := common_letter_of_sharesEdge h
  refine ⟨a, fun n => ?_⟩
  rw [iterateStrand_word_eq_sIterWord, iterateStrand_word_eq_sIterWord]
  exact ⟨WordOccurs.iterate σ hγ n, WordOccurs.iterate σ hη n⟩

/-- Eventual coincidence therefore produces a common substituted block after
all sufficiently many further inflations. -/
theorem common_blocks_of_eventualCoincidence
    (σ : Substitution A)
    {γ η : FiniteStrand A}
    (h : EventuallyEdgeCoincident σ γ η) :
    ∃ n₀ : ℕ, ∃ a : A, ∀ m : ℕ,
      WordOccurs (sIterWord σ m [a])
        (iterateStrand σ (m + n₀) γ).word ∧
      WordOccurs (sIterWord σ m [a])
        (iterateStrand σ (m + n₀) η).word := by
  rcases h with ⟨n₀, hn₀⟩
  obtain ⟨a, ha⟩ := common_inflated_block_of_sharesEdge σ hn₀
  refine ⟨n₀, a, fun m => ?_⟩
  have hγ : iterateStrand σ (m + n₀) γ =
      iterateStrand σ m (iterateStrand σ n₀ γ) := by
    show (substituteStrand σ)^[m + n₀] γ =
      (substituteStrand σ)^[m] ((substituteStrand σ)^[n₀] γ)
    rw [Function.iterate_add_apply]
  have hη : iterateStrand σ (m + n₀) η =
      iterateStrand σ m (iterateStrand σ n₀ η) := by
    show (substituteStrand σ)^[m + n₀] η =
      (substituteStrand σ)^[m] ((substituteStrand σ)^[n₀] η)
    rw [Function.iterate_add_apply]
  rw [hγ, hη]
  exact ha m



open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.WordCombinatorics

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Iterated substitution is a monoid morphism on words. -/
theorem sIterWord_append (σ : Substitution A) (n : ℕ)
    (u v : List A) :
    sIterWord σ n (u ++ v) = sIterWord σ n u ++ sIterWord σ n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sIterWord_succ, ih, sIterWord_succ, sIterWord_succ]
      simp

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- Applying `m` further word substitutions after `n` letter substitutions is
letter substitution to depth `n+m`. -/
theorem sIterWord_substituteIterate
    (σ : Substitution A) (m n : ℕ) (a : A) :
    sIterWord σ m (substituteIterate σ n a) =
      substituteIterate σ (n + m) a := by
  rw [substituteIterate_eq_iterate, substituteIterate_eq_iterate]
  change (fun w => substituteWord σ w)^[m]
      ((fun w => substituteWord σ w)^[n] [a]) =
    (fun w => substituteWord σ w)^[n + m] [a]
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- Equal Parikh vectors stay equal under every further substitution. -/
theorem parikh_sIterWord_eq_of_eq
    (σ : Substitution A) {u v : List A}
    (h : parikh u = parikh v) :
    ∀ n : ℕ, parikh (sIterWord σ n u) = parikh (sIterWord σ n v)
  | 0 => by simpa [sIterWord] using h
  | n + 1 => by
      rw [sIterWord_succ, sIterWord_succ]
      change parikh (substituteWord σ (sIterWord σ n u)) =
        parikh (substituteWord σ (sIterWord σ n v))
      rw [parikh_substituteWord_eq_mulVec, parikh_substituteWord_eq_mulVec,
        parikh_sIterWord_eq_of_eq σ h n]

/-- Two words containing the same contiguous block, with matching abelianized
prefixes or matching abelianized suffixes.  This is the exact symbolic
configuration that a strong coincidence creates. -/
structure AlignedCommonBlock (left right : List A) where
  block : List A
  leftPre : List A
  leftSuffix : List A
  rightPre : List A
  rightSuffix : List A
  left_eq : left = leftPre ++ block ++ leftSuffix
  right_eq : right = rightPre ++ block ++ rightSuffix
  aligned : parikh leftPre = parikh rightPre ∨
    parikh leftSuffix = parikh rightSuffix

/-- A valid displayed strong-coincidence witness inflates to an aligned common
block at every later depth.  The common block is the entire word `σ^m(i)`, not
only one surviving edge. -/
def displayedWitness_inflates_to_aligned_common_block
    {σ : Substitution A}
    {W : FiniteAdelicCarrier.Executable.StrongCoincidenceWitnessData A}
    (hW : W.Valid σ) (m : ℕ) :
    AlignedCommonBlock
      (substituteIterate σ (W.depth + m) W.leftParent)
      (substituteIterate σ (W.depth + m) W.rightParent) := by
  refine {
    block := sIterWord σ m [W.commonLetter]
    leftPre := sIterWord σ m W.leftPre
    leftSuffix := sIterWord σ m W.leftSuffix
    rightPre := sIterWord σ m W.rightPre
    rightSuffix := sIterWord σ m W.rightSuffix
    left_eq := ?_
    right_eq := ?_
    aligned := ?_ }
  · rw [← sIterWord_substituteIterate σ m W.depth W.leftParent, hW.1]
    rw [sIterWord_append, sIterWord_append]
  · rw [← sIterWord_substituteIterate σ m W.depth W.rightParent, hW.2.1]
    rw [sIterWord_append, sIterWord_append]
  · rcases hW.2.2 with hpre | hsuf
    · left
      exact parikh_sIterWord_eq_of_eq σ hpre m
    · right
      exact parikh_sIterWord_eq_of_eq σ hsuf m

/-- The common block in the inflated witness has exactly the length of the
`m`-fold substituted coincidence letter.  Any independent growth theorem for
that substitution therefore turns the displayed witness into arbitrarily long
coalesced windows without another coincidence search. -/
theorem displayedWitness_commonBlock_length
    {σ : Substitution A}
    {W : FiniteAdelicCarrier.Executable.StrongCoincidenceWitnessData A}
    (hW : W.Valid σ) (m : ℕ) :
    (displayedWitness_inflates_to_aligned_common_block hW m).block.length =
      (sIterWord σ m [W.commonLetter]).length := by
  rfl


end Foundations.Substitutions.Dynamics.CoincidenceGrowth
