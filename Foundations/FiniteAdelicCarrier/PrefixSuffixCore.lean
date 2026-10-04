import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics.FiniteStrand

namespace Foundations
namespace FiniteAdelicCarrier.Executable

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics

variable {A : Type*} [Fintype A] [DecidableEq A]
/-- One literal occurrence in a substitution word.  `parent` is the letter
whose image is being read, `letter` is the occurrence at this edge, and
`pre/suffix` retain the exact word decomposition. -/
structure PrefixSuffixStep (A : Type*) where
  parent : A
  letter : A
  pre : List A
  suffix : List A
  deriving DecidableEq

/-- Enumerate all occurrences in one word while carrying the already-read
prefix.  This is structural recursion on the unread suffix. -/
def wordSteps (parent : A) (pre : List A) : List A → List (PrefixSuffixStep A)
  | [] => []
  | a :: tail =>
      { parent := parent, letter := a, pre := pre, suffix := tail } ::
        wordSteps parent (pre ++ [a]) tail

omit [Fintype A] [DecidableEq A] in
@[simp] theorem wordSteps_nil (parent : A) (pre : List A) :
    wordSteps parent pre [] = [] := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem wordSteps_cons (parent a : A) (pre tail : List A) :
    wordSteps parent pre (a :: tail) =
      { parent := parent, letter := a, pre := pre, suffix := tail } ::
        wordSteps parent (pre ++ [a]) tail := rfl

omit [Fintype A] [DecidableEq A] in
/-- Every enumerated occurrence remembers the parent that generated it. -/
theorem mem_wordSteps_parent
    (parent : A) (pre w : List A) {e : PrefixSuffixStep A}
    (he : e ∈ wordSteps parent pre w) :
    e.parent = parent := by
  induction w generalizing pre with
  | nil => simp at he
  | cons a tail ih =>
      simp only [wordSteps_cons, List.mem_cons] at he
      rcases he with hhead | htail
      · subst e
        rfl
      · exact ih (pre ++ [a]) htail

omit [Fintype A] [DecidableEq A] in
/-- Every enumerated occurrence carries an exact prefix/letter/suffix
factorization of the word it came from. -/
theorem mem_wordSteps_decomposition
    (parent : A) (pre w : List A) {e : PrefixSuffixStep A}
    (he : e ∈ wordSteps parent pre w) :
    pre ++ w = e.pre ++ [e.letter] ++ e.suffix := by
  induction w generalizing pre with
  | nil => simp at he
  | cons a tail ih =>
      simp only [wordSteps_cons, List.mem_cons] at he
      rcases he with hhead | htail
      · subst e
        simp [List.append_assoc]
      · have h := ih (pre ++ [a]) htail
        simpa [List.append_assoc] using h

/-- The finite prefix--suffix transition table of a substitution.  Unlike the
set-valued `executablePrefixSuffixEdges` interface in the general library,
this is an actual finite list that a constructor can traverse. -/
def substitutionSteps (alphabet : List A) (σ : Substitution A) :
    List (PrefixSuffixStep A) :=
  alphabet.flatMap (fun parent => wordSteps parent [] (σ parent))

omit [Fintype A] [DecidableEq A] in
/-- A generated transition really is an occurrence in the corresponding
substitution word. -/
theorem mem_substitutionSteps_decomposition
    (alphabet : List A) (σ : Substitution A) {e : PrefixSuffixStep A}
    (he : e ∈ substitutionSteps alphabet σ) :
    σ e.parent = e.pre ++ [e.letter] ++ e.suffix := by
  unfold substitutionSteps at he
  rw [List.mem_flatMap] at he
  rcases he with ⟨parent, _hparent, he⟩
  have hp : e.parent = parent :=
    mem_wordSteps_parent parent [] (σ parent) he
  have hd := mem_wordSteps_decomposition parent [] (σ parent) he
  simpa [hp] using hd

/-- Explicit certified alphabet enumeration for the constructor.  The list is
part of the input data rather than being recovered from `Fintype` by an opaque
choice of ordering. -/
structure AlphabetTable (A : Type*) where
  letters : List A
  nodup : letters.Nodup
  complete : ∀ a : A, a ∈ letters

/-- Certified transition table obtained from an explicit complete alphabet. -/
def AlphabetTable.steps (T : AlphabetTable A) (σ : Substitution A) :
    List (PrefixSuffixStep A) :=
  substitutionSteps T.letters σ

omit [Fintype A] [DecidableEq A] in
/-- Every transition emitted through the certified alphabet interface has the
literal substitution-word decomposition recorded in the edge. -/
theorem AlphabetTable.mem_steps_decomposition
    (T : AlphabetTable A) (σ : Substitution A) {e : PrefixSuffixStep A}
    (he : e ∈ T.steps σ) :
    σ e.parent = e.pre ++ [e.letter] ++ e.suffix :=
  mem_substitutionSteps_decomposition T.letters σ he


omit [Fintype A] [DecidableEq A] in
/-- Structural converse to `mem_wordSteps_decomposition`: every literal
prefix/letter/suffix decomposition occurs in the executable occurrence list.
This is the finite-exhaustiveness lemma needed to replace proposition-valued
edge quantification by the certified finite edge table. -/
theorem mem_wordSteps_of_decomposition
    (parent : A) (acc pre : List A) (letter : A) (suffix : List A) :
    ({ parent := parent, letter := letter,
       pre := acc ++ pre, suffix := suffix } : PrefixSuffixStep A) ∈
      wordSteps parent acc (pre ++ [letter] ++ suffix) := by
  induction pre generalizing acc with
  | nil => simp [wordSteps]
  | cons a tail ih =>
      simp only [List.cons_append, wordSteps_cons, List.mem_cons]
      right
      simpa [List.append_assoc] using ih (acc ++ [a])
end FiniteAdelicCarrier.Executable
end Foundations
