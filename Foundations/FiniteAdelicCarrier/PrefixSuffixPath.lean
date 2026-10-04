import Mathlib
import Foundations.FiniteAdelicCarrier.PrefixSuffixCore
import Foundations.Substitutions.Dynamics.FiniteStrand

namespace Foundations
namespace FiniteAdelicCarrier.Executable

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics

variable {A : Type*} [Fintype A] [DecidableEq A]
def PrefixSuffixStep.digit (e : PrefixSuffixStep A) : StrandLattice A :=
  wordVector e.pre

/-- The same digit viewed at a requested finite residue precision.  It is
recomputed from the integer digit and hence cannot disagree with it. -/
def PrefixSuffixStep.Valid (σ : Substitution A) (e : PrefixSuffixStep A) : Prop :=
  σ e.parent = e.pre ++ [e.letter] ++ e.suffix

omit [Fintype A] [DecidableEq A] in
/-- Every occurrence emitted by the cheap one-level inspection enumerator is a
valid transcribed step.  No recursive path search is involved. -/
theorem mem_substitutionSteps_valid
    (alphabet : List A) (σ : Substitution A) {e : PrefixSuffixStep A}
    (he : e ∈ substitutionSteps alphabet σ) :
    e.Valid σ :=
  mem_substitutionSteps_decomposition alphabet σ he

/-- Every proposition-valid prefix--suffix edge is present in the certified
finite transition table.  Thus the exact `Q(b)` recursion has a genuinely
finite branch alphabet; no hidden infinite edge family survives in the MT
completion theorem. -/
theorem AlphabetTable.valid_mem_steps
    (T : AlphabetTable A) (σ : Substitution A) (e : PrefixSuffixStep A)
    (he : e.Valid σ) : e ∈ T.steps σ := by
  unfold PrefixSuffixStep.Valid at he
  unfold AlphabetTable.steps substitutionSteps
  rw [List.mem_flatMap]
  refine ⟨e.parent, T.complete e.parent, ?_⟩
  rw [he]
  simpa using
    (mem_wordSteps_of_decomposition e.parent [] e.pre e.letter e.suffix)


/-- Two explicitly supplied consecutive steps are graph-compatible exactly
when the occurrence letter of the first is the parent expanded by the second.
This is a proposition to be proved for a chosen path, not a search procedure. -/
def PrefixSuffixStep.Compatible
    (e₀ e₁ : PrefixSuffixStep A) : Prop :=
  e₀.letter = e₁.parent

/-- Validity predicate for an explicitly supplied finite prefix--suffix path.
It checks the recorded substitution decomposition at every step and the graph
incidence between consecutive steps.  It performs no path enumeration. -/
def PrefixSuffixPathValid (σ : Substitution A) :
    List (PrefixSuffixStep A) → Prop
  | [] => True
  | e :: tail =>
      e.Valid σ ∧
        match tail with
        | [] => True
        | e' :: _ => e.Compatible e' ∧ PrefixSuffixPathValid σ tail

omit [Fintype A] [DecidableEq A] in
@[simp] theorem prefixSuffixPathValid_singleton
    (σ : Substitution A) (e : PrefixSuffixStep A) :
    PrefixSuffixPathValid σ [e] ↔ e.Valid σ := by
  simp [PrefixSuffixPathValid]

omit [Fintype A] [DecidableEq A] in
/-- A two-step path certificate decomposes into exactly the local facts one
would inspect in a printed witness: first occurrence, graph adjacency, second
occurrence. -/
theorem prefixSuffixPathValid_pair
    (σ : Substitution A) (e₀ e₁ : PrefixSuffixStep A) :
    PrefixSuffixPathValid σ [e₀, e₁] ↔
      e₀.Valid σ ∧ e₀.Compatible e₁ ∧ e₁.Valid σ := by
  simp [PrefixSuffixPathValid]

omit [Fintype A] [DecidableEq A] in
/-- Every step of a valid finite prefix–suffix path is itself a legal
substitution occurrence, not merely the head. -/
theorem PrefixSuffixPathValid.mem_valid {σ : Substitution A} :
    ∀ {l : List (PrefixSuffixStep A)}, PrefixSuffixPathValid σ l →
      ∀ e ∈ l, e.Valid σ
  | [], _, e, he => absurd he (by simp)
  | [e0], hv, e, he => by
      simp only [List.mem_singleton] at he
      subst he
      exact hv.1
  | e0 :: e1 :: tail, hv, e, he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact hv.1
      · exact PrefixSuffixPathValid.mem_valid hv.2.2 e he'

/-- Exact integer address numerator of an explicitly supplied finite Rauzy
path.  The path itself is data obtained from inspection (or from the eventual
front-end constructor); Lean does not enumerate all paths looking for a proof
witness. -/
def pathLatticeAddress (σ : Substitution A) :
    List (PrefixSuffixStep A) → StrandLattice A
  | [] => 0
  | e :: tail => e.digit +
      (incidenceMatrixInt σ).mulVec (pathLatticeAddress σ tail)

@[simp] theorem pathLatticeAddress_nil (σ : Substitution A) :
    pathLatticeAddress σ [] = 0 := rfl

@[simp] theorem pathLatticeAddress_cons (σ : Substitution A)
    (e : PrefixSuffixStep A) (tail : List (PrefixSuffixStep A)) :
    pathLatticeAddress σ (e :: tail) =
      e.digit + (incidenceMatrixInt σ).mulVec (pathLatticeAddress σ tail) := rfl

end FiniteAdelicCarrier.Executable
end Foundations
