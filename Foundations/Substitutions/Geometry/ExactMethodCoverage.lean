import Mathlib

/-! Compositional coverage for exact budgeted methods.

Coverage retains a budget, an output, and the equation that the executable
method produces it. Sequential composition threads that same output into the
next method. The second coverage contract is checked only on valid outputs of
the first method; no converse classification of inputs outside the law occurs.
-/
namespace Foundations.Substitutions

universe u v w x y z

structure ExactMethod (Input : Type u) (Output : Input → Type v) (Budget : Type w) where
  execute : (input : Input) → Budget → Option (Output input)
  valid : (input : Input) → Output input → Prop
  sound : ∀ input budget output, execute input budget = some output → valid input output

namespace ExactMethod
variable {Input : Type u} {Output : Input → Type v} {Budget : Type w}

/-- Coverage is actual executable production, not merely existence of a semantic object. -/
def Covers (method : ExactMethod Input Output Budget) (law : Input → Prop) : Prop :=
  ∀ input, law input → ∃ budget output, method.execute input budget = some output

variable {NextOutput : (Σ input, Output input) → Type x} {NextBudget : Type y}

/-- Execute both methods using their own budgets, preserving dependent output identity. -/
def chain (first : ExactMethod Input Output Budget)
    (next : ExactMethod (Σ input, Output input) NextOutput NextBudget) :
    ExactMethod Input (fun input => Σ output, NextOutput ⟨input, output⟩)
      (Budget × NextBudget) where
  execute input budget :=
    match first.execute input budget.1 with
    | none => none
    | some output => (next.execute ⟨input, output⟩ budget.2).map (fun result => ⟨output, result⟩)
  valid input result := first.valid input result.1 ∧ next.valid ⟨input, result.1⟩ result.2
  sound := by
    intro input budget result hexec
    cases hfirst : first.execute input budget.1 with
    | none => simp [hfirst] at hexec
    | some output =>
      cases hnext : next.execute ⟨input, output⟩ budget.2 with
      | none => simp [hfirst, hnext] at hexec
      | some final =>
        simp only [hfirst, hnext, Option.map_some, Option.some.injEq] at hexec
        subst result
        exact ⟨first.sound input budget.1 output hfirst,
          next.sound ⟨input, output⟩ budget.2 final hnext⟩

/-- Chained existence from explicit coverage of the exact constituent methods. -/
theorem chain_covered (first : ExactMethod Input Output Budget)
    (next : ExactMethod (Σ input, Output input) NextOutput NextBudget)
    (law : Input → Prop) (hfirst : first.Covers law)
    (hnext : next.Covers (fun input => law input.1 ∧ first.valid input.1 input.2)) :
    (first.chain next).Covers law := by
  intro input hlaw
  obtain ⟨firstBudget, output, houtput⟩ := hfirst input hlaw
  obtain ⟨nextBudget, result, hresult⟩ := hnext ⟨input, output⟩
    ⟨hlaw, first.sound input firstBudget output houtput⟩
  refine ⟨(firstBudget, nextBudget), ⟨output, result⟩, ?_⟩
  simp only [chain, houtput, hresult, Option.map_some]

/-- Once the composed valid output implies the conclusion, its coverage carries that conclusion
on every row admitted by the law, together with the actual execution witness. -/
theorem conclusion_of_coverage (method : ExactMethod Input Output Budget)
    (law conclusion : Input → Prop) (hcoverage : method.Covers law)
    (hconclusion : ∀ input output, method.valid input output → conclusion input) :
    ∀ input, law input → ∃ budget output,
      method.execute input budget = some output ∧ conclusion input := by
  intro input hlaw
  obtain ⟨budget, output, houtput⟩ := hcoverage input hlaw
  exact ⟨budget, output, houtput,
    hconclusion input output (method.sound input budget output houtput)⟩

/-- A proved failure to produce at any settings refutes coverage for a law admitting that row. -/
theorem not_covered_of_row_failure (method : ExactMethod Input Output Budget)
    (law : Input → Prop) (input : Input) (hlaw : law input)
    (failure : ∀ budget, method.execute input budget = none) : ¬ method.Covers law := by
  intro hcoverage
  obtain ⟨budget, output, houtput⟩ := hcoverage input hlaw
  rw [failure budget] at houtput
  cases houtput

/-- An upstream failure propagates through the whole chained execution. -/
theorem chain_none_of_first_none (first : ExactMethod Input Output Budget)
    (next : ExactMethod (Σ input, Output input) NextOutput NextBudget)
    (input : Input) (budget : Budget × NextBudget)
    (failure : first.execute input budget.1 = none) :
    (first.chain next).execute input budget = none := by
  simp only [chain, failure]

/-- Both runtime outcomes retain the semantic conclusion and finite completion guarantee. -/
inductive CoveredExecution (method : ExactMethod Input Output Budget)
    (input : Input) (conclusion : Prop) where
  | produced (budget : Budget) (output : Output input)
      (executed : method.execute input budget = some output)
      (correct : method.valid input output) (semantic : conclusion)
  | settingsLimit (budget : Budget) (limited : method.execute input budget = none)
      (finiteCompletion : ∃ settings output, method.execute input settings = some output)
      (semantic : conclusion)

/-- A settings limit changes only materialization. Its semantic conclusion follows from the
covered exact method's correctness, without extracting an output using classical choice. -/
def runCovered (method : ExactMethod Input Output Budget)
    (law conclusion : Input → Prop) (coverage : method.Covers law)
    (correct : ∀ input output, method.valid input output → conclusion input)
    (input : Input) (admitted : law input) (budget : Budget) :
    CoveredExecution method input (conclusion input) :=
  have finiteCompletion := coverage input admitted
  have semantic : conclusion input := by
    obtain ⟨settings, output, executed⟩ := finiteCompletion
    exact correct input output (method.sound input settings output executed)
  match executed : method.execute input budget with
  | some output => .produced budget output executed
      (method.sound input budget output executed) semantic
  | none => .settingsLimit budget executed finiteCompletion semantic

theorem CoveredExecution.semantic
    {method : ExactMethod Input Output Budget} {input : Input} {conclusion : Prop}
    (result : CoveredExecution method input conclusion) : conclusion := by
  cases result with
  | produced _ _ _ _ semantic => exact semantic
  | settingsLimit _ _ _ semantic => exact semantic

theorem CoveredExecution.finiteCompletion
    {method : ExactMethod Input Output Budget} {input : Input} {conclusion : Prop}
    (result : CoveredExecution method input conclusion) :
    ∃ settings output, method.execute input settings = some output := by
  cases result with
  | produced budget output executed _ _ => exact ⟨budget, output, executed⟩
  | settingsLimit _ _ finiteCompletion _ => exact finiteCompletion

/-- The eventual version, for an ordered family of finite computation settings. -/
def EventuallyCovers [Preorder Budget] (method : ExactMethod Input Output Budget)
    (law : Input → Prop) : Prop :=
  ∀ input, law input → ∃ settings, ∀ larger, settings ≤ larger →
    ∃ output, method.execute input larger = some output

/-- Stable successful execution upgrades finite completion to eventual completion. -/
theorem eventuallyCovers_of_stable [Preorder Budget]
    (method : ExactMethod Input Output Budget) (law : Input → Prop)
    (coverage : method.Covers law)
    (stable : ∀ input settings larger output, settings ≤ larger →
      method.execute input settings = some output → method.execute input larger = some output) :
    method.EventuallyCovers law := by
  intro input admitted
  obtain ⟨settings, output, executed⟩ := coverage input admitted
  exact ⟨settings, fun larger hlarge => ⟨output, stable input settings larger output hlarge executed⟩⟩

end ExactMethod
end Foundations.Substitutions
