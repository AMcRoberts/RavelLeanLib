import Foundations.Substitutions.Laws.Law
import Foundations.Substitutions.GreedyOrbitConstruction

/-!
# Boundary admission verdict for the greedy-periodicity module

The method (`GreedyMethodDomain.witness`) names no law. The Boundary takes the
Law and issues a verdict on what the law admits for this module. Every
constructor of the verdict carries its own proof, so a false positive or a
false negative is not expressible.
-/

namespace Foundations.Substitutions



/-- The method supports `rel`: it has the root data it consumes. -/
def GreedySupported (rel : List ℤ) : Prop := Nonempty (GreedyMethodDomain rel)

/-- What the module is meant to guarantee for `rel`: a root `β > 1` of the
relation whose greedy integer orbit is eventually periodic. -/
def GreedyPeriodicityHolds (rel : List ℤ) : Prop :=
  ∃ (hn : 0 < rel.length) (β : ℝ), 1 < β ∧
    β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ) ∧
    ∃ a b : ℕ, a < b ∧
      ∀ k, greedyOrbit rel hn β (a + k) = greedyOrbit rel hn β (b + k)

theorem GreedySupported.periodic {rel : List ℤ} (h : GreedySupported rel) :
    GreedyPeriodicityHolds rel := by
  obtain ⟨D⟩ := h
  have W := D.witness.certificate
  exact ⟨D.pos, D.β, D.one_lt, D.root, W.start, W.finish, W.start_lt_finish,
    W.same_future⟩

/-- The Boundary's verdict on what `law` admits for the greedy-periodicity
module, over every relation the law's constraints admit.
* `admits`: every admitted relation is supported by the method.
* `rejects`: an admitted relation provably has no valid choice, so the law
  admits a false conclusion.
* `indeterminate`: an admitted relation lies outside the method's support and
  no counterexample is exhibited; no verdict is claimed. -/
inductive GreedyAdmission (law : Law) where
  | admits (supported : ∀ rel, law rel → GreedySupported rel)
  | rejects (rel : List ℤ) (admitted : law rel)
      (invalid : ¬ GreedyPeriodicityHolds rel)
  | indeterminate (rel : List ℤ) (admitted : law rel)
      (unsupported : ¬ GreedySupported rel)

/-- Failure of full support exhibits an admitted, unsupported relation. -/
theorem GreedyAdmission.exists_admitted_unsupported {law : Law}
    (hs : ¬ ∀ rel, law rel → GreedySupported rel) :
    ∃ rel, law rel ∧ ¬ GreedySupported rel := by
  by_contra h
  apply hs
  intro rel hl
  by_contra hu
  exact h ⟨rel, hl, hu⟩

open Classical in
/-- Classical dispatch (the Boundary turns constructive exactness into a
classical verdict). A counterexample takes precedence, then full support. -/
noncomputable def greedyAdmission (law : Law) : GreedyAdmission law :=
  if hr : ∃ rel, law rel ∧ ¬ GreedyPeriodicityHolds rel then
    .rejects hr.choose hr.choose_spec.1 hr.choose_spec.2
  else if hs : ∀ rel, law rel → GreedySupported rel then
    .admits hs
  else
    .indeterminate (GreedyAdmission.exists_admitted_unsupported hs).choose
      (GreedyAdmission.exists_admitted_unsupported hs).choose_spec.1
      (GreedyAdmission.exists_admitted_unsupported hs).choose_spec.2

/-- Soundness of `admits`: a law the Boundary admits guarantees periodicity for
every relation it admits. -/
theorem GreedyAdmission.admits_sound {law : Law}
    (h : ∀ rel, law rel → GreedySupported rel) :
    ∀ rel, law rel → GreedyPeriodicityHolds rel :=
  fun rel hl => (h rel hl).periodic

/-- Completeness on the supported side: a law all of whose admitted relations
are supported is never rejected or left indeterminate. -/
theorem greedyAdmission_admits {law : Law}
    (h : ∀ rel, law rel → GreedySupported rel) :
    ∃ s, greedyAdmission law = .admits s := by
  unfold greedyAdmission
  have hr : ¬ ∃ rel, law rel ∧ ¬ GreedyPeriodicityHolds rel := by
    rintro ⟨rel, hl, hn⟩
    exact hn (h rel hl).periodic
  rw [dif_neg hr, dif_pos h]
  exact ⟨h, rfl⟩

end Foundations.Substitutions
