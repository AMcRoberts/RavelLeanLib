import Mathlib
namespace Foundations.FiniteAdelicCarrier
/-! ## Computable finite-word normalization core

The universal machine consumes explicit prefix witnesses.  This small core
separates that computable production step from family-specific arithmetic: a
frontend supplies an executable step and terminal test, while Lean derives
termination and preservation from a natural-valued rank. -/

def finiteWordEval
    {A R : Type*} [Semiring R]
    (beta : R) (digit : A → R) : List A → R
  | [] => 0
  | a :: rest => digit a + beta * finiteWordEval beta digit rest

@[simp] theorem finiteWordEval_nil
    {A R : Type*} [Semiring R] (beta : R) (digit : A → R) :
    finiteWordEval beta digit [] = 0 := rfl

@[simp] theorem finiteWordEval_cons
    {A R : Type*} [Semiring R] (beta : R) (digit : A → R)
    (a : A) (xs : List A) :
    finiteWordEval beta digit (a :: xs) =
      digit a + beta * finiteWordEval beta digit xs := rfl

theorem finiteWordEval_append
    {A R : Type*} [Semiring R] (beta : R) (digit : A → R)
    (xs ys : List A) :
    finiteWordEval beta digit (xs ++ ys) =
      finiteWordEval beta digit xs +
        beta ^ xs.length * finiteWordEval beta digit ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.cons_append, finiteWordEval_cons, List.length_cons]
      rw [ih, pow_succ']
      simp only [mul_add, add_assoc, mul_assoc]

structure ComputableFiniteNormalizer
    (A R : Type*) [Semiring R] where
  beta : R
  digit : A → R
  step : List A → List A
  terminal : List A → Bool
  rank : List A → ℕ
  legal : List A → Prop
  step_decreases : ∀ xs, terminal xs = false →
    rank (step xs) < rank xs
  step_preserves : ∀ xs, terminal xs = false →
    finiteWordEval beta digit (step xs) = finiteWordEval beta digit xs
  terminal_legal : ∀ xs, terminal xs = true → legal xs


variable {A R : Type*} [Semiring R]

namespace ComputableFiniteNormalizer

structure NormalizeResult
    (N : ComputableFiniteNormalizer A R) (xs : List A) where
  word : List A
  terminal : N.terminal word = true
  legal : N.legal word
  preserves : finiteWordEval N.beta N.digit word =
    finiteWordEval N.beta N.digit xs

def normalizeResult
    (N : ComputableFiniteNormalizer A R) (xs : List A) :
    NormalizeResult N xs :=
  if h : N.terminal xs = true then
    { word := xs
      terminal := h
      legal := N.terminal_legal xs h
      preserves := rfl }
  else
    let r := normalizeResult N (N.step xs)
    { word := r.word
      terminal := r.terminal
      legal := r.legal
      preserves := r.preserves.trans
        (N.step_preserves xs (Bool.eq_false_of_not_eq_true h)) }
termination_by N.rank xs
decreasing_by
  exact N.step_decreases xs (Bool.eq_false_of_not_eq_true h)

def normalize (N : ComputableFiniteNormalizer A R) (xs : List A) : List A :=
  (normalizeResult N xs).word

theorem normalize_terminal
    (N : ComputableFiniteNormalizer A R) (xs : List A) :
    N.terminal (N.normalize xs) = true :=
  (normalizeResult N xs).terminal

theorem normalize_legal
    (N : ComputableFiniteNormalizer A R) (xs : List A) :
    N.legal (N.normalize xs) :=
  (normalizeResult N xs).legal

theorem normalize_preserves
    (N : ComputableFiniteNormalizer A R) (xs : List A) :
    finiteWordEval N.beta N.digit (N.normalize xs) =
      finiteWordEval N.beta N.digit xs :=
  (normalizeResult N xs).preserves

theorem finiteWordEval_map_equiv
    {A B R : Type*} [Semiring R]
    (beta : R) (digit : A → R) (e : A ≃ B) (xs : List A) :
    finiteWordEval beta (fun b => digit (e.symm b)) (xs.map e) =
      finiteWordEval beta digit xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.map_cons, finiteWordEval_cons]
      rw [ih]
      simp

def ComputableFiniteNormalizer.transport
    {A B R : Type*} [Semiring R]
    (N : ComputableFiniteNormalizer A R) (e : A ≃ B) :
    ComputableFiniteNormalizer B R where
  beta := N.beta
  digit := fun b => N.digit (e.symm b)
  step := fun xs => (N.step (xs.map e.symm)).map e
  terminal := fun xs => N.terminal (xs.map e.symm)
  rank := fun xs => N.rank (xs.map e.symm)
  legal := fun xs => N.legal (xs.map e.symm)
  step_decreases := by
    intro xs hterminal
    simpa [List.map_map] using
      N.step_decreases (xs.map e.symm) hterminal
  step_preserves := by
    intro xs hterminal
    have h := N.step_preserves (xs.map e.symm) hterminal
    calc
      finiteWordEval N.beta (fun b => N.digit (e.symm b))
          ((N.step (xs.map e.symm)).map e) =
          finiteWordEval N.beta N.digit (N.step (xs.map e.symm)) :=
        finiteWordEval_map_equiv N.beta N.digit e
          (N.step (xs.map e.symm))
      _ = finiteWordEval N.beta N.digit (xs.map e.symm) := h
      _ = finiteWordEval N.beta (fun b => N.digit (e.symm b)) xs := by
        symm
        simpa [List.map_map] using
          finiteWordEval_map_equiv N.beta N.digit e (xs.map e.symm)
  terminal_legal := by
    intro xs hterminal
    exact N.terminal_legal (xs.map e.symm) hterminal


end ComputableFiniteNormalizer
end Foundations.FiniteAdelicCarrier
