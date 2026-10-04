import Mathlib

namespace Foundations.Substitutions

/-! Generic digit-word recurrence `x ↦ β x - d`: closed form and the
periodic-word polynomial identity. Pure ring algebra, no orbit or law. -/

/-- Horner polynomial evaluation of a finite digit word. -/
def greedyDigitHorner {R : Type*} [CommRing R] (beta : R) (digits : List R) : R :=
  digits.foldl (fun acc digit => beta * acc + digit) 0

/-- Execute a finite word of greedy residual updates. -/
def greedyApplyWord {R : Type*} [CommRing R]
    (beta : R) (digits : List R) (state : R) : R :=
  digits.foldl (fun acc digit => beta * acc - digit) state

private theorem greedyApplyWord_affine {R : Type*} [CommRing R]
    (beta : R) (digits : List R) (state : R) :
    greedyApplyWord beta digits state =
      beta ^ digits.length * state + greedyApplyWord beta digits 0 := by
  induction digits generalizing state with
  | nil => simp [greedyApplyWord]
  | cons digit tail ih =>
      simp only [greedyApplyWord, List.foldl_cons, List.length_cons, mul_zero,
        zero_sub]
      change greedyApplyWord beta tail (beta * state - digit) =
        beta ^ (tail.length + 1) * state + greedyApplyWord beta tail (-digit)
      rw [ih (beta * state - digit), ih (-digit), pow_succ]
      ring

private theorem greedyApplyWord_neg_horner {R : Type*} [CommRing R]
    (beta : R) (digits : List R) (state : R) :
    greedyApplyWord beta digits state =
      -(digits.foldl (fun acc digit => beta * acc + digit) (-state)) := by
  induction digits generalizing state with
  | nil => simp [greedyApplyWord]
  | cons digit tail ih =>
      simp only [greedyApplyWord, List.foldl_cons]
      change greedyApplyWord beta tail (beta * state - digit) = _
      rw [ih]
      congr 2
      ring

/-- Closed form of the executed digit recurrence. -/
theorem greedyApplyWord_closedForm {R : Type*} [CommRing R]
    (beta : R) (digits : List R) (state : R) :
    greedyApplyWord beta digits state =
      beta ^ digits.length * state - greedyDigitHorner beta digits := by
  rw [greedyApplyWord_affine, greedyApplyWord_neg_horner]
  simp [greedyDigitHorner, sub_eq_add_neg]

/-- A prefix followed by a repeated digit block produces the displayed
periodic-word polynomial identity. This applies to the actual executed word
update, independently of how the repeat was found or which law admitted it. -/
theorem greedy_periodic_word_polynomial {R : Type*} [CommRing R]
    (beta : R) (initialDigits periodDigits : List R)
    (hcycle : greedyApplyWord beta periodDigits
      (greedyApplyWord beta initialDigits 1) = greedyApplyWord beta initialDigits 1) :
    (beta ^ periodDigits.length - 1) *
        (beta ^ initialDigits.length - greedyDigitHorner beta initialDigits) -
      greedyDigitHorner beta periodDigits = 0 := by
  simp only [greedyApplyWord_closedForm, mul_one] at hcycle
  linear_combination hcycle

end Foundations.Substitutions
