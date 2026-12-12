import Foundations.Substitutions.ComponentActions.NestedSourceHistory

/-! A legal parent selection need not be a cofinal seed. An identically empty
context remains empty at every level, whatever the opposite side does. -/
namespace Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.WordSubstitution
open Foundations.Substitutions.ComponentActions.PointedHistory
variable {A : Type*} {σ : Substitution A}

theorem expandWord_nil (σ : Substitution A) (n : ℕ) : expandWord σ n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expandWord,Function.iterate_succ_apply'] at *
    rw [ih,substituteWord_nil]

theorem History.empty_left_at_every_level (H : History σ)
    (empty : ∀ n, (H.occurrence n).pre = []) (n : ℕ) : (H.level n).pre = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [History.level,extend,empty n,expandWord_nil,ih]

theorem History.empty_right_at_every_level (H : History σ)
    (empty : ∀ n, (H.occurrence n).suffix = []) (n : ℕ) : (H.level n).post = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [History.level,extend,empty n,expandWord_nil,ih]

theorem History.no_cofinal_of_empty_left (H : History σ)
    (empty : ∀ n, (H.occurrence n).pre = []) :
    ¬ ∃ K : CofinalHistory σ, K.toHistory = H := by
  rintro ⟨K,same⟩
  have fills := (K.fills 1).1
  rw [same,H.empty_left_at_every_level empty] at fills
  simp at fills

theorem History.no_cofinal_of_empty_right (H : History σ)
    (empty : ∀ n, (H.occurrence n).suffix = []) :
    ¬ ∃ K : CofinalHistory σ, K.toHistory = H := by
  rintro ⟨K,same⟩
  have fills := (K.fills 1).2
  rw [same,H.empty_right_at_every_level empty] at fills
  simp at fills

end Foundations.Substitutions.ComponentActions.NestedSourceHistory
