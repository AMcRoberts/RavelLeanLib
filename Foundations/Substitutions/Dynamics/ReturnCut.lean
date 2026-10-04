import Mathlib
import Foundations.Substitutions.Dynamics.InfiniteStrand
import Foundations.Substitutions.Dynamics.FiniteStrand

/-! Exact substituted-cut arithmetic for non-erasing substitutions. -/

namespace Foundations.Substitutions.Dynamics

open Foundations.WordSubstitution

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem substituteWord_split_letter
    (σ : Substitution A) (u v : List A) (a : A) :
    substituteWord σ (u ++ a :: v) =
      substituteWord σ u ++ σ a ++ substituteWord σ v := by
  simp [substituteWord_append, substituteWord]

/-- The substituted cut of a valid position always lands strictly inside the
substituted word: the image of the letter at that position is nonempty, so it
contributes room past the substituted prefix. -/
theorem substitutedCut_lt_substituteWord_length
    (σ : Substitution A) (hne : NonErasing σ) (w : List A)
    {k : ℕ} (hk : k < w.length) :
    substitutedCut σ w k < (substituteWord σ w).length := by
  have hsplit : w = w.take k ++ w[k] :: w.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have heq : substituteWord σ w =
      substituteWord σ (w.take k) ++ σ w[k] ++
        substituteWord σ (w.drop (k + 1)) := by
    conv_lhs => rw [hsplit]
    exact substituteWord_split_letter σ (w.take k) (w.drop (k + 1)) w[k]
  unfold substitutedCut
  rw [heq, List.length_append, List.length_append]
  have hpos : 0 < (σ w[k]).length :=
    List.length_pos_of_ne_nil (hne.image_ne_nil w[k])
  omega

/-- At the substituted cut corresponding to position `k`, the next output
letter is the first letter of the image of the input letter at `k`. -/
theorem substituteWord_getElem_at_cut
    (σ : Substitution A) (hne : NonErasing σ)
    (w : List A) (k : ℕ) (hk : k < w.length) :
    (substituteWord σ w)[substitutedCut σ w k]'
        (substitutedCut_lt_substituteWord_length σ hne w hk) =
      (σ w[k])[0]'(List.length_pos_of_ne_nil (hne.image_ne_nil w[k])) := by
  have hsplit : w = w.take k ++ w[k] :: w.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hnonempty : 0 < (σ w[k]).length :=
    List.length_pos_of_ne_nil (hne.image_ne_nil w[k])
  have heq : substituteWord σ w =
      substituteWord σ (w.take k) ++ σ w[k] ++
        substituteWord σ (w.drop (k + 1)) := by
    conv_lhs => rw [hsplit]
    exact substituteWord_split_letter σ (w.take k) (w.drop (k + 1)) w[k]
  have hlen :
      (substituteWord σ (w.take k)).length <
        (substituteWord σ (w.take k) ++ σ w[k]).length := by
    simp [hnonempty]
  rw [getElem_congr heq
    (show substitutedCut σ w k = (substituteWord σ (w.take k)).length from rfl)]
  rw [List.getElem_append_left hlen, List.getElem_append_right (le_refl _)]
  simp

end Foundations.Substitutions.Dynamics
