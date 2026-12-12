import Foundations.Substitutions.ComponentActions.NestedSourceHistory
import Mathlib.Data.Set.Finite.List

/-! Cofinality is derived from unbounded growth on both sides. Bounded
sides stabilize as literal words, not merely as Parikh vectors. -/
namespace Foundations.Substitutions.ComponentActions.NestedSourceHistory

open Foundations.WordSubstitution
variable {A : Type*} {σ : Substitution A}

theorem History.pre_suffix (H : History σ) (n m : ℕ) (ordered : n ≤ m) :
    (H.level n).pre <:+ (H.level m).pre := by
  induction m,ordered using Nat.le_induction with
  | base => exact List.suffix_rfl
  | succ m _ ih =>
    exact ih.trans (List.suffix_append _ _)

theorem History.post_prefix (H : History σ) (n m : ℕ) (ordered : n ≤ m) :
    (H.level n).post <+: (H.level m).post := by
  induction m,ordered using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (List.prefix_append _ _)

variable [Fintype A]

theorem History.bounded_pre_stabilizes (H : History σ) (K : ℕ)
    (bounded : ∀ n, (H.level n).pre.length≤K) :
    ∃ N : ℕ, ∀ n≥N, (H.level n).pre=(H.level N).pre := by
  have finite : (Set.range (fun n => (H.level n).pre)).Finite :=
    (List.finite_length_le A K).subset (by rintro _ ⟨n,rfl⟩; exact bounded n)
  obtain ⟨w,⟨N,rfl⟩,maximal⟩ := Set.exists_max_image _ List.length finite ⟨_,⟨0,rfl⟩⟩
  refine ⟨N,?_⟩
  intro n hn
  exact ((H.pre_suffix N n hn).eq_of_length
    ((H.pre_suffix N n hn).length_le.antisymm (maximal _ ⟨n,rfl⟩))).symm

theorem History.bounded_post_stabilizes (H : History σ) (K : ℕ)
    (bounded : ∀ n, (H.level n).post.length≤K) :
    ∃ N : ℕ, ∀ n≥N, (H.level n).post=(H.level N).post := by
  have finite : (Set.range (fun n => (H.level n).post)).Finite :=
    (List.finite_length_le A K).subset (by rintro _ ⟨n,rfl⟩; exact bounded n)
  obtain ⟨w,⟨N,rfl⟩,maximal⟩ := Set.exists_max_image _ List.length finite ⟨_,⟨0,rfl⟩⟩
  refine ⟨N,?_⟩
  intro n hn
  exact ((H.post_prefix N n hn).eq_of_length
    ((H.post_prefix N n hn).length_le.antisymm (maximal _ ⟨n,rfl⟩))).symm

noncomputable def History.cofinalOfUnbounded (H : History σ)
    (left : ∀ r : ℕ, ∃ n, r≤(H.level n).pre.length)
    (right : ∀ r : ℕ, ∃ n, r≤(H.level n).post.length) : CofinalHistory σ where
  toHistory := H
  depthForRadius r := max (Classical.choose (left r)) (Classical.choose (right r))
  fills r := ⟨(Classical.choose_spec (left r)).trans
      ((H.pre_suffix _ _ (Nat.le_max_left _ _)).length_le),
    (Classical.choose_spec (right r)).trans
      ((H.post_prefix _ _ (Nat.le_max_right _ _)).length_le)⟩

end Foundations.Substitutions.ComponentActions.NestedSourceHistory
