import Foundations.WordSubstitution

/-! Exact inverse tracing of a word occurrence through one substitution.
Both ordered sides and their substituted prefixes are retained. -/
namespace Foundations.WordSubstitution

variable {A : Type*}

theorem occurrence_in_append (u v pre : List A) (b : A) (suf : List A)
    (h : u ++ v = pre ++ [b] ++ suf) :
    (∃ t, u = pre ++ [b] ++ t ∧ suf = t ++ v) ∨
      (∃ p, pre = u ++ p ∧ v = p ++ [b] ++ suf) := by
  have he : u ++ v = pre ++ ([b] ++ suf) := by simpa only [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp he with ⟨p, hp, hv⟩ | ⟨t, ht, hs⟩
  · exact Or.inr ⟨p, hp, by simpa only [List.append_assoc] using hv⟩
  · change b :: suf = t ++ v at hs
    rcases List.cons_eq_append_iff.mp hs with ⟨h0, hv⟩ | ⟨t', htt, hsuf⟩
    · right
      exact ⟨[], by simpa [h0] using ht.symm, by simpa using hv⟩
    · left
      exact ⟨t', by simpa [htt, List.append_assoc] using ht, hsuf⟩

/-- Every literal occurrence in a substituted word has a literal parent
occurrence and a literal local image occurrence, with exact prefix/suffix
equalities. No arbitrary adjacency walk is substituted for a source word. -/
theorem substituteWord_occurrence_descent (σ : Substitution A) (w pre : List A)
    (b : A) (suf : List A) (h : Foundations.WordSubstitution.substituteWord σ w = pre ++ [b] ++ suf) :
    ∃ u a v p q, w = u ++ [a] ++ v ∧ σ a = p ++ [b] ++ q ∧
      pre = Foundations.WordSubstitution.substituteWord σ u ++ p ∧ suf = q ++ Foundations.WordSubstitution.substituteWord σ v := by
  induction w generalizing pre suf with
  | nil => simp [Foundations.WordSubstitution.substituteWord] at h
  | cons a w ih =>
    have hs : σ a ++ Foundations.WordSubstitution.substituteWord σ w = pre ++ [b] ++ suf := by
      simpa [Foundations.WordSubstitution.substituteWord] using h
    rcases occurrence_in_append (σ a) (Foundations.WordSubstitution.substituteWord σ w) pre b suf hs with
      ⟨q, hlocal, hsuf⟩ | ⟨p', hpre, hrest⟩
    · exact ⟨[], a, w, pre, q, by simp, hlocal, by simp [Foundations.WordSubstitution.substituteWord], hsuf⟩
    · obtain ⟨u, a', v, p, q, hw, ha, hp, hq⟩ := ih p' suf hrest
      refine ⟨a :: u, a', v, p, q, ?_, ha, ?_, hq⟩
      · simp [hw]
      · rw [hpre, hp]
        simp [Foundations.WordSubstitution.substituteWord, List.append_assoc]

end Foundations.WordSubstitution
