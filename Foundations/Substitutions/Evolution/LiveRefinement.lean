import Foundations.Substitutions.Evolution.FreeRunner

/-! Chronological handoff of a live signal with an additive prefix.
The event scheduler waits for the latest of its inherited inputs. -/
namespace Foundations.Substitutions.Evolution.LiveRefinement
open CausalSectors
noncomputable section
variable {n : ℕ}

def offset (step : Fin n → Addr n) (p : List (Fin n)) := (p.map step).sum

theorem origin_kept (x v d : Addr n) : (x+d)-(v+d)=x-v := by abel

theorem zero_prefix (step : Fin n → Addr n) (pos : ∀ i, 0 < step i)
    (p : List (Fin n)) : offset step p = 0 ↔ p = [] := by
  induction p with
  | nil => simp [offset]
  | cons a p ih =>
    have nn : 0 ≤ offset step p := by
      unfold offset
      apply List.sum_nonneg
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact (pos i).le
    have h := add_pos_of_pos_of_nonneg (pos a) nn
    rw [show offset step (a::p) = step a + offset step p by simp [offset]]
    simp [h.ne']

/-- An inherited input targets exactly its former numerator if and
only if its occurrence is at the start of the new word. -/
theorem stays (x : Addr n) (step : Fin n → Addr n) (pos : ∀ i, 0 < step i)
    (p : List (Fin n)) : x + offset step p = x ↔ p = [] := by
  rw [← zero_prefix step pos p]
  exact add_eq_left

theorem remaining (t a d : ℝ) : (a+d)-t = (a-t)+d := by ring

/-- At a fully emitted receiver all offered dates are known. Use a
set of dates so multiple occurrences with one date count as one offer. -/
theorem local_promotion {t a b : ℝ} (R Q : Set ℝ)
    (young : t < b) (strict : b < a)
    (rank : ∀ z ∈ R, z ≠ a → z ≤ b) (localOnly : Q ⊆ R) :
    IsGreatest (insert t Q) b ↔ b ∈ Q ∧ a ∉ Q := by
  constructor
  · rintro ⟨mem,maximal⟩
    exact ⟨(Set.mem_insert_iff.mp mem).resolve_left young.ne',
      fun h => strict.not_ge (maximal (Set.mem_insert_of_mem _ h))⟩
  · rintro ⟨hb,ha⟩
    refine ⟨Set.mem_insert_of_mem _ hb, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with eq|h
    · exact eq.trans_le young.le
    · exact rank _ (localOnly h) (fun e => ha (e ▸ h))

theorem retained_obligation {a b z : ℝ} (lead : b < a) (pending : a ≤ z) : b < z :=
  lead.trans_le pending

end
end Foundations.Substitutions.Evolution.LiveRefinement
