import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
The cyclic-phase/reset spine is specified by its behavior, before an incidence
matrix is chosen. One column resets each phase to the designated entry of the
next phase. All other columns preserve the phase. The resulting maximal
never-merging relation is exactly inequality of phase.
-/

namespace PisotSpec.PhaseResetSpine

variable {A J G : Type*} [AddCommGroup G]

def run (column : J → A → A) : List J → A → A
  | [], a => a
  | j :: rest, a => run column rest (column j a)

theorem phase_run (column : J → A → A) (phase : A → G) (increment : J → G)
    (law : ∀ j a, phase (column j a) = phase a + increment j)
    (word : List J) (a : A) :
    phase (run column word a) = phase a + (word.map increment).sum := by
  induction word generalizing a with
  | nil => simp [run]
  | cons j rest ih =>
    rw [run, ih, law]
    simp [add_assoc]

/-- No choice of future columns can merge two different phases. This is a
preserved distinction, not the outcome of a finite-depth search. -/
theorem different_phases_never_merge
    (column : J → A → A) (phase : A → G) (increment : J → G)
    (law : ∀ j a, phase (column j a) = phase a + increment j)
    {a b : A} (different : phase a ≠ phase b) (word : List J) :
    run column word a ≠ run column word b := by
  intro equal
  have h := congrArg phase equal
  rw [phase_run column phase increment law, phase_run column phase increment law] at h
  exact different (add_right_cancel h)

/-- A reset merges every pair in the same phase in one step, so the phase
partition is recoverable from the complete future behavior. No second phase
partition can count this source again as a different spine kind. -/
theorem nonmergeable_iff_different_phase
    (column : J → A → A) (phase : A → G) (increment : J → G)
    (law : ∀ j a, phase (column j a) = phase a + increment j)
    (reset : J)
    (collapses : ∀ a b, phase a = phase b → column reset a = column reset b)
    (a b : A) :
    (∀ word, run column word a ≠ run column word b) ↔ phase a ≠ phase b := by
  constructor
  · intro never same
    apply never [reset]
    simpa [run] using collapses a b same
  · intro different word
    exact different_phases_never_merge column phase increment law different word

/-- The two return lengths m and m+1 fill every sufficiently large length.
This elementary identity supplies the padding step in the primitivity proof. -/
theorem consecutive_cycle_padding (m k : ℕ) (hm : 0 < m)
    (large : m * (m-1) ≤ k) :
    ∃ a b : ℕ, k = a*m + b*(m+1) := by
  have hrem := Nat.mod_lt k hm
  have hdiv : m-1 ≤ k/m := (Nat.le_div_iff_mul_le hm).2 (by simpa [Nat.mul_comm] using large)
  have h : k % m ≤ k/m := by omega
  refine ⟨k/m-k%m,k%m,?_⟩
  have split := Nat.mod_add_div k m
  have sub := Nat.sub_add_cancel h
  calc
    k = (k/m)*m + k%m := by simpa [Nat.mul_comm, Nat.add_comm] using split.symm
    _ = ((k/m-k%m)+k%m)*m+k%m := by rw [sub]
    _ = (k/m-k%m)*m+(k%m)*(m+1) := by ring

end PisotSpec.PhaseResetSpine
