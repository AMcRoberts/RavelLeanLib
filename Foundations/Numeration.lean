import Mathlib

namespace Foundations
namespace Numeration

open scoped BigOperators

/-- No three consecutive `true`s. -/
def NoTriple (ε : ℕ → Bool) : Prop :=
  ∀ k, ε k = true → ε (k + 1) = true → ε (k + 2) = true → False

/-- Finite-support admissible digit string (no `111`, eventually `false`). -/
def AdmissibleDigits (ε : ℕ → Bool) : Prop :=
  NoTriple ε ∧ ∃ N, ∀ k, N ≤ k → ε k = false

/-- Value of a digit string in the base given by `g`, truncated at `bound`. -/
def digitValue (g : ℕ → ℕ) (ε : ℕ → Bool) (bound : ℕ) : ℕ :=
  ∑ n ∈ Finset.range bound, if ε n = true then g n else 0

/-- `N` has the finite `g`-expansion `ε`. -/
def FiniteExpansion (g : ℕ → ℕ) (N : ℕ) (ε : ℕ → Bool) : Prop :=
  AdmissibleDigits ε ∧ ∃ bound, N = digitValue g ε bound

/-- Real value of a digit string in base `β`. -/
noncomputable def betaValue (β : ℝ) (ε : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, (if ε k = true then β ^ k else 0)

theorem equal_value_common_tail (εa εb : ℕ → Bool)
    (ha : AdmissibleDigits εa) (hb : AdmissibleDigits εb) :
    ∃ r, ∀ k, r ≤ k → εa k = εb k := by
  obtain ⟨ra, hra⟩ := ha.2
  obtain ⟨rb, hrb⟩ := hb.2
  refine ⟨max ra rb, ?_⟩
  intro k hk
  have hka : ra ≤ k := le_trans (le_max_left _ _) hk
  have hkb : rb ≤ k := le_trans (le_max_right _ _) hk
  rw [hra k hka, hrb k hkb]

noncomputable def greedyDigits (g : ℕ → ℕ) (N : ℕ) : ℕ → Bool :=
  by
    classical
    exact if h : ∃ ε, FiniteExpansion g N ε then Classical.choose h else fun _ => false

theorem greedy_expansion_admissible (g : ℕ → ℕ) (N : ℕ)
    (h : ∃ ε, FiniteExpansion g N ε) :
    AdmissibleDigits (greedyDigits g N) := by
  classical
  simp only [greedyDigits, dif_pos h]
  exact (Classical.choose_spec h).1

end Numeration
end Foundations
