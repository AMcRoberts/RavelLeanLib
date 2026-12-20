import Foundations.Substitutions.Dynamics.PisotAutomaton
import Foundations.Substitutions.Dynamics.PisotCarrier

/-!
# The Pisot halting automaton

`accepts k` decodes the `k`-th certificate and decides its validity exactly.
The automaton halts at the first accepted `k`.

* `NeverHalts : Prop := ∀ k, accepts k = false` — the new axiom (Π₁).
* `halts_refutes`: `accepts k = true → ¬ PisotConjectureTrap` (soundness, proved).
* `conjecture_neverHalts`: `PisotConjectureTrap → NeverHalts` (proved).
* `LCP_neverHalts`: `LinearCarrierPrinciple → NeverHalts` (proved).
* `Completeness : Prop` — every counterexample has a valid certificate; with it,
  `NeverHalts ↔ PisotConjectureTrap`. (Open formal obligation: Stein-certificate
  existence, bracket refinement, representability of the closure in `ℚ(β)`.)
-/

namespace PisotSpec

variable {m : ℕ}

namespace Cert

abbrev Raw (m : ℕ) :=
  (Fin (m + 1) → List (Fin (m + 1))) × (Fin (m + 1) → ℤ) × ℚ × ℚ ×
  (Fin (m + 1) → Fin (m + 1) → ℚ) × (Fin (m + 1) → Fin (m + 1) → ℚ) ×
  (Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ) × Fin (m + 1) × (Fin (m + 1) → Fin (m + 1) → ℚ) ×
  ℕ × Fin (m + 1) × ℕ × ℕ × ℕ × ℕ × List (Fin (m + 1) × Fin (m + 1) × (Fin (m + 1) → ℚ))

def equivRaw : Cert m ≃ Raw m where
  toFun c := (c.img, c.cf, c.lo, c.hi, c.L, c.Lq, c.D, c.Dq, c.i0, c.ell, c.k, c.a0, c.wi, c.wj, c.r1, c.r2, c.T)
  invFun r := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv r := rfl

instance : Encodable (Cert m) := Encodable.ofEquiv _ equivRaw

end Cert

/-- The automaton: decode the `k`-th certificate (any alphabet) and decide it. -/
def accepts (k : ℕ) : Bool :=
  match (Encodable.decode k : Option (Σ m, Cert m)) with
  | some ⟨_, c⟩ => decide c.Valid
  | none => false

/-- **The new axiom** (Π₁): the automaton never halts. -/
def NeverHalts : Prop := ∀ k, accepts k = false

theorem halts_refutes (k : ℕ) (h : accepts k = true) : ¬ PisotConjectureTrap := by
  unfold accepts at h
  split at h
  · rename_i m c _
    have hv : c.Valid := of_decide_eq_true h
    obtain ⟨hirr, htrap⟩ := c.sound hv
    exact fun hc => hc _ c.σ hirr htrap
  · exact absurd h (by simp)

theorem conjecture_neverHalts (h : PisotConjectureTrap) : NeverHalts := by
  intro k
  cases hk : accepts k
  · rfl
  · exact absurd h (halts_refutes k hk)

theorem LCP_neverHalts (h : LinearCarrierPrinciple) : NeverHalts :=
  conjecture_neverHalts (pisot_of_LCP h)

/-- Completeness: every counterexample is witnessed by a valid certificate. -/
def Completeness : Prop :=
  ¬ PisotConjectureTrap → ∃ (m : ℕ) (c : Cert m), c.Valid

theorem neverHalts_iff (hC : Completeness) : NeverHalts ↔ PisotConjectureTrap := by
  refine ⟨fun hN => ?_, conjecture_neverHalts⟩
  by_contra hn
  obtain ⟨m, c, hv⟩ := hC hn
  have := hN (Encodable.encode (⟨m, c⟩ : Σ m, Cert m))
  simp [accepts, Encodable.encodek, hv] at this

end PisotSpec
