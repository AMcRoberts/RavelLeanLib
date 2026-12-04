import Foundations.Substitutions.Dynamics.PisotAutomaton
import Foundations.Substitutions.Dynamics.PisotCarrier

/-!
# The Pisot certificate automaton

`accepts k` decodes the certificate at index `k` and checks its validity.
An accepted certificate would refute `PisotConjectureTrap`.

`NeverHalts` says every index is rejected. `neverHalts_iff` gives its
equivalence with the trap conjecture given certificate completeness,
which `PisotComplete.lean` establishes. `Resolution.neverHalts` proves
`NeverHalts` in `PisotResolution.lean`.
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

/-- The automaton rejects every certificate index. -/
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
