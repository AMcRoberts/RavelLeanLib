import Mathlib
import Foundations.PrimeIdealLattices
open Foundations
open scoped BigOperators

/-!
# Finite-place integrality profiles

This module records the constructive arithmetic collar used for selected
finite places in the non-unit adelic realization. It is the formal interface
for the valuation-growth argument underlying Minervino--Thuswaldner Property
(F); it does not choose a particular alphabet or substitution family.
-/
namespace Foundations.FiniteAdelicCarrier
namespace FinitePlaceProfile
structure FinitePlaceProfile
    (ι K : Type*) [Fintype ι] [CommRing K] where
  beta : K
  valuation : ι → K → ℤ
  betaOrder : ι → ℕ
  betaOrder_pos : ∀ P, 0 < betaOrder P
  commonCollarBound : K → ℕ
  integral_after_commonCollarBound : ∀ x P,
    x * beta ^ commonCollarBound x = 0 ∨
      0 ≤ valuation P (x * beta ^ commonCollarBound x)
  integralAt_shift_forward : ∀ P x,
    (x = 0 ∨ 0 ≤ valuation P x) →
      ∀ n, (x * beta ^ n = 0 ∨ 0 ≤ valuation P (x * beta ^ n))
  valuation_mul_beta_pow :
    ∀ (P : ι) (x : K) (n : ℕ), x ≠ 0 →
      valuation P (x * beta ^ n) =
        valuation P x + (n : ℤ) * (betaOrder P : ℤ)
def FinitePlaceProfile.IntegralAt
    {ι K : Type*} [Fintype ι] [CommRing K]
    (C : FinitePlaceProfile ι K) (P : ι) (x : K) : Prop :=
  x = 0 ∨ 0 ≤ C.valuation P x
def FinitePlaceProfile.IntegralAtAll
    {ι K : Type*} [Fintype ι] [CommRing K]
    (C : FinitePlaceProfile ι K) (x : K) : Prop :=
  ∀ P, C.IntegralAt P x

/-! A symbolic finite-expansion witness and the finite-place collar are
separate obligations, but they synchronize constructively once the expansion
predicate is stable under further shifts. -/

def AdelicFiniteExpansion
    {ι K : Type*} [Fintype ι] [CommRing K]
    (C : FinitePlaceProfile ι K)
    (HasFiniteExpansionAfterShift : K → ℕ → Prop) (x : K) : Prop :=
  ∃ n : ℕ,
    HasFiniteExpansionAfterShift x n ∧
      C.IntegralAtAll (x * C.beta ^ n)

theorem adelicFiniteExpansion_of_shift_stable
    {ι K : Type*} [Fintype ι] [CommRing K]
    (C : FinitePlaceProfile ι K)
    (HasFiniteExpansionAfterShift : K → ℕ → Prop) (x : K)
    (hbase : ∃ n, HasFiniteExpansionAfterShift x n)
    (hmono : ∀ {n m}, n ≤ m →
      HasFiniteExpansionAfterShift x n →
      HasFiniteExpansionAfterShift x m) :
    AdelicFiniteExpansion C HasFiniteExpansionAfterShift x := by
  rcases hbase with ⟨n, hn⟩
  let N := max n (C.commonCollarBound x)
  refine ⟨N, hmono (Nat.le_max_left _ _) hn, ?_⟩
  intro P
  have hle : C.commonCollarBound x ≤ N :=
    Nat.le_max_right _ _
  have hshift := C.integralAt_shift_forward P
    (x * C.beta ^ C.commonCollarBound x)
    (C.integral_after_commonCollarBound x P)
    (N - C.commonCollarBound x)
  change x * C.beta ^ N = 0 ∨
    0 ≤ C.valuation P (x * C.beta ^ N)
  simpa [mul_assoc, ← pow_add, Nat.add_sub_of_le hle] using hshift

end FinitePlaceProfile
end Foundations.FiniteAdelicCarrier
