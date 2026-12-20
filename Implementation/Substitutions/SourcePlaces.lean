import Implementation.Substitutions.BoundaryPlaces

/-!
# The finite places of a relation, derived from its ring

The finite places that belong to `β` are the primes where `β` is not a unit: those dividing
the norm `|rel₀|`, i.e. the primes dividing the constant coefficient of the ring's
relation.  The selection is a function of the ring alone: no arbitrary prime, no `n0`
argument.  A unit `β` (`|rel₀| = 1`) has none, and the family is then empty.

Each selected place is the existing closed-form place `levelPlace'` at that prime, whose
certificates (`Valid`, `PowerValid`, strict contraction of its generator, cofinality) hold
for every ring and every prime; they are reused as they are.
-/

namespace Implementation
namespace Substitutions

open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral

/-- The primes dividing the norm of `β`: exactly the finite places `β` lives at. -/
def betaPrimes (R : ExactPowerBasisRing) : List ℕ :=
  (Nat.primeFactorsList (zcoeff R.relation 0).natAbs).dedup

theorem prime_of_mem_betaPrimes {R : ExactPowerBasisRing} {p : ℕ}
    (hp : p ∈ betaPrimes R) : p.Prime :=
  Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp hp)

theorem betaPrimes_pos {R : ExactPowerBasisRing} {p : ℕ} (hp : p ∈ betaPrimes R) :
    0 < (p : ℤ) :=
  Int.natCast_pos.mpr (prime_of_mem_betaPrimes hp).pos

/-- The finite places of the ring, one per prime dividing `|rel₀|`. -/
def betaPlaces (R : ExactPowerBasisRing) : List DisplayedFiniteAdelicCompletionPlace :=
  (betaPrimes R).attach.map fun p => levelPlace' R (p.1 : ℤ) (betaPrimes_pos p.2)

/-- The family of finite places of the ring; empty exactly when `β` is a unit. -/
def betaFamily (R : ExactPowerBasisRing) : DisplayedFiniteAdelicCompletionFamily :=
  ⟨R, betaPlaces R⟩

theorem betaPlaces_length (R : ExactPowerBasisRing) :
    (betaPlaces R).length = (betaPrimes R).length := by
  simp [betaPlaces]

/-- Every selected place is the closed-form place at a prime dividing `|rel₀|`. -/
theorem betaPlaces_get (R : ExactPowerBasisRing) (i : Fin (betaFamily R).places.length) :
    ∃ (p : ℕ) (hp : p ∈ betaPrimes R),
      (betaFamily R).places.get i = levelPlace' R (p : ℤ) (betaPrimes_pos hp) := by
  have hi : i.1 < (betaPrimes R).attach.length := by
    have := i.2
    simpa [betaFamily, betaPlaces] using this
  refine ⟨((betaPrimes R).attach[i.1]'hi).1, ((betaPrimes R).attach[i.1]'hi).2, ?_⟩
  have hget : (betaFamily R).places.get i = (betaFamily R).places[i.1] := List.get_eq_getElem
  rw [hget]
  simp [betaFamily, betaPlaces]

/-- The one-place family at a selected prime computes the same affine tower. -/
theorem betaFamily_affineTower_eq (R : ExactPowerBasisRing)
    (i : Fin (betaFamily R).places.length) {p : ℕ} (hp : p ∈ betaPrimes R)
    (hget : (betaFamily R).places.get i = levelPlace' R (p : ℤ) (betaPrimes_pos hp)) :
    (betaFamily R).affineTowerAt i =
      (levelFamily' R (p : ℤ) (betaPrimes_pos hp)).affineTowerAt ⟨0, by simp [levelFamily']⟩ := by
  unfold DisplayedFiniteAdelicCompletionFamily.affineTowerAt
  rw [hget]
  rfl

theorem betaFamily_valid (R : ExactPowerBasisRing) : (betaFamily R).Valid := by
  intro i
  obtain ⟨p, hp, hget⟩ := betaPlaces_get R i
  rw [betaFamily_affineTower_eq R i hp hget]
  exact levelFamily'_Valid R (p : ℤ) (betaPrimes_pos hp)
    (by simpa using prime_of_mem_betaPrimes hp) ⟨0, by simp [levelFamily']⟩

theorem betaFamily_powerValid (R : ExactPowerBasisRing) : (betaFamily R).PowerValid := by
  intro i
  obtain ⟨p, hp, hget⟩ := betaPlaces_get R i
  rw [hget]
  exact levelPrimePowerCertificate_valid R (p : ℤ) (betaPrimes_pos hp)

theorem betaFamily_strictContractive (R : ExactPowerBasisRing)
    (i : Fin (betaFamily R).places.length) :
    ((betaFamily R).affineTowerAt i).StrictBetaContractive := by
  obtain ⟨p, hp, hget⟩ := betaPlaces_get R i
  rw [betaFamily_affineTower_eq R i hp hget]
  exact levelFamily'_StrictBetaContractive R (p : ℤ) (betaPrimes_pos hp)
    (by simpa using prime_of_mem_betaPrimes hp) ⟨0, by simp [levelFamily']⟩

theorem betaFamily_cofinal (R : ExactPowerBasisRing)
    (i : Fin (betaFamily R).places.length) :
    ((betaFamily R).places.get i).tower.CofinalBasisDivisibility := by
  obtain ⟨p, hp, hget⟩ := betaPlaces_get R i
  rw [hget]
  show (levelTower (p : ℤ) (betaPrimes_pos hp) R.rank).CofinalBasisDivisibility
  exact levelTower_cofinalBasisDivisibility (p : ℤ) (betaPrimes_pos hp)
    (by simpa using (prime_of_mem_betaPrimes hp).two_le) R.rank

/-- No selected prime means the norm of `β` is a unit. -/
theorem natAbs_eq_one_of_betaPrimes_nil (R : ExactPowerBasisRing)
    (h0 : zcoeff R.relation 0 ≠ 0) (h : betaPrimes R = []) :
    (zcoeff R.relation 0).natAbs = 1 := by
  have hne : (zcoeff R.relation 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
  have h' : (Nat.primeFactorsList (zcoeff R.relation 0).natAbs).dedup = [] := h
  have h'' : Nat.primeFactorsList (zcoeff R.relation 0).natAbs = [] := by
    by_contra hne'
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne'
    have : q ∈ (Nat.primeFactorsList (zcoeff R.relation 0).natAbs).dedup := List.mem_dedup.mpr hq
    rw [h'] at this
    simp at this
  rw [Nat.primeFactorsList_eq_nil] at h''
  omega

/-- A unit `β` has no finite places. -/
theorem betaPrimes_eq_nil_of_unit (R : ExactPowerBasisRing)
    (h : (zcoeff R.relation 0).natAbs = 1) : betaPrimes R = [] := by
  simp [betaPrimes, h]

end Substitutions
end Implementation
