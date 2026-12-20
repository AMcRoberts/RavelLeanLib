import Implementation.Substitutions.SourceRowEigenfunctionData
import Foundations.Spectral.AdelicCharacter

/-! # Adelic realization of the Parry row eigenfunctions

The companion-solenoid character of `ParrySolenoidCoordinates` already has an exact
rational angle on every finite `PhaseSeedCode`.  The p-adic product formula identifies
that same positive exponential with the product of the local finite-place characters.
The Archimedean character has the opposite sign, so the two sides cancel on the rational
diagonal.

This is the bridge between the pre-existing Archimedean/real-flow eigenfunction and the
new p-adic digit characters.  No extra spectral hypothesis is introduced downstream.
-/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Spectral.AdelicCharacter

/-- The exact rational angle attached to a row/request/seed. -/
def adelicAngle (p : ParrySourceParam) (s : PhaseSeedCode) (r : FrequencyRequest) : ℚ :=
  seedCharacterAngle p s r

/-- Canonical finite-place support for an exact seed angle: its rational denominator. -/
def adelicDenominator (p : ParrySourceParam) (s : PhaseSeedCode) (r : FrequencyRequest) : ℕ :=
  (adelicAngle p s r).den

@[simp] theorem adelicDenominator_ne_zero
    (p : ParrySourceParam) (s : PhaseSeedCode) (r : FrequencyRequest) :
    adelicDenominator p s r ≠ 0 := by
  exact Rat.den_nz _

/-- The existing row eigenfunction value on an exact seed is exactly the product of the
p-adic local characters over the primes supporting that seed angle's denominator. -/
theorem seed_character_eq_finiteChar
    (p : ParrySourceParam) (s : PhaseSeedCode) (r : FrequencyRequest) :
    character p r (seedPhase p s) =
      finiteChar (adelicDenominator p s r) (adelicAngle p s r) := by
  rw [seed_character_value]
  unfold finiteChar adelicDenominator adelicAngle
  rw [PadicCharacter.prod_psi]
  · norm_num
  · exact Rat.den_nz _
  · exact dvd_rfl

/-- Exact Archimedean/finite-place cancellation for every row eigenfunction evaluated on
an exact seed.  This is diagonal triviality specialized to the actual row character. -/
theorem realChar_mul_seed_character_eq_one
    (p : ParrySourceParam) (s : PhaseSeedCode) (r : FrequencyRequest) :
    realChar ((adelicAngle p s r : ℚ) : ℝ) * character p r (seedPhase p s) = 1 := by
  rw [seed_character_eq_finiteChar]
  exact diagonalChar_eq_one (adelicDenominator p s r)
    (adelicDenominator_ne_zero p s r) (adelicAngle p s r) dvd_rfl

/-- The row's spectral payload augmented by the explicit finite-place realization of its
seed values.  The `isEigenfunction` theorem remains the already-proved real-flow theorem;
`seedAdelic` says that the same character is represented by the p-adic product on every
exact seed. -/
structure AdelicRowEigenfunctionData (p : ParrySourceParam) extends RowEigenfunctionData p where
  seedAdelic : ∀ (s : PhaseSeedCode) (r : FrequencyRequest),
    character r (seedPhase p s) =
      finiteChar (adelicDenominator p s r) (adelicAngle p s r)
  diagonalTrivial : ∀ (s : PhaseSeedCode) (r : FrequencyRequest),
    realChar ((adelicAngle p s r : ℚ) : ℝ) * character r (seedPhase p s) = 1

/-- Canonical adelic row package.  It is total for every source that has reached this stage. -/
noncomputable def adelicRowEigenfunctionData (p : ParrySourceParam) :
    AdelicRowEigenfunctionData p where
  toRowEigenfunctionData := rowEigenfunctionData p
  seedAdelic := by
    intro s r
    exact seed_character_eq_finiteChar p s r
  diagonalTrivial := by
    intro s r
    exact realChar_mul_seed_character_eq_one p s r

/-- No new semantic gate is introduced by the adelic weld: every already-admitted row gets
its full real-flow eigenfunction together with the matching p-adic realization. -/
theorem adelic_row_total :
    ∀ p : ParrySourceParam, Nonempty (AdelicRowEigenfunctionData p) := by
  intro p
  exact ⟨adelicRowEigenfunctionData p⟩

end Implementation.Substitutions.SourceCoordinates
