import Implementation.Substitutions.SourceLocalFactor
import Foundations.Spectral.RationalBetaCompanion
import Foundations.Substitutions.Geometry.ExactGamma

/-!
# Bounded-slab finiteness of the localized return carrier

The points of `betaLocalizedReturnCarrier` with bounded real coordinates and bounded
β-primary images at the primes of `|rel₀|` form a finite set.  This is exact algebra:
the carrier is `β`-localised integers, the local bound controls the denominator at the
primes of `det`, and `det` is a unit everywhere else.
-/

namespace Implementation
namespace Substitutions

open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Spectral.BetaPrimary Foundations.Substitutions.Geometry.ExactGamma
open Foundations.WordSubstitution Foundations.Substitutions.Dynamics

theorem rationalBetaPowMul_eq_iterate (R : ExactPowerBasisRing) (m : ℕ)
    (q : QCoordinateState R.rank) :
    rationalBetaPowMul R m q = (⇑(ratAct (betaCompanionMatrix R)))^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rationalBetaPowMul_succ, Function.iterate_succ_apply', ih,
      rationalBetaMul_eq_ratAct]

theorem betaPrimes_toFinset_prime (R : ExactPowerBasisRing) :
    ∀ ℓ ∈ (betaPrimes R).toFinset, ℓ.Prime := fun _ h =>
  prime_of_mem_betaPrimes (List.mem_toFinset.1 h)

theorem not_dvd_det_of_not_mem_betaPrimes (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ℓ ∉ (betaPrimes R).toFinset)
    (hrel0 : zcoeff R.relation 0 ≠ 0) : ¬ (ℓ : ℤ) ∣ (betaCompanionMatrix R).det := by
  intro hd
  rw [betaCompanionMatrix_det R hn] at hd
  have h1 : (ℓ : ℤ) ∣ zcoeff R.relation 0 := by
    rcases (Prime.dvd_mul (Nat.prime_iff_prime_int.1 hℓ)).1 hd with h2 | h2
    · exfalso
      have h3 : ℓ ∣ ((-1 : ℤ) ^ R.rank).natAbs := Int.natCast_dvd.1 h2
      simp only [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow] at h3
      exact hℓ.one_lt.ne' (Nat.dvd_one.1 h3)
    · exact h2
  apply h
  rw [List.mem_toFinset, betaPrimes, List.mem_dedup]
  exact (Nat.mem_primeFactorsList (Int.natAbs_ne_zero.2 hrel0)).2 ⟨hℓ, Int.natCast_dvd.1 h1⟩

/-- **Bounded slab of the localized return carrier is finite.** -/
theorem betaLocalizedReturnCarrier_slab_finite {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (hn : 0 < R.rank) (hrel0 : zcoeff R.relation 0 ≠ 0)
    (σ : Substitution B) (AT : AlphabetTable B) (weight : B → ZVector) (ρ Bd : ℝ) :
    Set.Finite {q : QCoordinateState R.rank |
      q ∈ betaLocalizedReturnCarrier R σ AT weight ∧ (∀ i, |(q i : ℝ)| ≤ Bd) ∧
      ∀ i : Fin (betaPrimes R).length,
        ‖mk ((betaPrimes R).get i) (betaCompanionMatrix R)
          (fun j => ((q j : ℚ) : ℚ_[(betaPrimes R).get i]))‖ ≤ ρ} := by
  have hdet := companion_det_ne_zero R hn hrel0
  refine (finite_bounded_slab (betaCompanionMatrix R) hdet (betaPrimes R).toFinset
    (betaPrimes_toFinset_prime R)
    (fun ℓ hℓ hnS => not_dvd_det_of_not_mem_betaPrimes R hn ℓ hℓ hnS hrel0) ρ Bd).subset ?_
  rintro q ⟨⟨m, v, _, hv⟩, hB, hloc⟩
  refine ⟨⟨m, fun i => zcoeff (latticePowerBasisVector R.rank AT weight v) i.1, ?_⟩, hB, ?_⟩
  · rw [← rationalBetaPowMul_eq_iterate, hv]
    rfl
  · intro ℓ hℓ
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hℓ)
    exact hloc i

end Substitutions
end Implementation
