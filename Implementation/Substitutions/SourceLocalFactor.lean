import Implementation.Substitutions.SourcePlaces
import Foundations.Spectral.QNativePadicLocalField
import Foundations.Spectral.QNativeLocalFieldRealization
import Foundations.Spectral.BetaPrimaryLocal

/-!
# The β-primary local factor, from the ring alone

At each prime dividing the norm of `β` the local carrier is the **β-primary** part of the
power-basis space over `ℚ_p`: the quotient by the unit part (`Foundations.Spectral.
BetaPrimary`), on which the companion matrix is a homeomorphism that drives every point to
zero.  Unit directions, where `β` is an isometry, are not part of the carrier.  A unit `β`
has no primes and the carrier is a point.  Nothing here is a choice: the primes are those of
`|rel₀|` and the quotient is determined by the companion matrix.
-/

namespace Implementation
namespace Substitutions

open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Spectral.BetaPrimary

instance betaPrime_fact (R : ExactPowerBasisRing) (i : Fin (betaPrimes R).length) :
    Fact (Nat.Prime ((betaPrimes R).get i)) :=
  ⟨prime_of_mem_betaPrimes (List.get_mem _ _)⟩

/-- The local carrier: the β-primary part at each selected prime. -/
abbrev betaLocal (R : ExactPowerBasisRing) : Type :=
  (i : Fin (betaPrimes R).length) → Prim ((betaPrimes R).get i) (betaCompanionMatrix R)

theorem companion_det_ne_zero (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hrel0 : zcoeff R.relation 0 ≠ 0) : (betaCompanionMatrix R).det ≠ 0 := by
  rw [betaCompanionMatrix_det R hn]
  intro h
  have h2 : zcoeff R.relation 0 = 0 := by
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (pow_ne_zero _ (by norm_num))
    · exact h1
  exact hrel0 h2

/-- The β-primary image of a power-basis vector at the `i`-th selected prime. -/
noncomputable def betaPoint (R : ExactPowerBasisRing) (x : ZVector)
    (i : Fin (betaPrimes R).length) :
    Prim ((betaPrimes R).get i) (betaCompanionMatrix R) :=
  mk ((betaPrimes R).get i) (betaCompanionMatrix R)
    (padicPoint R ((betaPrimes R).get i) x)

/-- The local-field realization of the ring over all selected places, on the β-primary
carrier. -/
noncomputable def betaLocalFactor (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hrel0 : zcoeff R.relation 0 ≠ 0) :
    QNativeLocalFieldRealization (betaFamily R) (betaLocal R) where
  point x := fun i => betaPoint R x i
  affineHomeomorph digit :=
    Homeomorph.piCongrRight fun i =>
      (primHomeo ((betaPrimes R).get i) (betaCompanionMatrix R)
        (companion_det_ne_zero R hn hrel0)).trans
        (Homeomorph.addRight (betaPoint R digit i))
  affine_pointOfVector digit x := by
    funext i
    have hn' := companion_det_ne_zero R hn hrel0
    show primAct ((betaPrimes R).get i) (betaCompanionMatrix R) hn' (betaPoint R x i) +
        betaPoint R digit i = betaPoint R (zadd R.rank digit (R.betaMul x)) i
    unfold betaPoint
    rw [primAct_mk]
    have h1 : act ((betaPrimes R).get i) (betaCompanionMatrix R)
        (padicPoint R ((betaPrimes R).get i) x) =
        padicPoint R ((betaPrimes R).get i) (R.betaMul x) := by
      rw [padicPoint_betaMul R _ hn]
      rfl
    rw [h1, padicPoint_zadd, map_add, add_comm]

theorem betaLocal_bounded_image (R : ExactPowerBasisRing) (S : Set ZVector) :
    Bornology.IsBounded ((fun x i => betaPoint R x i) '' S) := by
  rw [← Bornology.forall_isBounded_image_eval_iff]
  intro i
  have hb : ∀ x, ‖betaPoint R x i‖ ≤ 1 := by
    intro x
    refine (norm_mk_le _ _ _).trans ?_
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    exact padicPoint_norm_le_one R _ x j
  rw [Metric.isBounded_iff_subset_closedBall (0 : Prim ((betaPrimes R).get i)
    (betaCompanionMatrix R))]
  refine ⟨1, ?_⟩
  rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
  simpa using hb x

/-- **β-contraction of the local factor**: at every selected prime the companion matrix
drives every point of the carrier to zero.  Unit directions are not in the carrier. -/
theorem betaLocal_contracting (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hrel0 : zcoeff R.relation 0 ≠ 0) (i : Fin (betaPrimes R).length)
    (z : Prim ((betaPrimes R).get i) (betaCompanionMatrix R)) :
    Filter.Tendsto (fun k => (primAct ((betaPrimes R).get i) (betaCompanionMatrix R)
      (companion_det_ne_zero R hn hrel0))^[k] z) Filter.atTop (nhds 0) :=
  primAct_tendsto_zero _ _ _ z

end Substitutions
end Implementation
