import Foundations.Substitutions.Model.PacketParityUnitary
import Foundations.Substitutions.Model.Diamagnetic
import Foundations.Substitutions.Model.PacketHorizon

namespace Foundations.Substitutions.Model.PacketSwap

open Foundations.Substitutions.Dynamics.SurvivalMass

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Label Node : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
  {C : CompletePacket Label Node ℝ} (S : PacketSwap C)

/-- The two actual target sheets determine the voltage. Positive entries
retain their original indexed multiplicities in same/oppositeSheet. -/
noncomputable def parityKernel : Kernel S.Orbit Unit (S.Orbit ⊕ S.Orbit) where
  target _ _ e := Sum.elim id id e
  weight i _ e := Sum.elim (S.sameSheet i) (S.oppositeSheet i) e
  nonneg i _ e := by
    cases e with
    | inl j => exact C.survival_nonnegative _ _
    | inr j => exact C.survival_nonnegative _ _
  row_le i _ := by
    rw [Fintype.sum_sum_type]
    change (∑ j, S.sameSheet i j)+(∑ j, S.oppositeSheet i j) ≤ 1
    rw [← Finset.sum_add_distrib]
    have original := C.survival_substochastic (S.representative i)
    rw [SwapSheetRank.sum_by_orbits (ι := fun i => S.ncEquiv i) (hι := S.nc_involutive)
      (hfree := S.nc_free)] at original
    exact original

def oddPhase : S.Orbit → Unit → (S.Orbit ⊕ S.Orbit) → ℂ :=
  fun _ _ e => Sum.elim (fun _ => 1) (fun _ => -1) e

theorem oddPhase_norm (i : S.Orbit) (e : S.Orbit ⊕ S.Orbit) : ‖S.oddPhase i () e‖ ≤ 1 := by
  cases e <;> simp [oddPhase]

theorem parity_neutral_transfer (f : S.Orbit → ℝ) :
    S.parityKernel.transfer () f=(S.sameSheet+S.oppositeSheet).mulVec f := by
  funext i
  simp [Kernel.transfer,parityKernel,Fintype.sum_sum_type,Matrix.mulVec,dotProduct,
    add_mul,Finset.sum_add_distrib]

theorem parity_odd_transfer (f : S.Orbit → ℂ) :
    twistedTransfer S.parityKernel S.oddPhase () f=
      ((S.sameSheet-S.oppositeSheet).map Complex.ofReal).mulVec f := by
  funext i
  simp [twistedTransfer,parityKernel,oddPhase,Fintype.sum_sum_type,Matrix.mulVec,dotProduct,
    Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,sub_eq_add_neg,
    add_mul,Finset.sum_add_distrib]

theorem parity_neutral_boundary : kernelNeutralBoundary S.parityKernel ()=
    1-(S.sameSheet+S.oppositeSheet) := by
  have coordinate (f : S.Orbit → ℝ) : (kernelNeutralBoundary S.parityKernel ()).mulVec f=
      (1-(S.sameSheet+S.oppositeSheet)).mulVec f := by
    rw [kernelNeutralBoundary,LinearMap.toMatrix'_mulVec]
    change f-S.parityKernel.transfer () f=(1-(S.sameSheet+S.oppositeSheet)).mulVec f
    rw [S.parity_neutral_transfer,Matrix.sub_mulVec,Matrix.one_mulVec]
  exact Matrix.mulVec_injective (funext coordinate)

/-- Diamagnetic lower bound for the original packet's licensed odd sector.
The neutral coefficient is the actual least energy of the even R+S sector. -/
theorem actual_parity_diamagnetic [Nonempty S.Orbit] (f : S.Orbit → ℂ) :
    kernelNeutralGroundEnergy S.parityKernel ()*(∑ i, ‖f i‖^2) ≤
      ∑ i, ‖f i-((S.sameSheet-S.oppositeSheet).map Complex.ofReal).mulVec f i‖^2 := by
  have bound := twisted_diamagnetic_ground_energy_all S.parityKernel S.oddPhase () S.oddPhase_norm f
  rw [S.parity_odd_transfer] at bound
  exact bound

noncomputable def evenHamiltonian : Matrix S.Orbit S.Orbit ℝ :=
  (1-(S.sameSheet+S.oppositeSheet)).transpose*(1-(S.sameSheet+S.oppositeSheet))

noncomputable def oddHamiltonian : Matrix S.Orbit S.Orbit ℝ :=
  (1-(S.sameSheet-S.oppositeSheet)).transpose*(1-(S.sameSheet-S.oppositeSheet))

noncomputable def evenGroundEnergy [Nonempty S.Orbit] : ℝ :=
  kernelNeutralGroundEnergy S.parityKernel ()

noncomputable def oddGroundEnergy [Nonempty S.Orbit] : ℝ :=
  leastEigenvalue S.oddHamiltonian
    (by
      have positive : S.oddHamiltonian.PosSemidef := by
        simpa only [oddHamiltonian,Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self
            (1-(S.sameSheet-S.oppositeSheet) : Matrix S.Orbit S.Orbit ℝ)
      exact positive.isHermitian)

theorem evenGroundEnergy_eq_kernel [Nonempty S.Orbit] :
    S.evenGroundEnergy=kernelNeutralGroundEnergy S.parityKernel () := rfl

/-- The charge response used by every model row is an actual difference
of ground energies, with nonnegativity derived for its native sectors. -/
theorem native_charge_energy_order [Nonempty S.Orbit] : S.evenGroundEnergy ≤ S.oddGroundEnergy := by
  apply gram_leastEigenvalue_lower (1-(S.sameSheet-S.oppositeSheet)) S.evenGroundEnergy
  intro f
  have bound := S.actual_parity_diamagnetic (fun i => (f i:ℂ))
  have castAction (i : S.Orbit) :
      ((S.sameSheet-S.oppositeSheet).map Complex.ofReal).mulVec (fun i => (f i:ℂ)) i=
        ((S.sameSheet-S.oppositeSheet).mulVec f i:ℂ) := by
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [castAction] at bound
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at bound
  rw [← S.evenGroundEnergy_eq_kernel] at bound
  simpa only [Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply] using bound

noncomputable def chargeExcess [Nonempty S.Orbit] : ℝ := S.oddGroundEnergy-S.evenGroundEnergy

theorem chargeExcess_nonnegative [Nonempty S.Orbit] : 0 ≤ S.chargeExcess :=
  sub_nonneg.mpr S.native_charge_energy_order

end Foundations.Substitutions.Model.PacketSwap
