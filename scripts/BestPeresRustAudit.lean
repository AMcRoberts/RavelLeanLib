import PisotProof

/-! The follow-up theorems and their axioms. -/

open PisotSpec Foundations.Substitutions.Model

example : LinearCarrierPrinciple := LinearCarrier.linearCarrierPrinciple
example : LinearCarrierPrinciple ↔ PisotConjectureTrap := ConjectureEquivalents.linearCarrier_iff
example : NeverHalts ↔ PisotConjectureTrap := ConjectureEquivalents.neverHalts_iff

#check @PisotMassGap.pisot_gap

#print axioms PisotSpec.main_theorem
#print axioms PisotSpec.LinearCarrier.linearCarrierPrinciple
#print axioms PisotSpec.ConjectureEquivalents.linearCarrier_iff
#print axioms PisotSpec.ConjectureEquivalents.neverHalts_iff
#print axioms PisotSpec.ConjectureEquivalents.noOwnedTrap_iff
#print axioms PisotSpec.ConjectureEquivalents.trapRelationOwned_iff
#print axioms PisotSpec.ConjectureEquivalents.seamHoldingOwned
#print axioms PisotSpec.ConjectureEquivalents.no_patch_trap
#print axioms PisotSpec.ConjectureEquivalents.no_ownedTrapU
#print axioms Foundations.Substitutions.Model.UnmatchedOverlap.exists_unmatched
#print axioms Foundations.Substitutions.Model.PisotMassGap.ground_energy_pos
#print axioms Foundations.Substitutions.Model.PisotMassGap.transfer_gap
#print axioms Foundations.Substitutions.Model.PisotMassGap.pisot_gap
#print axioms Foundations.Substitutions.Model.PisotAbsorption.packet_consequences
#print axioms Foundations.Substitutions.Model.PisotAbsorption.no_twisted_fixed
#print axioms Foundations.Substitutions.Model.PisotAbsorption.source_budget
#print axioms Foundations.Substitutions.Model.OffsetMotion.not_still
#print axioms Foundations.Substitutions.Model.NativeMass.velocity_zero_iff
#print axioms Foundations.Substitutions.Model.NativeMass.velocity_ne_zero
#print axioms Foundations.Substitutions.Model.NativeMass.massGap_pos
#print axioms Foundations.Substitutions.Model.NativeMass.irreduciblePisot_massGap

/-! Dan Rust's S-adic extension: Theorems A and B for every compatible family, at its canonical
geometric context, with no premise. -/

open PisotSpec.SadicCommonMatrix in
example {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d) (σ : ℕ → F.ι) :
    (canonicalCtx F).volumeA σ = 1 := sadic_volume_eq_one F σ

#print axioms PisotSpec.LatticeNoTrap.no_pair_family
#print axioms PisotSpec.SadicCommonMatrix.canonicalCtx
#print axioms PisotSpec.SadicCommonMatrix.sadic_noTrap
#print axioms PisotSpec.SadicCommonMatrix.sadic_volume_eq_one
#print axioms PisotSpec.SadicCommonMatrix.sadic_is_tiling
#print axioms PisotSpec.SadicCommonMatrix.sadic_subtile_measure
#print axioms PisotSpec.SadicCommonMatrix.sadic_subtiles_measure_disjoint
#print axioms PisotSpec.SadicCommonMatrix.sadic_fundamental_domain
#print axioms PisotSpec.SadicCommonMatrix.sadic_dynamics
