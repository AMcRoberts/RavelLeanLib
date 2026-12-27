import Foundations.Substitutions.Dynamics.ConjectureEquivalents
import Foundations.Substitutions.Dynamics.PisotResolution

/-! The central statement of RavelLeanLib. The tiling-flow formulation
is exported separately as `Resolution.invertiblePisot_tiling_spectrum`. -/

namespace PisotSpec

/-- The certificate automaton never halts, the Linear Carrier Principle holds,
and both statements are equivalent to the Pisot conjecture in trap form. -/
theorem main_theorem :
    NeverHalts ∧ LinearCarrierPrinciple ∧ PisotConjectureTrap ∧
      (NeverHalts ↔ LinearCarrierPrinciple) ∧
      (LinearCarrierPrinciple ↔ PisotConjectureTrap) :=
  ⟨Resolution.neverHalts, LinearCarrier.linearCarrierPrinciple,
    Resolution.pisot_conjecture,
    ConjectureEquivalents.neverHalts_iff.trans ConjectureEquivalents.linearCarrier_iff.symm,
    ConjectureEquivalents.linearCarrier_iff⟩

end PisotSpec
