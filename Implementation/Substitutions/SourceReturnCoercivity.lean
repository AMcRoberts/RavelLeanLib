import Implementation.Substitutions.SourceReturnTransport
import Foundations.WordSubstitution.ReturnTransportCoercivity
import Foundations.WordSubstitution.OccurrenceGaugeCoercivity

/-! The actual uniform source's checked return word derives the finite
coercivity coefficient. No extra source certificate or family adapter is
an input. This is not NC-to-transport extraction. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.WordSubstitution Foundations.WordSubstitution.ReturnTransportCoercivity

namespace SourcePairReturn

theorem source_unitary_return_energy_coercivity (p : SourceData) :
    ∃ C : ℕ, 0 < C ∧ ∀ {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
      (g : Fin p.N → unitary R) (a : Fin p.N),
      ‖(g a:R)-1‖^2 ≤ (C:ℝ)^2 * returnEnergy (returnTestWord p) g :=
  unitary_return_energy_coercivity (returnTestWord p)
    (returnTestWord_certificate p).1 (returnTestWord_certificate p).2

/-- Actual source occurrences may carry different transports even when
their labels agree. The conclusion is gauge-relative, with no presumed
descent of transport to the original alphabet. -/
theorem source_occurrence_energy_coercivity (p : SourceData)
    {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    (u : ℕ → unitary R) (i : ℕ) (hi : i+1<(returnTestWord p).length) :
    dist (u i)
      ((OccurrenceGaugeCoercivity.chart (returnTestWord p) u (returnTestWord p)[i])⁻¹ *
        OccurrenceGaugeCoercivity.chart (returnTestWord p) u (returnTestWord p)[i+1])^2 ≤
      4 * OccurrenceGaugeCoercivity.returnEnergy (returnTestWord p) u :=
  OccurrenceGaugeCoercivity.occurrence_energy_coercivity unitary_dist_left unitary_dist_right
    (returnTestWord p) u i hi

end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
