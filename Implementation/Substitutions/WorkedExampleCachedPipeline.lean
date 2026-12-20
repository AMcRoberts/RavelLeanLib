import Foundations.Substitutions.ParryConstructorHistories
import Foundations.Substitutions.RelationConstructorFamily
import Foundations.Substitutions.ComponentActions.HistoryMultiplicity
import Foundations.Substitutions.ComponentActions.HistorySpectralFamily
import Foundations.Substitutions.ComponentActions.HistorySummary
import Foundations.Substitutions.ComponentActions.CofinalHistoryFromVisits
import Foundations.Substitutions.ComponentActions.PeriodicContextVisits
import Foundations.Substitutions.ComponentActions.OrderedBinaryTransport
import Foundations.Substitutions.ComponentActions.PrimaryComponentActions
import Foundations.Substitutions.ComponentActions.IntegralComponentGluing
import Foundations.Substitutions.ComponentActions.OrderedWordMemory
import Foundations.Substitutions.Geometry.ExactPhysicalCoordinates
import Foundations.Substitutions.Geometry.HistoryPhysicalMeasurability
import Foundations.Substitutions.Geometry.PhysicalWordRepointing
import Foundations.Substitutions.Geometry.PhysicalHistoryFibres
import Foundations.Substitutions.Geometry.ExactCanonicalEncoding
import Foundations.Substitutions.Geometry.UniformRoofOwner
import Implementation.Substitutions.WorkedExampleLawReport
import Implementation.Substitutions.ParryBoundaryAudit
import Implementation.Substitutions.SourceNeighborStored
import Implementation.Substitutions.SourceSpectralReport
import Implementation.Substitutions.SourceSpectralData

/-! Reporting imports for cached examples. Constructor definitions and
history proofs remain in Foundations. The existing Parry backend is the
compatibility instance; general physical coverage is not asserted here. -/
namespace Implementation.Substitutions
open Foundations.Substitutions

def constructorHistoryReport (p : ParrySourceParam) : String :=
  let source := parryHistorySource p
  "         sigma (constructor output) = " ++ reprStr source.orderedWords ++ "\n" ++
  "         ordered emissions (source,offset,letter,before,after) = " ++
    reprStr source.eventCoordinates ++ "\n" ++
  "         unreduced prefix counts = " ++ reprStr source.unreducedPrefixes ++ "\n" ++
  "         additive prefix coordinates = " ++ reprStr source.additivePrefixes ++ "\n" ++
  "         incidence polynomial (Q, ascending) = " ++ reprStr source.incidencePolynomial ++ "\n" ++
  "         full relation/operator correspondence = " ++
    (if source.fullRelationCheck then "CHECKED" else
      "MISMATCH (this realization does not realize the supplied full relation)") ++ "\n"

end Implementation.Substitutions
