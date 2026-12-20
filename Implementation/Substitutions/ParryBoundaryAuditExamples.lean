import Implementation.Substitutions.ParryBoundaryAudit
import Implementation.Substitutions.SourceNeighborCertifiedRows

namespace Implementation.Substitutions
open SourceNeighborCertifiedRows

/- A zero calculation allowance does not erase the Boundary's coverage proof. -/
-- #eval IO.println (boundaryAuditReport fibonacci { coincidenceWork := 0 })
-- 
example : BoundaryComponent.coincidence.Certified fibonacci :=
  boundaryComponent_certified fibonacci .coincidence

example (entry : BoundaryComponentDiagnostic fibonacci)
    (h : entry ∈ boundaryComponentDiagnostics fibonacci { coincidenceWork := 0 }) :
    entry.component.Certified fibonacci :=
  boundaryAudit_coverage_preserved fibonacci _ entry h

end Implementation.Substitutions
