import Foundations.Substitutions.ParrySourceParam
import Foundations.Substitutions.GreedyCertOracle
import Foundations.Substitutions.GreedyBoundCertificateCompleteness

/-!
# The constructive choice function on `ParrySourceParam`

For a relation the irreducible Pisot law admits and an accepted certificate, the
Parry data is computed by `parryChoice` (exact integer arithmetic) and equals the
classical data used throughout the constructor. Completeness, that every admitted
relation has an accepted certificate, is `ParrySourceParam.exists_certificate`.
-/

namespace Foundations.Substitutions

open ParryReturn

/-- Every admitted relation has an accepted certificate (completeness). -/
theorem ParrySourceParam.exists_certificate (p : ParrySourceParam) :
    ∃ C : GreedyBoundCertificate p.1, C.check = true :=
  ⟨p.certificate,p.checked⟩

/-- The computed Parry data of an admitted relation, from an accepted certificate. -/
def ParrySourceParam.choice (p : ParrySourceParam) (C : GreedyBoundCertificate p.1)
    (hc : C.check = true) : Option ScanResult :=
  parryChoice C hc p.law

/-- The computed data equals the classical data of the constructor. -/
theorem ParrySourceParam.choice_eq (p : ParrySourceParam) (C : GreedyBoundCertificate p.1)
    (hc : C.check = true) :
    p.choice C hc = some ⟨greedyDigits p.domain, greedyCut p.domain, greedyWrap p.domain⟩ :=
  parryChoice_eq_classical C hc p.law p.domain

end Foundations.Substitutions
