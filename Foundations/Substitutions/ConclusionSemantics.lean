import Foundations.Substitutions.Semantics

namespace Foundations.Substitutions.Conclusion

open Foundations.Substitutions
open Implementation.Substitutions
open Foundations.Substitutions.Semantics
open Foundations.FiniteAdelicCarrier.Executable

noncomputable def _root_.Foundations.Substitutions.ConstructorSemanticCertificate.constructorConclusionCertificate
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    AdelicBargeKwapiszConclusionCertificate
      (Fin ((S.at o l).alphabetLength p)) L
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily) := by
  exact B.toConclusionCertificate

end Foundations.Substitutions.Conclusion
