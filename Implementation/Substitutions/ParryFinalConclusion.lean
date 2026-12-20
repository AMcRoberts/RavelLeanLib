import Implementation.Substitutions.ParryBoundaryClosed
import Foundations.Substitutions.Semantics

/-!
# The law-level producer surface for the Parry constructor

`FinalConclusionImpl` is the producer/consumer surface the law-level conclusion is
stated on.  For the Parry constructor the producer is the universal constructor itself and
the consumer is the closed Boundary certificate `parryBoundaryClosed`, which depends on
nothing but the relation (a `ParrySourceParam` is exactly a relation the irreducible
internal law admits) and the selected prime place.
-/

namespace Implementation.Substitutions

open Foundations.Substitutions Foundations.Substitutions.Semantics

/-- The local-field carrier: the product over the primes dividing `|rel₀|`, from the
constructor's ring. -/
abbrev parryCarrier (p : ParrySourceParam) : Type :=
  betaLocal (universalSourceConstructor parrySchema () () p).ring

/-- The Boundary certificate of an admitted relation, from the relation alone. -/
noncomputable def parryBoundary (p : ParrySourceParam) :
    ConstructorSemanticCertificate parrySchema () () p (parryCarrier p) :=
  parryBoundaryClosed () () p

/-- **The law-level conclusion for one admitted relation**: the exact geometric
conclusions (strong coincidence, gap-rank descent on the exact Γ carrier, compact MT
subtiles, the completed graph-directed equations), built from the relation alone. -/
noncomputable def parryConclusionWitness (p : ParrySourceParam) :
    LawConclusionWitness parrySchema () () p (parryCarrier p) :=
  { family := { ring := (parryBoundary p).ring, places := (parryBoundary p).places }
    certificate := (parryBoundary p).toConclusionCertificate
    final := (parryBoundary p).toConclusionCertificate.finalConclusions }

/-- **The Parry producer surface.**  The producer is the universal constructor; the
consumer succeeds with the closed Boundary conclusion.  The law annotates the execution
and is the internal method law, which every `ParrySourceParam` already satisfies. -/
noncomputable def parryFinalConclusionImpl :
    FinalConclusionImpl parrySchema () () (fun p => GreedyMethod.InternalLaw p.1) parryCarrier :=
  { producer := fun p => universalSourceConstructor parrySchema () () p
    consumer := fun p _ _ _ => .success (parryConclusionWitness p) }

/-- Every admitted relation has the law-level conclusion. -/
theorem parry_lawConclusion (p : ParrySourceParam) :
    LawConclusion parrySchema () () p (parryCarrier p) :=
  ⟨parryConclusionWitness p⟩

/-- The exact geometric conclusions of an admitted relation, in the form the worked
examples print: strong coincidence, gap-rank descent, compact MT subtiles, completed GIFS;
no tiling or pure-discrete-spectrum conclusion is asserted here. -/
theorem parry_finalConclusions (p : ParrySourceParam) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
        (parryConclusionWitness p).certificate.substitution ∧
      (∀ b, IsCompact ((parryConclusionWitness p).certificate.mtSubtile b)) :=
  ⟨(parryConclusionWitness p).final.1, (parryConclusionWitness p).final.2.2.1⟩


#print axioms parry_lawConclusion

end Implementation.Substitutions
