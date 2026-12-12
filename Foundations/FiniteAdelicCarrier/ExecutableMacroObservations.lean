import Mathlib
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.FiniteAdelicCarrier.TransportAncestry

namespace Foundations.FiniteAdelicCarrier.Executable

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]


open ExactReturnCarrierMacroLift

/-- Observe one exact vector through `N` quotient levels at every selected
finite place.  This is finite executable data cut from the displayed
completion towers; the exact integer vector remains authoritative. -/
def finiteAdelicVectorTrace
    (F : DisplayedFiniteAdelicCompletionFamily) (N : ℕ) (x : ZVector) :
    List (List ZVector) :=
  (List.finRange F.places.length).map (fun i =>
    (((F.places.get i).tower.finitePrefixLadder N).trace x).residueVectors)

@[simp] theorem finiteAdelicVectorTrace_length
    (F : DisplayedFiniteAdelicCompletionFamily) (N : ℕ) (x : ZVector) :
    (finiteAdelicVectorTrace F N x).length = F.places.length := by
  simp [finiteAdelicVectorTrace]

/-- Observe one exact macro transport simultaneously in the faithful rational
window and at every selected finite place and precision. -/
def observeFiniteAdelicMacroTransport
    {R : ExactPowerBasisRing}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (s : ExactMacroTransportSignature R) :
    FiniteAdelicMacroTransportObservation R where
  exact := s
  qLeft := rationalizeZVector R.rank s.leftPrefix
  qRight := rationalizeZVector R.rank s.rightPrefix
  qDefect := rationalizeZVector R.rank s.defect
  qReturn := rationalizeZVector R.rank s.returnCocycle
  localLeft := finiteAdelicVectorTrace F precision s.leftPrefix
  localRight := finiteAdelicVectorTrace F precision s.rightPrefix
  localDefect := finiteAdelicVectorTrace F precision s.defect
  localReturn := finiteAdelicVectorTrace F precision s.returnCocycle

@[simp] theorem observeFiniteAdelicMacroTransport_localLeft_length
    {R : ExactPowerBasisRing}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (s : ExactMacroTransportSignature R) :
    (observeFiniteAdelicMacroTransport F precision s).localLeft.length = F.places.length := by
  simp [observeFiniteAdelicMacroTransport,
    finiteAdelicVectorTrace_length]

@[simp] theorem observeFiniteAdelicMacroTransport_localRight_length
    {R : ExactPowerBasisRing}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (s : ExactMacroTransportSignature R) :
    (observeFiniteAdelicMacroTransport F precision s).localRight.length = F.places.length := by
  simp [observeFiniteAdelicMacroTransport,
    finiteAdelicVectorTrace_length]

@[simp] theorem observeFiniteAdelicMacroTransport_localDefect_length
    {R : ExactPowerBasisRing}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (s : ExactMacroTransportSignature R) :
    (observeFiniteAdelicMacroTransport F precision s).localDefect.length = F.places.length := by
  simp [observeFiniteAdelicMacroTransport,
    finiteAdelicVectorTrace_length]

@[simp] theorem observeFiniteAdelicMacroTransport_localReturn_length
    {R : ExactPowerBasisRing}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (s : ExactMacroTransportSignature R) :
    (observeFiniteAdelicMacroTransport F precision s).localReturn.length = F.places.length := by
  simp [observeFiniteAdelicMacroTransport,
    finiteAdelicVectorTrace_length]

/-- Adelic observation of a certified lifted path.  The certificate remains the
source of truth; the observation is only a view of its exact target transport. -/
def ExactReturnCarrierMacroLift.ExactMacroPathLiftCertificate.observeFiniteAdelicTransport
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (c : ExactMacroPathLiftCertificate L) :
    FiniteAdelicMacroTransportObservation R :=
  observeFiniteAdelicMacroTransport F precision c.transport

/-- Realize one certified component witness adelically without changing its
relation-valued component semantics. -/
def ExactReturnCarrierMacroLift.ExactMacroComponentWitness.observeFiniteAdelic
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (w : ExactMacroComponentWitness L) :
    FiniteAdelicComponentLiftObservation L where
  sourceSize := w.sourceComponent.length
  targetSize := w.targetComponent.length
  sourceStart := w.path.sourceStart
  sourceEnd := w.path.sourceEnd
  targetStart := w.path.targetStart
  targetEnd := w.path.targetEnd
  sourceClosed := decide (w.path.sourceEnd = w.path.sourceStart)
  targetClosed := decide (w.path.targetEnd = w.path.targetStart)
  transport := w.path.observeFiniteAdelicTransport F precision

/-- Closed lifted path channels with their complete rational/local fingerprints.
Parallel channels are retained; no deduplication by endpoint or component is
performed because distinct holonomy channels may share the same finite base. -/
def closedMacroFiniteAdelicObservations
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (certs : List (ExactMacroPathLiftCertificate L)) :
    List (FiniteAdelicMacroTransportObservation R) :=
  (closedMacroPathCertificates certs).map
    (ExactMacroPathLiftCertificate.observeFiniteAdelicTransport F precision)

/-- Visibility rows for all closed lifted channels.  This is deliberately a
whole-room diagnostic: it exposes every parallel recurrent channel at once. -/
def closedMacroAdelicVisibilityRows
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (certs : List (ExactMacroPathLiftCertificate L)) :
    List MacroAdelicVisibilityRow :=
  (closedMacroFiniteAdelicObservations F precision certs).map
    FiniteAdelicMacroTransportObservation.visibility

/-- Any finite adelic observation is a view of the same exact all-level
transport witness.  Precision and place selection affect only the observation,
not the underlying certified channel. -/
def ExactReturnCarrierMacroLift.AllLevelMacroLiftNaturality.observeFiniteAdelic
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (N : AllLevelMacroLiftNaturality L)
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (q : ExactClosedSourceReturn L.source) :
    FiniteAdelicMacroTransportObservation R :=
  observeFiniteAdelicMacroTransport F precision (N.exactTransport q)

/-- Finite adelic view of the same exact recurrent ancestry witness.  Changing
precision changes only this observation, never the underlying exact channel. -/
def ExactReturnCarrierMacroLift.ExactRecurrentAncestryWitness.observeFiniteAdelic
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (w : ExactRecurrentAncestryWitness L) :
    FiniteAdelicMacroTransportObservation R :=
  observeFiniteAdelicMacroTransport F precision w.transport

/-- Finite adelic fingerprint of one component-labelled recurrent ancestor. -/
def ExactReturnCarrierMacroLift.ExactRecurrentComponentAncestryWitness.observeFiniteAdelic
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (w : ExactRecurrentComponentAncestryWitness L) :
    FiniteAdelicMacroTransportObservation R :=
  w.ancestry.observeFiniteAdelic F precision

/-- Finite-adelic views of every exact transport class above one source core.
The exact signature remains paired with its observation. -/
def finiteAdelicTransportsForSource
    {SrcPhase SrcContact TgtPhase TgtContact : Type*}
    [DecidableEq SrcPhase] [DecidableEq SrcContact]
    [DecidableEq TgtPhase] [DecidableEq TgtContact]
    {R : ExactPowerBasisRing}
    {L : ExactReturnCarrierMacroLift
      SrcPhase SrcContact TgtPhase TgtContact R}
    {N : AllLevelMacroLiftNaturality L}
    {A : AllLevelRecurrentComponentAtlas N}
    (T : AllLevelTransportAncestryAtlas A)
    (F : DisplayedFiniteAdelicCompletionFamily) (precision : Nat)
    (source : List (ExactReturnCarrierState SrcPhase SrcContact R)) :
    List (ExactMacroTransportSignature R ×
      FiniteAdelicMacroTransportObservation R) :=
  (T.transportsForSource source).map (fun transport =>
    (transport, observeFiniteAdelicMacroTransport F precision transport))

end Foundations.FiniteAdelicCarrier.Executable

