import Foundations.Substitutions.ParameterizedSubstitutionConstructor
import Foundations.Substitutions.Geometry.CarrierMTRealization
import Foundations.Substitutions.Geometry.ExactGamma

namespace Implementation
namespace Substitutions

open Foundations.WordSubstitution
open Foundations.Spectral
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.FiniteAdelicCarrier.Executable

/-- The data from which the final geometric conclusions are derived.  Its mathematical
components come from the Barge--Kwapisz strand/return/coincidence theory and the
Minervino--Thuswaldner non-unit representation: a substitution with Perron data, an exact
stable-plus-finite-place realization, the self-replicating translation carrier Γ with
anchored gap-rank descent, and strong coincidence. The Lean structure is only a convenient package
for these hypotheses and proved objects; it is not a named certificate from the
literature. -/
structure AdelicBargeKwapiszConclusionCertificate
    (B : Type*) [Fintype B] [DecidableEq B]
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (F : DisplayedFiniteAdelicCompletionFamily) where
  substitution : Substitution B
  alphabetTable : AlphabetTable B
  weight : B → ZVector
  weight_valid : ExactWeightTransportValid F.ring substitution weight
  perron : PerronData substitution
  /-- The MT representation is assembled from the stable Archimedean factor
  and the genuine selected local-field factor.  It is not an arbitrary proper
  space and it is not the displayed finite quotient tower. -/
  mtData :
    QNativeCarrierMTRepresentation F perron alphabetTable weight weight_valid L
  /-- Expanding embedding used to define the exact self-replicating MT
  translation carrier `Γ`. -/
  expanding :
    QNativeExpandingRealization F.ring perron alphabetTable weight
  dual : Set (QCoordinateState F.ring.rank × B) →
    Set (QCoordinateState F.ring.rank × B)
  lowerFaces : Set (QCoordinateState F.ring.rank × B)
  /-- Anchored-descent replay targets `Γ`, not the finite sigma-integer set
  `Q(b)`. -/
  gammaDescent : ExactGammaDescent F.ring substitution alphabetTable weight
    perron expanding dual lowerFaces
  /-- Strong coincidence in the standard substitution/Rauzy sense used by the cited
  Arnoux--Ito, Canterini--Siegel, and Barge--Kwapisz lines; downstream code receives an
  actual proof, not a Boolean observation from the exploratory scan. -/
  coincidence : Foundations.RauzySubstitutionCombinatorics.strongCoincidence substitution
  family_adelicValid : F.AdelicValid
  family_strictContractive : ∀ i : Fin F.places.length,
    (F.affineTowerAt i).StrictBetaContractive
  /-- Finite-place separation, when finite places exist (non-unit `β`); a unit `β` has
  none and the stable factor separates. -/
  separatingPlace : 0 < F.places.length → F.HasSeparatingPlace

namespace AdelicBargeKwapiszConclusionCertificate

/-- Canonical proper MT realization assembled from the certificate's two
Q-native semantic factors. -/
noncomputable def mtRepresentation
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    ProperExactQAffineRealization C.substitution C.alphabetTable (C.mtData.stable.Space × L) :=
  C.mtData.proper F C.perron C.alphabetTable C.weight C.weight_valid

/-- Structural strong coincidence supplied by the construction/substitution proof. -/
theorem strongCoincidence
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence C.substitution :=
  C.coincidence

/-- Finite dual reachability of Gamma from the certificate's declared anchor;
for Parry this is gap-rank descent to the label-0 slab, not MT Property (F). -/
theorem gammaGapRankDescentCoverage
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      C.dual C.lowerFaces
        (exactGammaStates F.ring C.substitution C.alphabetTable C.weight
          C.perron C.expanding) :=
  C.gammaDescent.anchoredDescentCoverage

/-- Every exact `Γ` state has a finite dual address, obtained structurally
from the global rank descent rather than from a serialized SCC table. -/
theorem gammaAddress
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F)
    {q : QCoordinateState F.ring.rank × B}
    (hq : q ∈ exactGammaStates F.ring C.substitution C.alphabetTable C.weight
      C.perron C.expanding) :
    ∃ n : ℕ, q ∈ C.dual^[n] C.lowerFaces := by
  exact C.gammaDescent.exists_finite_dual_address hq

/-- Full Minervino--Thuswaldner subtile: closure of the represented exact
`Q(b)` set in the proper MT representation space. -/
def mtSubtile
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) (b : B) : Set (C.mtData.stable.Space × L) :=
  C.mtRepresentation.subtile b

theorem mtSubtile_compact
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) (b : B) :
    IsCompact (C.mtSubtile b) :=
  C.mtRepresentation.subtile_isCompact b

/-- **Completed MT GIFS.**  The ordinary graph-directed equality, with no
outer closure, is derived from the exact Q recursion, properness, and the
actual affine homeomorphisms of the MT representation space. -/
theorem mtGIFS
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) (b : B) :
    C.mtSubtile b = C.mtRepresentation.completedRHS b :=
  C.mtRepresentation.subtile_eq_completedRHS b

/-- A certified incoming branch is one of the finitely many terms in the
completed MT equation and therefore lies in its target subtile. -/
theorem mtBranch
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F)
    (e : PrefixSuffixStep B) (he : e ∈ C.alphabetTable.steps C.substitution) :
    C.mtRepresentation.exact.affine e '' C.mtSubtile e.parent ⊆
      C.mtSubtile e.letter := by
  intro z hz
  rw [C.mtGIFS e.letter]
  exact Or.inr ((C.mtRepresentation.mem_completedBranchUnion_incoming_iff
    e.letter z).2 ⟨e, he, rfl, hz⟩)

/-- Selected finite-place Q-closure used only to observe the same exact
Q-states at all displayed prime-power precisions. -/
def mtLocalObservationSubtile
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) (b : B) :
    Set F.LocalPoint :=
  F.mtQLocalSubtile C.alphabetTable C.substitution C.weight b

/-- The finite observation family separates exact power-basis realizations
whenever one selected place is separating. -/
theorem completedLocalSeparation
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F)
    (hplaces : 0 < F.places.length)
    {x y : StrandLattice B}
    (hlocal :
      F.pointOfVector (latticePowerBasisVector F.ring.rank C.alphabetTable C.weight x) =
      F.pointOfVector (latticePowerBasisVector F.ring.rank C.alphabetTable C.weight y)) :
    latticePowerBasisVector F.ring.rank C.alphabetTable C.weight x =
      latticePowerBasisVector F.ring.rank C.alphabetTable C.weight y := by
  exact F.pointOfVector_injective_on_rank_of_hasSeparatingPlace
    C.family_adelicValid.1 (C.separatingPlace hplaces)
    (latticePowerBasisVector_length F.ring.rank C.alphabetTable C.weight x)
    (latticePowerBasisVector_length F.ring.rank C.alphabetTable C.weight y)
    hlocal

/-- Construction-facing BK--MT endpoint: exact strong coincidence, exact-Gamma
Condition (F), compact Q-native MT pieces, and the genuine completed GIFS all
come from one construction/representation chain. -/
theorem finalConclusions
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence C.substitution ∧
      Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
        C.dual C.lowerFaces
          (exactGammaStates F.ring C.substitution C.alphabetTable C.weight
            C.perron C.expanding) ∧
      (∀ b : B, IsCompact (C.mtSubtile b)) ∧
      ∀ b : B, C.mtSubtile b = C.mtRepresentation.completedRHS b := by
  exact ⟨C.strongCoincidence, C.gammaGapRankDescentCoverage, C.mtSubtile_compact, C.mtGIFS⟩

end AdelicBargeKwapiszConclusionCertificate

end Substitutions
end Implementation
