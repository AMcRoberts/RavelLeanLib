import Foundations.Substitutions.ParameterizedSubstitutionConstructor
import Foundations.Substitutions.Geometry.QNativeAdelicRealization
import Foundations.Substitutions.Geometry.ExactGamma
import Foundations.FiniteAdelicCarrier.ExactPathAddress
import Foundations.Substitutions.Laws.LawSemantics
import Foundations.Spectral.CompanionHNF
import Implementation.Substitutions.ConclusionCertificate

namespace Foundations.Substitutions.Semantics

noncomputable section

open Foundations.Substitutions
open Implementation.Substitutions
open Foundations.Spectral
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations.FiniteAdelicCarrier
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier

def qCoordToExactState
    {F : SkewProductLaw} {p : F.Param}
    (R : ExactPowerBasisRing) (weight : Fin (F.alphabetLength p) → ZVector)
    (v : QCoord F p) : QCoordinateState R.rank :=
  fun i => ∑ a, v a * (zcoeff (weight a) i : ℚ)

/-! The emitted Q-word is not a proxy for the exact address: after the
alphabet table is identified with `Finset.univ`, it is literally the
rationalization of the authoritative integer power-basis address. -/
theorem qCoordToExactState_qWord
    {F : SkewProductLaw} {p : F.Param}
    (R : ExactPowerBasisRing)
    (T : AlphabetTable (Fin (F.alphabetLength p)))
    (weight : Fin (F.alphabetLength p) → ZVector)
    (w : List (Fin (F.alphabetLength p))) :
    qCoordToExactState R weight (qWord w) =
      rationalizeZVector R.rank
        (latticePowerBasisVector R.rank T weight (wordVector w)) := by
  funext i
  have hi : (i : ℕ) < R.rank := i.isLt
  rw [rationalizeZVector_apply,
    latticePowerBasisVector_coeff R.rank i T weight (wordVector w) hi]
  simp only [qCoordToExactState, qWord, wordVector]
  have hfin : T.letters.toFinset =
      (Finset.univ : Finset (Fin (F.alphabetLength p))) := by
    ext a
    simp [T.complete a]
  have hlist := List.sum_toFinset
    (fun a => (Foundations.WordSubstitution.parikh w a : ℤ) * zcoeff (weight a) i) T.nodup
  rw [hfin] at hlist
  rw [← hlist]
  norm_cast

def returnPathToGammaState
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (AT : AlphabetTable B)
    (σ : Foundations.WordSubstitution.Substitution B) (weight : B → ZVector)
    (path : List (PrefixSuffixStep B)) (b : B) :
    QCoordinateState R.rank × B :=
  (rationalPowerBasisPathAddress R weight path, b)

theorem returnPathToGammaState_mem_iff
    {B : Type*} [Fintype B] [DecidableEq B]
    (R : ExactPowerBasisRing) (AT : AlphabetTable B)
    (σ : Foundations.WordSubstitution.Substitution B) (weight : B → ZVector)
    (P : PerronData σ) (E : QNativeExpandingRealization R P AT weight)
    (path : List (PrefixSuffixStep B)) (b : B) :
    returnPathToGammaState R AT σ weight path b ∈
        exactGammaStates R σ AT weight P E ↔
      rationalPowerBasisPathAddress R weight path ∈
          betaLocalizedReturnCarrier R σ AT weight ∧
        0 ≤ E.value (rationalPowerBasisPathAddress R weight path) ∧
        E.value (rationalPowerBasisPathAddress R weight path) < P.omega_dual b := by
  rfl

def qOccurrenceToGammaState
    {F : SkewProductLaw} {p : F.Param}
    (R : ExactPowerBasisRing)
    (AT : AlphabetTable (Fin (F.alphabetLength p)))
    (weight : Fin (F.alphabetLength p) → ZVector)
    (v : QCoord F p) (b : Fin (F.alphabetLength p)) :
    QCoordinateState R.rank × Fin (F.alphabetLength p) :=
  (qCoordToExactState R weight v, b)

theorem qOccurrenceToGammaState_mem_iff
    {F : SkewProductLaw} {p : F.Param}
    (R : ExactPowerBasisRing)
    (AT : AlphabetTable (Fin (F.alphabetLength p)))
    (weight : Fin (F.alphabetLength p) → ZVector)
    (P : PerronData (derivedSubstitution F p))
    (E : QNativeExpandingRealization R P AT weight)
    (v : QCoord F p) (b : Fin (F.alphabetLength p)) :
    qOccurrenceToGammaState R AT weight v b ∈
        exactGammaStates R (derivedSubstitution F p) AT weight P E ↔
      qCoordToExactState R weight v ∈
          betaLocalizedReturnCarrier R (derivedSubstitution F p) AT weight ∧
        0 ≤ E.value (qCoordToExactState R weight v) ∧
      E.value (qCoordToExactState R weight v) < P.omega_dual b := by
  rfl

/-! Local constructor-to-Γ promotion.  The global coverage argument runs
backwards from an arbitrary Γ state and supplies the return word `w`; this
lemma closes the algebraic promotion once that word has been recovered. -/
theorem qWord_return_occurrence_mem_exactGammaStates
    {F : SkewProductLaw} {p : F.Param}
    (R : ExactPowerBasisRing)
    (AT : AlphabetTable (Fin (F.alphabetLength p)))
    (weight : Fin (F.alphabetLength p) → ZVector)
    (P : PerronData (derivedSubstitution F p))
    (E : QNativeExpandingRealization R P AT weight)
    (w : List (Fin (F.alphabetLength p)))
    (b : Fin (F.alphabetLength p))
    (hreturn : wordVector w ∈
      SubstitutionRecurrence.returnLattice (derivedSubstitution F p))
    (hwindow : 0 ≤ E.value (qCoordToExactState R weight (qWord w)) ∧
      E.value (qCoordToExactState R weight (qWord w)) < P.omega_dual b) :
    qOccurrenceToGammaState R AT weight (qWord w) b ∈
      exactGammaStates R (derivedSubstitution F p) AT weight P E := by
  rw [qOccurrenceToGammaState_mem_iff R AT weight P E]
  refine ⟨?_, hwindow.1, hwindow.2⟩
  rw [qCoordToExactState_qWord R AT weight w]
  exact rationalizedReturn_mem_betaLocalizedReturnCarrier R
    (derivedSubstitution F p) AT weight hreturn

/-! The constructor already computes exactly the return-lattice witnesses
`exactGammaStates` needs: a `MomentEdge` pair sharing a source and target is,
by unfolding `blockWord = substituteIterate (derivedSubstitution F p)`,
literally a `SubstitutionRecurrence.ReturnWitness` -- same root, same depth,
positions with a shared emitted label. No new combinatorics; this is the
missing bridge between the two already-existing presentations. -/
theorem momentEdge_prefix_vector_sub_mem_returnLattice
    {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e f : MomentEdge F p n) (hs : e.source = f.source)
    (ht : e.target = f.target) :
    wordVector f.prefix - wordVector e.prefix ∈
      SubstitutionRecurrence.returnLattice (derivedSubstitution F p) := by
  apply SubstitutionRecurrence.witness_mem_returnLattice
  refine
    { root := e.source
      depth := n
      left := e.position.val
      right := f.position.val
      left_lt := e.position.isLt
      right_lt := by
        have := f.position.isLt
        rwa [hs]
      sameLabel := ?_
      vector := ?_ }
  · show (blockWord F p n e.source)[e.position.val]'e.position.isLt =
      (blockWord F p n e.source)[f.position.val]'(by rw [hs]; exact f.position.isLt)
    have he : (blockWord F p n e.source)[e.position.val]'e.position.isLt =
        e.target := rfl
    have hf : (blockWord F p n f.source)[f.position.val]'f.position.isLt =
        f.target := rfl
    rw [he]
    rw [show (blockWord F p n e.source)[f.position.val]'(by rw [hs]; exact f.position.isLt) =
      (blockWord F p n f.source)[f.position.val]'f.position.isLt from by
        congr 1 <;> rw [hs]]
    rw [hf, ht]
  · show wordVector f.prefix - wordVector e.prefix =
      (Foundations.Substitutions.Dynamics.CoincidenceWitness.wordStrand
          (blockWord F p n e.source)).vertex f.position.val -
        (Foundations.Substitutions.Dynamics.CoincidenceWitness.wordStrand
          (blockWord F p n e.source)).vertex e.position.val
    simp only [FiniteStrand.vertex,
      Foundations.Substitutions.Dynamics.CoincidenceWitness.wordStrand]
    have hprefE : (blockWord F p n e.source).take e.position.val = e.prefix := rfl
    have hprefF : (blockWord F p n e.source).take f.position.val = f.prefix := by
      rw [show (blockWord F p n e.source) = (blockWord F p n f.source) by rw [hs]]
      rfl
    rw [hprefE, hprefF]
    abel


theorem momentEdge_qDigit_sub_mem_betaLocalizedReturnCarrier
    {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (R : ExactPowerBasisRing)
    (AT : AlphabetTable (Fin (F.alphabetLength p)))
    (weight : Fin (F.alphabetLength p) → ZVector)
    (e f : MomentEdge F p n) (hs : e.source = f.source)
    (ht : e.target = f.target) :
    qCoordToExactState R weight (f.qDigit - e.qDigit) ∈
      betaLocalizedReturnCarrier R (derivedSubstitution F p) AT weight := by
  have hmem := momentEdge_prefix_vector_sub_mem_returnLattice e f hs ht
  have hrat := rationalizedReturn_mem_betaLocalizedReturnCarrier R
    (derivedSubstitution F p) AT weight hmem
  have hlin : qCoordToExactState R weight (f.qDigit - e.qDigit) =
      qCoordToExactState R weight (qWord f.prefix) -
        qCoordToExactState R weight (qWord e.prefix) := by
    show qCoordToExactState R weight (qWord f.prefix - qWord e.prefix) = _
    funext i
    simp only [qCoordToExactState, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hlin, qCoordToExactState_qWord R AT weight f.prefix,
    qCoordToExactState_qWord R AT weight e.prefix]
  have heq : rationalizeZVector R.rank
        (latticePowerBasisVector R.rank AT weight (wordVector f.prefix)) -
      rationalizeZVector R.rank
        (latticePowerBasisVector R.rank AT weight (wordVector e.prefix)) =
      rationalizeZVector R.rank
        (latticePowerBasisVector R.rank AT weight (wordVector f.prefix - wordVector e.prefix)) := by
    rw [latticePowerBasisVector_sub]
    funext i
    simp only [rationalizeZVector_apply, Pi.sub_apply]
    exact_mod_cast (zcoeff_zsub_of_lt R.rank i _ _ i.isLt).symm
  rw [heq]
  exact hrat

/-- Any two `MomentEdge`s sharing a source and target promote directly to a
`Γ`-membership witness inside a window -- no external return-lattice or Γ
witness needs to be supplied, only the window bound. This closes the
discovery-loop bridge between the constructor's own occurrence enumeration
and the semantic `exactGammaStates`. -/
theorem momentEdge_pair_mem_exactGammaStates
    {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (R : ExactPowerBasisRing)
    (AT : AlphabetTable (Fin (F.alphabetLength p)))
    (weight : Fin (F.alphabetLength p) → ZVector)
    (P : PerronData (derivedSubstitution F p))
    (E : QNativeExpandingRealization R P AT weight)
    (e f : MomentEdge F p n) (hs : e.source = f.source) (ht : e.target = f.target)
    (b : Fin (F.alphabetLength p))
    (hwindow : 0 ≤ E.value (qCoordToExactState R weight (f.qDigit - e.qDigit)) ∧
      E.value (qCoordToExactState R weight (f.qDigit - e.qDigit)) < P.omega_dual b) :
    qOccurrenceToGammaState R AT weight (f.qDigit - e.qDigit) b ∈
      exactGammaStates R (derivedSubstitution F p) AT weight P E := by
  rw [qOccurrenceToGammaState_mem_iff R AT weight P E]
  exact ⟨momentEdge_qDigit_sub_mem_betaLocalizedReturnCarrier R AT weight e f hs ht,
    hwindow.1, hwindow.2⟩

/-! The all-depth constructor return closure is exactly the intrinsic legal
return lattice.  This is the global coverage carrier used below; it is built
from emitted pairs, not supplied as a separate semantic object. -/
def constructorReturnVectors
    {F : SkewProductLaw} (p : F.Param) :
    Set (StrandLattice (Fin (F.alphabetLength p))) :=
  {v | ∃ n : ℕ, ∃ e f : MomentEdge F p n,
      e.source = f.source ∧ e.target = f.target ∧
      v = wordVector f.prefix - wordVector e.prefix}

def constructorReturnCarrier
    {F : SkewProductLaw} (p : F.Param) :
    AddSubgroup (StrandLattice (Fin (F.alphabetLength p))) :=
  AddSubgroup.closure (constructorReturnVectors p)

theorem constructorReturnCarrier_eq_returnLattice
    {F : SkewProductLaw} (p : F.Param) :
    constructorReturnCarrier p =
      SubstitutionRecurrence.returnLattice (derivedSubstitution F p) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).2
    intro v hv
    rcases hv with ⟨n, e, f, hs, ht, rfl⟩
    exact momentEdge_prefix_vector_sub_mem_returnLattice e f hs ht
  · apply (AddSubgroup.closure_le _).2
    intro v hv
    rcases hv with ⟨W⟩
    let e : MomentEdge F p W.depth :=
      { source := W.root
        position := ⟨W.left, by simpa [blockWord] using W.left_lt⟩ }
    let f : MomentEdge F p W.depth :=
      { source := W.root
        position := ⟨W.right, by simpa [blockWord] using W.right_lt⟩ }
    have ht : e.target = f.target := by
      simpa [e, f, MomentEdge.target, blockWord] using W.sameLabel
    have hvect : v = wordVector f.prefix - wordVector e.prefix := by
      simpa [e, f, MomentEdge.prefix, blockWord,
        CoincidenceWitness.wordStrand, FiniteStrand.vertex] using W.vector
    apply AddSubgroup.subset_closure
    exact ⟨W.depth, e, f, rfl, ht, hvect⟩

/-! Exact Q-coordinate semantic source API.  This is the power-basis
generalization of the older scalar-`ℚ` normalized-source interface. -/
structure ExactQNormalizedSourceInput
    (R : ExactPowerBasisRing) (E : Type*) where
  normalizer : ExactNormalizer R E
  sourceDigits : ExactScalarState R → List E
  normalizedWord : ExactScalarState R → List E
  prefixValue : ExactScalarState R → ExactScalarState R
  tailSource : ExactScalarState R → ExactScalarState R
  cut : ExactScalarState R → ℕ
  normalized_word_eq : ∀ q,
    normalizedWord q = normalizer.normalize (sourceDigits q)
  source_digits_eval : ∀ q,
    exactWordEval normalizer.digit (sourceDigits q) = q
  prefix_value_eq : ∀ q,
    exactWordEval normalizer.digit (normalizedWord q) = prefixValue q
  source_decomp : ∀ q,
    q = prefixValue q +
      rationalBetaPowMul R (cut q) (tailSource q)

theorem ExactQNormalizedSourceInput.normalized_word_eval
    {R : ExactPowerBasisRing} {E : Type*}
    (I : ExactQNormalizedSourceInput R E)
    (q : ExactScalarState R) :
    exactWordEval I.normalizer.digit (I.normalizedWord q) = q := by
  calc
    exactWordEval I.normalizer.digit (I.normalizedWord q) =
        exactWordEval I.normalizer.digit
          (I.normalizer.normalize (I.sourceDigits q)) := by
      rw [I.normalized_word_eq q]
    _ = exactWordEval I.normalizer.digit (I.sourceDigits q) :=
      ExactNormalizer.normalize_preserves I.normalizer (I.sourceDigits q)
    _ = q := I.source_digits_eval q

theorem ExactQNormalizedSourceInput.residual_identity
    {R : ExactPowerBasisRing} {E : Type*}
    (I : ExactQNormalizedSourceInput R E)
    (q : ExactScalarState R) :
    q = exactWordEval I.normalizer.digit (I.normalizedWord q) := by
  symm
  exact I.normalized_word_eval q

/-! The universal constructor's actual contract is collared rather than
finite-exact: a normalized prefix carries an exact residual Q-coordinate.
This is the semantic shape needed for arbitrary non-unit laws. -/
structure ExactQCollaredSourceInput
    (R : ExactPowerBasisRing) (E : Type*) where
  normalizer : ExactNormalizer R E
  sourceDigits : ExactScalarState R → List E
  normalizedWord : ExactScalarState R → List E
  prefixValue : ExactScalarState R → ExactScalarState R
  tailSource : ExactScalarState R → ExactScalarState R
  cut : ExactScalarState R → ℕ
  normalized_word_eq : ∀ q,
    normalizedWord q = normalizer.normalize (sourceDigits q)
  prefix_value_eq : ∀ q,
    prefixValue q = exactWordEval normalizer.digit (normalizedWord q)
  source_decomp : ∀ q,
    q = prefixValue q + rationalBetaPowMul R (cut q) (tailSource q)

theorem ExactQCollaredSourceInput.normalized_word_terminal
    {R : ExactPowerBasisRing} {E : Type*}
    (I : ExactQCollaredSourceInput R E) (q : ExactScalarState R) :
    I.normalizer.terminal (I.normalizedWord q) = true := by
  rw [I.normalized_word_eq q]
  exact ExactNormalizer.normalize_terminal I.normalizer (I.sourceDigits q)

theorem ExactQCollaredSourceInput.normalized_word_legal
    {R : ExactPowerBasisRing} {E : Type*}
    (I : ExactQCollaredSourceInput R E) (q : ExactScalarState R) :
    I.normalizer.legal (I.normalizedWord q) := by
  rw [I.normalized_word_eq q]
  exact ExactNormalizer.normalize_legal I.normalizer (I.sourceDigits q)

theorem ExactQCollaredSourceInput.exact_residual_decomposition
    {R : ExactPowerBasisRing} {E : Type*}
    (I : ExactQCollaredSourceInput R E) (q : ExactScalarState R) :
    q = exactWordEval I.normalizer.digit (I.normalizedWord q) +
      rationalBetaPowMul R (I.cut q) (I.tailSource q) := by
  rw [← I.prefix_value_eq q]
  exact I.source_decomp q

theorem ExactQCollaredSourceInput.normalized_prefix_cocycle
    {R : ExactPowerBasisRing} {E : Type*}
    (I : ExactQCollaredSourceInput R E)
    (q : ExactScalarState R) (word := I.normalizedWord q)
    (k : ℕ) (hk : k < word.length) :
    qPrefixValue I.normalizer (word.take (k + 1)) =
      qPrefixValue I.normalizer (word.take k) +
        rationalBetaPowMul R k
          (I.normalizer.digit (word.get ⟨k, hk⟩)) := by
  exact exactPrefix_cocycle I.normalizer word k hk

def ParametricSubstitutionSchema.collaredSourceInput
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    ExactQCollaredSourceInput (S.basis o l p)
      (Fin (S.alphabetLength o l p)) where
  normalizer := S.normalizer o l p
  sourceDigits := universalSourceDigits S o l p
  normalizedWord := universalNormalizedSourceWord S o l p
  prefixValue := fun q => qPrefixValue (S.normalizer o l p)
    (universalNormalizedSourceWord S o l p q)
  tailSource := fun q => S.sourceResidual o l p q
    (universalNormalizedSourceWord S o l p q)
  cut := fun q => (universalNormalizedSourceWord S o l p q).length
  normalized_word_eq := by intro q; rfl
  prefix_value_eq := by intro q; rfl
  source_decomp := by
    intro q
    exact S.source_decomposition o l p q
      (universalNormalizedSourceWord S o l p q)

/-! The executable universal schema remains Q-native.  This separate boundary
packages the semantic data needed to interpret one generated substitution in
the already-developed BK completion; no semantic field is added to the
executable schema. -/
structure ConstructorSemanticCertificate
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L] where
  alphabetTable : AlphabetTable (Fin ((S.at o l).alphabetLength p))
  weight : Fin ((S.at o l).alphabetLength p) → ZVector
  reachabilityLaw : UniversalConstructorReachability S o l p
  expansionLaw : UniversalConstructorExpansion S o l p
  /-- The displayed local-place constituents.  The ring is taken directly
  from the constructor output below; it is not a second boundary choice. -/
  places : List DisplayedFiniteAdelicCompletionPlace
  weight_valid : ExactWeightTransportValid
    (universalSourceConstructor S o l p).ring
    (derivedSubstitution (S.at o l) p) weight
  places_valid : (DisplayedFiniteAdelicCompletionFamily.Valid
    ⟨(universalSourceConstructor S o l p).ring, places⟩)
  mtData : QNativeCarrierMTRepresentation
    ⟨(universalSourceConstructor S o l p).ring, places⟩
    expansionLaw.perronData
    alphabetTable weight weight_valid L
  /-- For `parrySchema` with `weight` the integer greedy vectors, this field is
  a theorem, not a supplied witness (`ParrySourceParam.expanding`): the Perron
  datum built from the orbit states has a left window that is a scalar multiple
  of the real evaluation of the letter weights at `β`, so the Perron embedding is
  `c • (evaluation at β)`. For an arbitrary caller-supplied `weight` satisfying
  only `weight_valid`, this remains an obligation. -/
  expanding : QNativeExpandingRealization
    (universalSourceConstructor S o l p).ring
    expansionLaw.perronData
    alphabetTable weight
  places_power_valid : ∀ i : Fin places.length,
    (places.get i).primePowers.Valid (universalSourceConstructor S o l p).ring
  places_strict_contract : ∀ i : Fin places.length,
    (DisplayedFiniteAdelicCompletionFamily.affineTowerAt
      ⟨(universalSourceConstructor S o l p).ring, places⟩ i).StrictBetaContractive
  places_cofinal : ∀ i : Fin places.length,
    (places.get i).tower.CofinalBasisDivisibility
  /-- With finite places present one of them separates; a unit `β` has none, and the
  Archimedean stable factor carries the separation. -/
  separating_place : 0 < places.length → Fin places.length
  gammaDual : Set (QCoordinateState (universalSourceConstructor S o l p).ring.rank ×
      Fin ((S.at o l).alphabetLength p)) →
    Set (QCoordinateState (universalSourceConstructor S o l p).ring.rank ×
      Fin ((S.at o l).alphabetLength p))
  gammaLowerFaces : Set (QCoordinateState (universalSourceConstructor S o l p).ring.rank ×
      Fin ((S.at o l).alphabetLength p))
  /-- The Γ-descent construction — depends on `expanding` above.
  Not legitimately external; blocked only on `expanding` being closed
  first. -/
  gammaDescent : ExactGammaDescent (universalSourceConstructor S o l p).ring
    (derivedSubstitution (S.at o l) p) alphabetTable weight
    expansionLaw.perronData
    expanding gammaDual gammaLowerFaces
  coincidenceBound : ℕ
  coincidenceBound_spec :
    boundedCoincidence S o l p coincidenceBound = true

/-! The boundary's ring projection is the constructor's ring projection.  This
is deliberately a definition, not a field and not a transport choice. -/
def ConstructorSemanticCertificate.ring
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (_B : ConstructorSemanticCertificate S o l p L) : ExactPowerBasisRing :=
  (universalSourceConstructor S o l p).ring

theorem ConstructorSemanticCertificate.ring_eq
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    B.ring = S.basis o l p := by
  simpa [ConstructorSemanticCertificate.ring] using (universalSourceConstructor S o l p).ring_eq

theorem ConstructorSemanticCertificate.ring_eq_constructor
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    B.ring = (universalSourceConstructor S o l p).ring := rfl


def ConstructorSemanticCertificate.substitution
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (_B : ConstructorSemanticCertificate S o l p L) :
    Substitution (Fin ((S.at o l).alphabetLength p)) :=
  derivedSubstitution (S.at o l) p

def ConstructorSemanticCertificate.reachability
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    BoundedReachabilityCertificate B.substitution :=
  B.reachabilityLaw.certificate

/-
def ConstructorSemanticCertificate.reachabilityLaw
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) : UniversalConstructorReachability S o l p :=
  B.constructorOutput.admissibility.reachability

def ConstructorSemanticCertificate.expansionLaw
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) : UniversalConstructorExpansion S o l p :=
  B.constructorOutput.admissibility.expansion

def ConstructorSemanticCertificate.coincidenceBound
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) : ℕ :=
  B.constructorOutput.admissibility.coincidenceBound

theorem ConstructorSemanticCertificate.coincidenceBound_spec
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    boundedCoincidence S o l p B.coincidenceBound = true :=
  B.constructorOutput.admissibility.coincidenceBound_spec
 -/

theorem ConstructorSemanticCertificate.weight_valid_native
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    ExactWeightTransportValid (S.basis o l p)
      (derivedSubstitution (S.at o l) p) B.weight := by
  rw [← B.ring_eq]
  exact B.weight_valid

def ConstructorSemanticCertificate.constructorWeight
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) : UniversalConstructorWeight S o l p where
  weight := B.weight
  valid := B.weight_valid_native

def ConstructorSemanticCertificate.perron
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) : PerronData B.substitution :=
  B.expansionLaw.perronData

def ConstructorSemanticCertificate.rootCertificate
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    CanonicalPerronRootCertificate B.substitution :=
  B.expansionLaw.rootCertificate

theorem ConstructorSemanticCertificate.perron_lam_eq_root
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    B.perron.lam = B.rootCertificate.lam :=
  B.expansionLaw.perron_lam_eq_root

/-! Constructor-to-Γ connection for the actual emitted pair stream. -/
theorem ConstructorSemanticCertificate.constructorGammaPair_mem
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (n : ℕ)
    {ef : MomentEdge (S.at o l) p n × MomentEdge (S.at o l) p n}
    (hef : ef ∈ (universalSourceConstructor S o l p).gammaPairs n)
    (hwindow :
      0 ≤ B.expanding.value
        (qCoordToExactState B.ring B.weight
          (ef.1.qDigit - ef.2.qDigit)) ∧
      B.expanding.value
          (qCoordToExactState B.ring B.weight
            (ef.1.qDigit - ef.2.qDigit)) <
        B.perron.omega_dual ef.1.target) :
    qOccurrenceToGammaState B.ring B.alphabetTable B.weight
        (ef.1.qDigit - ef.2.qDigit) ef.1.target ∈
      exactGammaStates B.ring B.substitution B.alphabetTable
        B.weight B.perron B.expanding := by
  have hpairs : ef ∈ pairedMomentEdges (S.at o l) p n := by
    rw [← (universalSourceConstructor S o l p).gammaPairs_eq n]
    exact hef
  have hspec : ef.1.source = ef.2.source ∧ ef.1.target = ef.2.target := by
    unfold pairedMomentEdges at hpairs
    rw [List.mem_flatMap] at hpairs
    rcases hpairs with ⟨e, he, hfilter⟩
    rw [List.mem_filterMap] at hfilter
    rcases hfilter with ⟨f, hf, hsome⟩
    by_cases hcond : e.source = f.source ∧ e.target = f.target
    · simp [hcond] at hsome
      have hef : (e, f) = ef := hsome
      rw [← hef]
      exact hcond
    · simp [hcond] at hsome
  exact momentEdge_pair_mem_exactGammaStates B.ring B.alphabetTable
    B.weight B.perron B.expanding ef.2 ef.1 hspec.1.symm hspec.2.symm ef.1.target
    hwindow

def constructorBetaLocalizedReturnCarrier
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) : Set (QCoordinateState B.ring.rank) :=
  {q | ∃ n : ℕ, ∃ v ∈ constructorReturnCarrier (F := S.at o l) p,
      rationalBetaPowMul B.ring n q =
        rationalizeZVector B.ring.rank
          (latticePowerBasisVector B.ring.rank B.alphabetTable
            B.weight v)}

theorem ConstructorSemanticCertificate.exactGammaStates_eq_constructorCoverage
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    exactGammaStates B.ring B.substitution B.alphabetTable
        B.weight B.perron B.expanding =
      {qb | qb.1 ∈ constructorBetaLocalizedReturnCarrier B ∧
        0 ≤ B.expanding.value qb.1 ∧
        B.expanding.value qb.1 < B.perron.omega_dual qb.2} := by
  ext qb
  change (qb.1 ∈ betaLocalizedReturnCarrier B.ring
      B.substitution B.alphabetTable B.weight ∧
      0 ≤ B.expanding.value qb.1 ∧
      B.expanding.value qb.1 < B.perron.omega_dual qb.2) ↔
    (qb.1 ∈ constructorBetaLocalizedReturnCarrier B ∧
      0 ≤ B.expanding.value qb.1 ∧
      B.expanding.value qb.1 < B.perron.omega_dual qb.2)
  unfold constructorBetaLocalizedReturnCarrier
  rw [constructorReturnCarrier_eq_returnLattice (F := S.at o l) p]
  simp [betaLocalizedReturnCarrier, ConstructorSemanticCertificate.substitution]

structure BoundaryPlaceCertificate
    (F : DisplayedFiniteAdelicCompletionFamily)
    (i : Fin F.places.length) where
  affine_valid : (F.affineTowerAt i).Valid
  power_valid : (F.places.get i).primePowers.Valid F.ring
  strict_contract : (F.affineTowerAt i).StrictBetaContractive
  cofinal : (F.places.get i).tower.CofinalBasisDivisibility

structure SemanticFamilyCertificate
    (F : DisplayedFiniteAdelicCompletionFamily) where
  place : ∀ i : Fin F.places.length, BoundaryPlaceCertificate F i
  separating : Fin F.places.length

structure SemanticGammaCertificate
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) where
  dual : Set (QCoordinateState B.ring.rank ×
    Fin ((S.at o l).alphabetLength p)) →
    Set (QCoordinateState B.ring.rank ×
      Fin ((S.at o l).alphabetLength p))
  lowerFaces : Set (QCoordinateState B.ring.rank ×
    Fin ((S.at o l).alphabetLength p))
  descent : ExactGammaDescent B.ring B.substitution
    B.alphabetTable B.weight B.perron B.expanding dual lowerFaces

def SemanticGammaCertificate.ofFiniteGammaTable
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    {dual : Set (QCoordinateState B.ring.rank ×
      Fin ((S.at o l).alphabetLength p)) →
      Set (QCoordinateState B.ring.rank ×
        Fin ((S.at o l).alphabetLength p))}
    {lowerFaces : Set (QCoordinateState B.ring.rank ×
      Fin ((S.at o l).alphabetLength p))}
    (T : FiniteGammaTable B.ring B.substitution B.alphabetTable
      B.weight B.perron B.expanding dual lowerFaces)
    (dual_mono : Monotone dual)
    (lower_subset_gamma : lowerFaces ⊆
      exactGammaStates B.ring B.substitution B.alphabetTable B.weight
        B.perron B.expanding)
    (dual_gamma_subset :
      dual (exactGammaStates B.ring B.substitution B.alphabetTable
        B.weight B.perron B.expanding) ⊆
        exactGammaStates B.ring B.substitution B.alphabetTable B.weight
          B.perron B.expanding) : SemanticGammaCertificate B where
  dual := dual
  lowerFaces := lowerFaces
  descent := T.toExactGammaDescent dual_mono lower_subset_gamma dual_gamma_subset

def SemanticFamilyCertificate.valid
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : SemanticFamilyCertificate F) : F.Valid :=
  fun i => (C.place i).affine_valid

def SemanticFamilyCertificate.adelicValid
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : SemanticFamilyCertificate F) : F.AdelicValid :=
  ⟨C.valid, fun i => (C.place i).power_valid⟩

def SemanticFamilyCertificate.strictContractive
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : SemanticFamilyCertificate F) :
    ∀ i : Fin F.places.length, (F.affineTowerAt i).StrictBetaContractive :=
  fun i => (C.place i).strict_contract

def SemanticFamilyCertificate.hasSeparatingPlace
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : SemanticFamilyCertificate F) : F.HasSeparatingPlace :=
  ⟨C.separating, (C.place C.separating).cofinal⟩

def BoundaryPlaceCertificate.familyValid
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : ∀ i : Fin F.places.length, BoundaryPlaceCertificate F i) :
    F.Valid := fun i => (C i).affine_valid

def BoundaryPlaceCertificate.familyAdelicValid
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : ∀ i : Fin F.places.length, BoundaryPlaceCertificate F i) :
    F.AdelicValid :=
  ⟨BoundaryPlaceCertificate.familyValid C, fun i => (C i).power_valid⟩

def BoundaryPlaceCertificate.familyStrictContractive
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : ∀ i : Fin F.places.length, BoundaryPlaceCertificate F i) :
    (∀ i : Fin F.places.length, (F.affineTowerAt i).StrictBetaContractive) :=
  fun i => (C i).strict_contract

def BoundaryPlaceCertificate.familySeparatingPlace
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : ∀ i : Fin F.places.length, BoundaryPlaceCertificate F i)
    (i : Fin F.places.length) : F.HasSeparatingPlace :=
  ⟨i, (C i).cofinal⟩

noncomputable def ConstructorSemanticCertificate.toConclusionCertificate
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    AdelicBargeKwapiszConclusionCertificate
      (Fin ((S.at o l).alphabetLength p)) L ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily) where
  substitution := B.substitution
  alphabetTable := B.alphabetTable
  weight := B.weight
  weight_valid := B.weight_valid
  perron := B.perron
  mtData := B.mtData
  expanding := B.expanding
  dual := B.gammaDual
  lowerFaces := B.gammaLowerFaces
  gammaDescent := B.gammaDescent
  coincidence := boundedCoincidence_sound S o l p B.coincidenceBound
    B.coincidenceBound_spec
  family_adelicValid := ⟨B.places_valid, B.places_power_valid⟩
  family_strictContractive := B.places_strict_contract
  separatingPlace := fun h => ⟨B.separating_place h, B.places_cofinal _⟩

theorem ConstructorSemanticCertificate.finalConclusions
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
        (B.toConclusionCertificate).substitution ∧
      Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
        (B.toConclusionCertificate).dual
        (B.toConclusionCertificate).lowerFaces
        (exactGammaStates B.ring B.substitution B.alphabetTable
          B.weight B.perron B.expanding) ∧
      (∀ b, IsCompact ((B.toConclusionCertificate).mtSubtile b)) ∧
      (∀ b, (B.toConclusionCertificate).mtSubtile b =
        (B.toConclusionCertificate).mtRepresentation.completedRHS b) := by
  exact (B.toConclusionCertificate).finalConclusions

/-! ## Workflow 1: discharging a *law*, not one instance

`ConstructorSemanticCertificate` is workflow 2: given one fully concrete instantiation `p`, does
*this* substitution have pure discrete spectrum. That is where `family` and
its validity certificates belong, because a `family` is one instance's own
finite-place data.

The Pisot conjecture is a workflow-1 statement: does a *law* -- a predicate
singling out which `p` are admissible, e.g. "the Parry/Pisot condition on
`rel`" -- force pure discrete spectrum for *every* `p` it admits. That
question has to be settled before any particular `p`, hence any particular
`family`, is ever chosen: many `p` satisfying only a schema's bare
constructor domain are not Pisot at all, so a `family` built for one of
those proves nothing about the law.

`FinalConclusionImpl` is the law-level bridge. Its conclusion quantifies its
own internal realization certificate; neither a family nor a `ConstructorSemanticCertificate` is a
premise of the law theorem. -/

/-- A law is a predicate on `S.SourceParam o l` singling out the admissible
source parameters -- e.g. `Law.irreduciblePisot` on `rel` for `parrySchema`.
It is deliberately *not* folded into `S.LawParam o` itself: the schema's own
constructor domain stays maximally general, and the law is layered on top by
whoever wants to state a law-level conclusion, without touching the
constructor. -/
structure LawConclusionWitness
    (S : ParametricSubstitutionSchema) (o : S.Outer) (l : S.LawParam o)
    (p : S.SourceParam o l)
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L] where
  family : DisplayedFiniteAdelicCompletionFamily
  certificate : AdelicBargeKwapiszConclusionCertificate
    (Fin ((S.at o l).alphabetLength p)) L family
  final :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence certificate.substitution ∧
      Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
        certificate.dual certificate.lowerFaces
          (exactGammaStates family.ring certificate.substitution
            certificate.alphabetTable certificate.weight certificate.perron
            certificate.expanding) ∧
      (∀ b, IsCompact (certificate.mtSubtile b)) ∧
      ∀ b, certificate.mtSubtile b = certificate.mtRepresentation.completedRHS b

def LawConclusion
    (S : ParametricSubstitutionSchema) (o : S.Outer) (l : S.LawParam o)
    (p : S.SourceParam o l)
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L] : Prop :=
  Nonempty (LawConclusionWitness S o l p L)

structure FinalConclusionImpl
    (S : ParametricSubstitutionSchema) (o : S.Outer) (l : S.LawParam o)
    (law : S.SourceParam o l → Prop)
    (L : S.SourceParam o l → Type*) [∀ q, PseudoMetricSpace (L q)] [∀ q, T2Space (L q)]
    [∀ q, ProperSpace (L q)] where
  producer : ∀ p : S.SourceParam o l,
    UniversalQConstructorOutput S o l p
  consumer : ∀ (p : S.SourceParam o l) [Decidable (law p)]
    (raw : UniversalQConstructorOutput S o l p),
      FullRankHNFArtifact raw.ring.relationHNF →
      LawOutcome (raw.ring.rankUnderLaw (law p))
        (LawConclusionWitness S o l p (L p))

/-- The semantic result is indexed by the exact HNF/law result returned by
the earlier full-rank consumer. Rejection never erases that result. -/
abbrev LawConstructorOutput
    (S : ParametricSubstitutionSchema) (o : S.Outer) (l : S.LawParam o)
    (law : S.SourceParam o l → Prop) (p : S.SourceParam o l)
    (raw : UniversalQConstructorOutput S o l p) [Decidable (law p)]
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L] :=
  LawOutcome (raw.ring.rankUnderLaw (law p)) (LawConclusionWitness S o l p L)

/-- Final dispatch derives the rank result from its own raw constructor.
The supplied law annotates the execution; it does not filter raw construction. -/
def FinalConclusionImpl.dispatch
    {S : ParametricSubstitutionSchema} {o : S.Outer} {l : S.LawParam o}
    {law : S.SourceParam o l → Prop}
    {L : S.SourceParam o l → Type*} [∀ q, PseudoMetricSpace (L q)] [∀ q, T2Space (L q)]
    [∀ q, ProperSpace (L q)]
    (Impl : FinalConclusionImpl S o l law L) (p : S.SourceParam o l)
    [Decidable (law p)] :
    LawConstructorOutput S o l law p (Impl.producer p) (L p) :=
  let raw := Impl.producer p
  match raw.ring.quotientConclusion (law p) with
  | .success artifact => Impl.consumer p raw artifact
  | .impossible reason noArtifact =>
      .notEstablished (some
        { goal := Nonempty (FullRankHNFArtifact raw.ring.relationHNF)
          refuted := noArtifact
          reason := reason })
  | .unavailable obstruction => .unavailable obstruction
  | .notEstablished cause => .notEstablished cause

def FinalConclusionImpl.conclusionOf
    {S : ParametricSubstitutionSchema} {o : S.Outer} {l : S.LawParam o}
    {law : S.SourceParam o l → Prop}
    {L : S.SourceParam o l → Type*} [∀ q, PseudoMetricSpace (L q)] [∀ q, T2Space (L q)]
    [∀ q, ProperSpace (L q)]
    (Impl : FinalConclusionImpl S o l law L) (p : S.SourceParam o l)
    [Decidable (law p)] :
    LawConstructorOutput S o l law p (Impl.producer p) (L p) :=
  Impl.dispatch p

/-- Universal execution propagates every result; it does not turn a failed
lawful obligation into a universal-success assertion. -/
def FinalConclusionImpl.finalConclusions
    {S : ParametricSubstitutionSchema} {o : S.Outer} {l : S.LawParam o}
    {law : S.SourceParam o l → Prop}
    {L : S.SourceParam o l → Type*} [∀ q, PseudoMetricSpace (L q)] [∀ q, T2Space (L q)]
    [∀ q, ProperSpace (L q)]
    (Impl : FinalConclusionImpl S o l law L) (p : S.SourceParam o l)
    [Decidable (law p)] :
    Except (LawConstructorOutput S o l law p (Impl.producer p) (L p))
      (Impl.dispatch p).AcceptedOutput :=
  (Impl.dispatch p).finalize

/-- A successful dispatch carries the actual certified spectral/geometric
artifact, rather than a bare admissibility marker. -/
theorem FinalConclusionImpl.dispatch_admissible_finalConclusions
    {S : ParametricSubstitutionSchema} {o : S.Outer} {l : S.LawParam o}
    {law : S.SourceParam o l → Prop}
    {L : S.SourceParam o l → Type*} [∀ q, PseudoMetricSpace (L q)] [∀ q, T2Space (L q)]
    [∀ q, ProperSpace (L q)]
    (Impl : FinalConclusionImpl S o l law L) (p : S.SourceParam o l)
    [Decidable (law p)]
    (C : LawConclusionWitness S o l p (L p))
    (_h : Impl.dispatch p = .success C) :
    LawConclusion S o l p (L p) :=
  ⟨C⟩

/-- Catching a lawful full-rank obstruction refutes the claimed guarantee.
It is not reported as a violation of the input law. -/
theorem FinalConclusionImpl.dispatch_unavailable_law_insufficient
    {S : ParametricSubstitutionSchema} {o : S.Outer} {l : S.LawParam o}
    {law : S.SourceParam o l → Prop}
    {L : S.SourceParam o l → Type*} [∀ q, PseudoMetricSpace (L q)] [∀ q, T2Space (L q)]
    [∀ q, ProperSpace (L q)]
    (Impl : FinalConclusionImpl S o l law L) (p : S.SourceParam o l)
    [Decidable (law p)] (hp : law p)
    (obstruction : FiniteQuotientObstruction (Impl.producer p).ring.relationHNF)
    (h : Impl.dispatch p = .unavailable obstruction) :
    ¬ LawOutcome.Guarantee ((Impl.producer p).ring.rankUnderLaw (law p)) :=
  LawOutcome.guarantee_fails_of_unavailable (Impl.dispatch p) hp obstruction h

theorem FinalConclusionImpl.dispatch_preserves_HNF
    {S : ParametricSubstitutionSchema} {o : S.Outer} {l : S.LawParam o}
    {law : S.SourceParam o l → Prop}
    {L : S.SourceParam o l → Type*} [∀ q, PseudoMetricSpace (L q)] [∀ q, T2Space (L q)]
    [∀ q, ProperSpace (L q)]
    (Impl : FinalConclusionImpl S o l law L) (p : S.SourceParam o l)
    [Decidable (law p)] :
    (Impl.dispatch p).rankResult.lattice = (Impl.producer p).ring.relationHNF := rfl

/-! Legacy adjugate/Cramer diagnostics are intentionally not part of the
constructor certificate path. -/
/-
theorem ConstructorSemanticCertificate.qbetaRight_positive
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    ∀ a, 0 < evalPolynomialVector (qbetaVectorPolynomial B.qbetaRight)
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam a := by
  obtain ⟨c, hc, htransport⟩ := B.qbetaRight_transport
  have hN : 2 ≤ (S.at o l).alphabetLength p := B.alphabet_nontrivial
  intro a
  rw [htransport a]
  apply mul_pos hc
  have hpos := ((B.canonicalQFormula.right_positive a).toPositive
    (S.canonicalRootCertificate o l p B.reachability.connectivity
      B.block_expanding B.alphabet_nontrivial).lam
    (B.canonicalQFormula.right_beta_mem a)
    (B.canonicalQFormula.right_lower_positive a)).beta_positive
  have hpos' : 0 < evalPolynomialVector
      (canonicalPolynomialRightRaw (derivedSubstitution (S.at o l) p)
        ⟨(S.at o l).alphabetLength p - 1, by omega⟩)
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam a := by
    simpa [evalPolynomialVector, Polynomial.eval₂_eq_eval_map] using hpos
  rw [canonicalPolynomialRightRaw_eval] at hpos'
  exact hpos'

theorem ConstructorSemanticCertificate.qbetaLeft_positive
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    ∀ a, 0 < evalPolynomialVector (qbetaVectorPolynomial B.qbetaLeft)
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam a := by
  obtain ⟨c, hc, htransport⟩ := B.qbetaLeft_transport
  have hN : 2 ≤ (S.at o l).alphabetLength p := B.alphabet_nontrivial
  intro a
  rw [htransport a]
  apply mul_pos hc
  have hpos := ((B.canonicalQFormula.left_positive a).toPositive
    (S.canonicalRootCertificate o l p B.reachability.connectivity
      B.block_expanding B.alphabet_nontrivial).lam
    (B.canonicalQFormula.left_beta_mem a)
    (B.canonicalQFormula.left_lower_positive a)).beta_positive
  have hpos' : 0 < evalPolynomialVector
      (canonicalPolynomialLeftRaw (derivedSubstitution (S.at o l) p)
        ⟨(S.at o l).alphabetLength p - 1, by omega⟩)
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam a := by
    simpa [evalPolynomialVector, Polynomial.eval₂_eq_eval_map] using hpos
  rw [canonicalPolynomialLeftRaw_eval] at hpos'
  exact hpos'

theorem ConstructorSemanticCertificate.qbetaRight_eigen
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    ∀ i, ∑ j, ((incidenceMatrix B.substitution i j : ℝ)) *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaRight)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam j =
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaRight)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam i := by
  obtain ⟨c, hc, htransport⟩ := B.qbetaRight_transport
  have hN : 2 ≤ (S.at o l).alphabetLength p := B.alphabet_nontrivial
  intro i
  change ∑ j, ((incidenceMatrix (derivedSubstitution (S.at o l) p) i j : ℝ)) *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaRight)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam j = _
  have hroot :=
    canonicalRightRaw_eigen (derivedSubstitution (S.at o l) p)
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam
      ⟨(S.at o l).alphabetLength p - 1, by omega⟩
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).determinant_zero
  calc
    ∑ j, ((incidenceMatrix (derivedSubstitution (S.at o l) p) i j : ℝ)) *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaRight)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam j =
        ∑ j, ((incidenceMatrix (derivedSubstitution (S.at o l) p) i j : ℝ)) *
          (c * canonicalRightRaw (derivedSubstitution (S.at o l) p)
            (S.canonicalRootCertificate o l p B.reachability.connectivity
              B.block_expanding B.alphabet_nontrivial).lam
            ⟨(S.at o l).alphabetLength p - 1, by omega⟩ j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [htransport j]
    _ = c * (∑ j, ((incidenceMatrix (derivedSubstitution (S.at o l) p) i j : ℝ)) *
          canonicalRightRaw (derivedSubstitution (S.at o l) p)
            (S.canonicalRootCertificate o l p B.reachability.connectivity
              B.block_expanding B.alphabet_nontrivial).lam
            ⟨(S.at o l).alphabetLength p - 1, by omega⟩ j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = c * ((S.canonicalRootCertificate o l p B.reachability.connectivity
          B.block_expanding B.alphabet_nontrivial).lam *
        canonicalRightRaw (derivedSubstitution (S.at o l) p)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam
          ⟨(S.at o l).alphabetLength p - 1, by omega⟩ i) := by
          rw [hroot i]
    _ = (S.canonicalRootCertificate o l p B.reachability.connectivity
          B.block_expanding B.alphabet_nontrivial).lam *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaRight)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam i := by
          rw [htransport i]
          ring

theorem ConstructorSemanticCertificate.qbetaLeft_eigen
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    ∀ j, ∑ i, ((incidenceMatrix B.substitution i j : ℝ)) *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaLeft)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam i =
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaLeft)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam j := by
  obtain ⟨c, hc, htransport⟩ := B.qbetaLeft_transport
  have hN : 2 ≤ (S.at o l).alphabetLength p := B.alphabet_nontrivial
  intro j
  change ∑ i, ((incidenceMatrix (derivedSubstitution (S.at o l) p) i j : ℝ)) *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaLeft)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam i = _
  have hroot :=
    canonicalLeftRaw_eigen (derivedSubstitution (S.at o l) p)
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam
      ⟨(S.at o l).alphabetLength p - 1, by omega⟩
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).determinant_zero
  calc
    ∑ i, ((incidenceMatrix (derivedSubstitution (S.at o l) p) i j : ℝ)) *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaLeft)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam i =
        ∑ i, ((incidenceMatrix (derivedSubstitution (S.at o l) p) i j : ℝ)) *
          (c * canonicalLeftRaw (derivedSubstitution (S.at o l) p)
            (S.canonicalRootCertificate o l p B.reachability.connectivity
              B.block_expanding B.alphabet_nontrivial).lam
            ⟨(S.at o l).alphabetLength p - 1, by omega⟩ i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [htransport i]
    _ = c * (∑ i, ((incidenceMatrix (derivedSubstitution (S.at o l) p) i j : ℝ)) *
          canonicalLeftRaw (derivedSubstitution (S.at o l) p)
            (S.canonicalRootCertificate o l p B.reachability.connectivity
              B.block_expanding B.alphabet_nontrivial).lam
            ⟨(S.at o l).alphabetLength p - 1, by omega⟩ i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = c * ((S.canonicalRootCertificate o l p B.reachability.connectivity
          B.block_expanding B.alphabet_nontrivial).lam *
        canonicalLeftRaw (derivedSubstitution (S.at o l) p)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam
          ⟨(S.at o l).alphabetLength p - 1, by omega⟩ j) := by
          rw [hroot j]
    _ = (S.canonicalRootCertificate o l p B.reachability.connectivity
          B.block_expanding B.alphabet_nontrivial).lam *
        evalPolynomialVector (qbetaVectorPolynomial B.qbetaLeft)
          (S.canonicalRootCertificate o l p B.reachability.connectivity
            B.block_expanding B.alphabet_nontrivial).lam j := by
          rw [htransport j]
          ring

noncomputable def ConstructorSemanticCertificate.perronFromQBeta
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) : PerronData B.substitution := by
  have hN : 2 ≤ (S.at o l).alphabetLength p := B.alphabet_nontrivial
  letI : Nonempty (Fin ((S.at o l).alphabetLength p)) :=
    ⟨⟨0, by omega⟩⟩
  exact PerronData.ofEigenpairs
    (S.canonicalRootCertificate o l p B.reachability.connectivity
      B.block_expanding B.alphabet_nontrivial).lam
    (evalPolynomialVector (qbetaVectorPolynomial B.qbetaRight)
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam)
    (evalPolynomialVector (qbetaVectorPolynomial B.qbetaLeft)
      (S.canonicalRootCertificate o l p B.reachability.connectivity
        B.block_expanding B.alphabet_nontrivial).lam)
    (S.canonicalRootCertificate o l p B.reachability.connectivity
      B.block_expanding B.alphabet_nontrivial).lam_gt_one
    B.qbetaRight_positive B.qbetaLeft_positive
    B.qbetaRight_eigen B.qbetaLeft_eigen

theorem ConstructorSemanticCertificate.perronFromQBeta_lam
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    (B.perronFromQBeta).lam = B.perron.lam := by
  rfl

 -/
def ConstructorSemanticCertificate.collaredSourceInput
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (_B : ConstructorSemanticCertificate S o l p L) :
    ExactQCollaredSourceInput (S.basis o l p)
      (Fin (S.alphabetLength o l p)) :=
  Foundations.Substitutions.Semantics.ParametricSubstitutionSchema.collaredSourceInput
    S o l p

def ConstructorSemanticCertificate.constructorCoverageControl
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (_B : ConstructorSemanticCertificate S o l p L)
    (q : ExactScalarState (S.basis o l p)) :
    QApproximationTower S o l p q :=
  universalConstructorCoverageControl S o l p q

/-! The finite-place family transport uses the same ring equality as the
coverage transport.  This is a dependent type cast into the constructor's
already-produced Q adelic output, not a second family construction. -/

def ConstructorSemanticCertificate.constructorAdelicApproximation
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (q : ExactScalarState B.ring) :
    QAdelicApproximationOutput S o l p (B.ring_eq ▸ q) :=
  (universalSourceConstructor S o l p).adelicApproximation (B.ring_eq ▸ q)

def ConstructorSemanticCertificate.constructorPlaceTower
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (q : ExactScalarState B.ring) :
    QFinitePlacePrefixTower (F := S.at o l) (p := p)
      (universalNormalizedSourceWord S o l p (B.ring_eq ▸ q)) :=
  (B.constructorAdelicApproximation q).placeTower

def ConstructorSemanticCertificate.constructorMixedTower
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (q : ExactScalarState B.ring)
    (modulus : ℕ) :
    QMixedApproximationView S o l p (B.ring_eq ▸ q) modulus :=
  (B.constructorAdelicApproximation q).mixedTower modulus

@[simp] theorem ConstructorSemanticCertificate.constructorCoverageControl_word
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (q : ExactScalarState (S.basis o l p)) :
    (B.constructorCoverageControl q).path.word =
      B.collaredSourceInput.normalizedWord q := by
  rfl

@[simp] theorem ConstructorSemanticCertificate.constructorCoverageControl_cut
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (q : ExactScalarState (S.basis o l p)) :
    (B.constructorCoverageControl q).cut =
      (B.constructorCoverageControl q).path.word.length := by
  rfl

noncomputable def ConstructorSemanticCertificate.nativeQRealization
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    ExactQAffineRealization B.substitution
      (B.mtData.stable.Space × L) :=
  B.mtData.exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily) B.perron B.alphabetTable B.weight
    B.weight_valid

@[simp] theorem ConstructorSemanticCertificate.nativeQRealization_point
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (x : StrandLattice
      (Fin ((S.at o l).alphabetLength p))) :
    B.nativeQRealization.point x =
      (B.mtData.exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily) B.perron B.alphabetTable B.weight
        B.weight_valid).point x := by
  rfl

@[simp] theorem ConstructorSemanticCertificate.nativeQRealization_affine
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (e : PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))
    (z : B.mtData.stable.Space × L) :
    B.nativeQRealization.affine e z =
      (B.mtData.exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily) B.perron B.alphabetTable B.weight
        B.weight_valid).affine e z := by
  rfl

def ConstructorSemanticCertificate.nativeQImage
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (b : Fin ((S.at o l).alphabetLength p)) :
    Set (B.mtData.stable.Space × L) :=
  B.nativeQRealization.qImage b

theorem nativeQImage_mem_iff_base_or_step
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (b : Fin ((S.at o l).alphabetLength p))
    (z : B.mtData.stable.Space × L) :
    z ∈ B.nativeQImage b ↔
      (∃ h0 : MTZeroLeftExtendablePath B.substitution b [],
        z = B.nativeQRealization.point 0) ∨
      ∃ (a : Fin ((S.at o l).alphabetLength p))
        (e : PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))
        (y : B.mtData.stable.Space × L),
        e.Valid B.substitution ∧ e.parent = a ∧ e.letter = b ∧
          y ∈ B.nativeQImage a ∧
          z = B.nativeQRealization.affine e y := by
  exact ExactQAffineRealization.mem_qImage_iff_base_or_step
    B.nativeQRealization b z

noncomputable def exactSubtile
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (b : Fin ((S.at o l).alphabetLength p)) :
    Set (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint
      B.perron ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily)) :=
  ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile B.perron B.alphabetTable B.weight b

noncomputable def ConstructorSemanticCertificate.completedQRealization
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    ExactQAffineRealization B.substitution
      (DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint
        B.perron ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily)) :=
  ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).exactQRealization B.places_valid B.perron
    B.alphabetTable B.weight B.weight_valid

@[simp] theorem ConstructorSemanticCertificate.completedQRealization_point
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (x : StrandLattice (Fin ((S.at o l).alphabetLength p))) :
    B.completedQRealization.point x =
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight x := by
  rfl

@[simp] theorem ConstructorSemanticCertificate.completedQRealization_affine
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (e : PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))
    (z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint
      B.perron ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily)) :
    B.completedQRealization.affine e z =
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint B.places_valid B.perron
        B.alphabetTable B.weight e z := by
  rfl

def oneStepOfMomentEdge
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (e : MomentEdge (S.at o l) p 1) :
    PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)) where
  parent := e.source
  letter := e.target
  pre := e.prefix
  suffix := e.suffix

theorem oneStepOfMomentEdge_valid
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (e : MomentEdge (S.at o l) p 1) :
    (oneStepOfMomentEdge e).Valid B.substitution := by
  have hk : e.position <
      (blockWord (S.at o l) p 1 e.source).length := e.position.isLt
  have hdecomp {α} (w : List α) (k : ℕ) (hk : k < w.length) :
      w = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
    calc
      w = w.take (k + 1) ++ w.drop (k + 1) :=
        (List.take_append_drop (k + 1) w).symm
      _ = (w.take k ++ [w[k]]) ++ w.drop (k + 1) := by
        rw [List.take_succ]
        simp [List.getElem?_eq_getElem hk]
      _ = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
        simp [List.append_assoc]
  have hw := hdecomp (blockWord (S.at o l) p 1 e.source)
    e.position hk
  have hw' : blockWord (S.at o l) p 1 e.source =
      e.prefix ++ [e.target] ++ e.suffix := by
    change blockWord (S.at o l) p 1 e.source =
      (blockWord (S.at o l) p 1 e.source).take e.position ++
        [(blockWord (S.at o l) p 1 e.source).get e.position] ++
        (blockWord (S.at o l) p 1 e.source).drop (e.position + 1)
    exact hw
  have hbw : blockWord (S.at o l) p 1 e.source =
      derivedSubstitution (S.at o l) p e.source := by
    change substituteIterate (derivedSubstitution (S.at o l) p) 1 e.source = _
    simp [substituteIterate, substituteWord]
  change B.substitution e.source = e.prefix ++ [e.target] ++ e.suffix
  exact hbw.symm.trans hw'

theorem oneStepOfMomentEdge_mem_targetSubtile
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (e : MomentEdge (S.at o l) p 1)
    {z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint
      B.perron ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily)}
    (hz : z ∈ exactSubtile B e.source) :
    ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint B.places_valid B.perron
      B.alphabetTable B.weight (oneStepOfMomentEdge e) z ∈
      exactSubtile B e.target := by
  have hevalid := oneStepOfMomentEdge_valid B e
  unfold exactSubtile at hz ⊢
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint_mem_mtQSubtile B.places_valid
    B.perron B.alphabetTable B.weight B.weight_valid
    (oneStepOfMomentEdge e) hevalid rfl rfl hz

noncomputable def completedAffinePath
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p))))
    (z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint
      B.perron ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily)) :
    DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint
    B.perron ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily) :=
  path.foldl (fun y e => ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint B.places_valid
    B.perron B.alphabetTable B.weight e y) z

theorem completedAffinePath_append
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (xs ys : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p))))
    (z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint
      B.perron ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily)) :
    completedAffinePath B (xs ++ ys) z =
      completedAffinePath B ys (completedAffinePath B xs z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons e xs ih =>
      change completedAffinePath B (xs ++ ys)
          (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint B.places_valid B.perron
            B.alphabetTable B.weight e z) =
        completedAffinePath B ys
          (completedAffinePath B xs
            (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint B.places_valid B.perron
              B.alphabetTable B.weight e z))
      exact ih (z := ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint B.places_valid B.perron
        B.alphabetTable B.weight e z)

theorem completedAffinePath_point_address
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))) :
    completedAffinePath B path
        (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight 0) =
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) := by
  induction path using List.reverseRecOn with
  | nil => simp [completedAffinePath, mtPathLatticeAddress]
  | append_singleton path e ih =>
      calc
        completedAffinePath B (path ++ [e])
            (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight 0) =
            completedAffinePath B [e]
              (completedAffinePath B path
                (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight 0)) :=
          completedAffinePath_append B path [e] _
        _ = completedAffinePath B [e]
              (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
                (mtPathLatticeAddress B.substitution path)) := by rw [ih]
        _ = ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint B.places_valid B.perron
              B.alphabetTable B.weight e
              (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
                (mtPathLatticeAddress B.substitution path)) := by rfl
        _ = ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
              (mtExactStep B.substitution e
                (mtPathLatticeAddress B.substitution path)) := by
          symm
          exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint_mtExactStep B.places_valid B.perron
            B.alphabetTable B.weight B.weight_valid e
            (mtPathLatticeAddress B.substitution path)
        _ = ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
              (mtPathLatticeAddress B.substitution (path ++ [e])) := by
          rw [mtPathLatticeAddress_append_singleton]

theorem completedAffinePath_mem_targetSubtile
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    {a b : Fin ((S.at o l).alphabetLength p)}
    {path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))}
    (hvalid : PrefixSuffixPathValid B.substitution path)
    (hend : PrefixSuffixPathEndsAt b path)
    (hstart : PrefixSuffixPathStartsAt a path)
    (hbase : path = [] → b = a)
    {z : DisplayedFiniteAdelicCompletionFamily.CompletedAdelicPoint
      B.perron ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily)}
    (hz : z ∈ exactSubtile B a) :
    completedAffinePath B path z ∈ exactSubtile B b := by
  unfold exactSubtile at hz ⊢
  induction path generalizing a b z with
  | nil =>
      have hab : b = a := hbase rfl
      subst b
      simpa [completedAffinePath] using hz
  | cons e tail ih =>
      have hparent : e.parent = a := by
        simpa [PrefixSuffixPathStartsAt] using hstart
      cases tail with
      | nil =>
          have hletter : e.letter = b := by
            simpa [PrefixSuffixPathEndsAt] using hend
          have hevalid : e.Valid B.substitution := hvalid.1
          simpa [completedAffinePath] using
            (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint_mem_mtQSubtile B.places_valid
              B.perron B.alphabetTable B.weight B.weight_valid e
              hevalid hparent hletter hz)
      | cons e₂ rest =>
          have htailvalid : PrefixSuffixPathValid B.substitution
              (e₂ :: rest) := hvalid.2.2
          have htailstart : PrefixSuffixPathStartsAt e.letter
              (e₂ :: rest) := by
            simpa [PrefixSuffixPathStartsAt, PrefixSuffixStep.Compatible]
              using hvalid.2.1.symm
          have htailend : PrefixSuffixPathEndsAt b (e₂ :: rest) := by
            simpa [PrefixSuffixPathEndsAt] using hend
          have hfirst : e.Valid B.substitution := hvalid.1
          have hz' := ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint_mem_mtQSubtile
            B.places_valid B.perron B.alphabetTable B.weight
            B.weight_valid e hfirst hparent rfl hz
          have hnonempty : (e₂ :: rest) ≠ [] := by simp
          have hz'' := ih (a := e.letter) (b := b) (z :=
            ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQAffinePoint B.places_valid B.perron
              B.alphabetTable B.weight e z)
            htailvalid htailend htailstart (by
              intro hnil
              exact (hnonempty hnil).elim) hz'
          simpa [completedAffinePath, List.foldl] using hz''

theorem momentEdge_has_valid_prefixSuffixPath
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) :
    ∀ {n : ℕ} (e : MomentEdge (S.at o l) p n),
      ∃ path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p))),
        path.length = n ∧
        PrefixSuffixPathValid B.substitution path ∧
        PrefixSuffixPathEndsAt e.target path ∧
        PrefixSuffixPathStartsAt e.source path := by
  intro n
  induction n with
  | zero =>
      intro e
      refine ⟨[], rfl, ?_, ?_, ?_⟩
      · simp [PrefixSuffixPathValid]
      · simp [PrefixSuffixPathEndsAt]
      · simp [PrefixSuffixPathStartsAt]
  | succ n ih =>
      intro e
      have hk : e.position <
          (blockWord (S.at o l) p (n + 1) e.source).length := e.position.isLt
      have hdecomp {α} (w : List α) (k : ℕ) (hk : k < w.length) :
          w = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
        calc
          w = w.take (k + 1) ++ w.drop (k + 1) :=
            (List.take_append_drop (k + 1) w).symm
          _ = (w.take k ++ [w[k]]) ++ w.drop (k + 1) := by
            rw [List.take_succ]
            simp [List.getElem?_eq_getElem hk]
          _ = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
            simp [List.append_assoc]
      have hw := hdecomp (blockWord (S.at o l) p (n + 1) e.source)
        e.position hk
      change substituteWord (derivedSubstitution (S.at o l) p)
          (blockWord (S.at o l) p n e.source) = _ at hw
      obtain ⟨a, pre1, suf1, hparent, pre2, suf2, hlocal, hpre, hsuf⟩ :=
        exists_decomp_of_flatMap_decomp
          (blockWord (S.at o l) p n e.source)
          (derivedSubstitution (S.at o l) p) e.prefix e.suffix e.target hw
      have hprelen : pre1.length <
          (blockWord (S.at o l) p n e.source).length := by
        rw [hparent]
        simp
      let parent : MomentEdge (S.at o l) p n :=
        ⟨e.source, ⟨pre1.length, hprelen⟩⟩
      have hparent_target : parent.target = a := by
        simp [parent, MomentEdge.target, hparent]
      obtain ⟨path, hpath_length, hpath, hend, hpath_start⟩ := ih parent
      let step : PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)) :=
        { parent := parent.target
          letter := e.target
          pre := pre2
          suffix := suf2 }
      have hstep : step.Valid B.substitution := by
        change B.substitution parent.target = pre2 ++ [e.target] ++ suf2
        rw [hparent_target]
        exact hlocal
      refine ⟨path ++ [step], by simp [hpath_length], ?_, ?_, ?_⟩
      · exact PrefixSuffixPathValid.append_singleton hpath hend
          (by rfl) hstep
      · exact PrefixSuffixPathEndsAt.append_singleton
          B.substitution path step
      · cases path with
        | nil =>
            have hn : n = 0 := hpath_length.symm
            subst n
            have hpre1 : pre1 = [] := by
              have hparent0 : [e.source] = pre1 ++ [a] ++ suf1 := by
                simpa [blockWord] using hparent
              cases pre1 with
              | nil => rfl
              | cons x xs => simp at hparent0
            simp [PrefixSuffixPathStartsAt, step, parent,
              MomentEdge.target, blockWord, hpre1]
        | cons first tail =>
            simpa [PrefixSuffixPathStartsAt] using hpath_start

structure ZeroPrefixLoop {A : Type*} (σ : Substitution A) where
  zero : A
  loop : PrefixSuffixStep A
  loop_parent : loop.parent = zero
  loop_letter : loop.letter = zero
  loop_pre : loop.pre = []
  loop_valid : loop.Valid σ

def zeroPrefixLoopCandidateAux
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A} (root : A) :
    List {e // e ∈ T.stepsFrom σ root} → Option (ZeroPrefixLoop σ)
  | [] => none
  | e :: es =>
      if h : e.1.parent = root ∧ e.1.letter = root ∧ e.1.pre = [] then
        some ⟨root, e.1, h.1, h.2.1, h.2.2,
          T.mem_stepsFrom_valid σ root e.2⟩
      else
        zeroPrefixLoopCandidateAux root es

def zeroPrefixLoopCandidate
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) (root : A) :
    Option (ZeroPrefixLoop σ) :=
  zeroPrefixLoopCandidateAux root (T.stepsFrom σ root).attach

theorem zeroPrefixLoopCandidate_some_zero_eq_root
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A} {root : A}
    {Z : ZeroPrefixLoop σ}
    (h : zeroPrefixLoopCandidate T σ root = some Z) :
    Z.zero = root := by
  unfold zeroPrefixLoopCandidate at h
  have haux : ∀ xs : List {e // e ∈ T.stepsFrom σ root},
      zeroPrefixLoopCandidateAux root xs = some Z → Z.zero = root := by
    intro xs
    induction xs with
    | nil => simp [zeroPrefixLoopCandidateAux]
    | cons e es ih =>
        simp only [zeroPrefixLoopCandidateAux]
        split
        · intro hz
          cases hz
          rfl
        · exact ih
  exact haux _ h

structure UniformZeroPrefixInvariant
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) where
  head : A
  tail : A → List A
  image_eq : ∀ a, σ a = head :: tail a

def UniformZeroPrefixInvariant.zeroLoop
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ) : ZeroPrefixLoop σ where
  zero := H.head
  loop := ⟨H.head, H.head, [], H.tail H.head⟩
  loop_parent := rfl
  loop_letter := rfl
  loop_pre := rfl
  loop_valid := by
    unfold PrefixSuffixStep.Valid
    simpa using H.image_eq H.head

theorem UniformZeroPrefixInvariant.zeroPrefixLetter_eq_head
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ)
    {e : PrefixSuffixStep A} (he : e ∈ T.steps σ)
    (hpre : e.pre = []) : e.letter = H.head := by
  have hdecomp := T.mem_steps_decomposition σ he
  rw [hpre, H.image_eq] at hdecomp
  simpa using (congrArg List.head? hdecomp).symm

structure ZeroPrefixCycle {A : Type*} (σ : Substitution A) where
  root : A
  cycle : List (PrefixSuffixStep A)
  nonempty : cycle ≠ []
  valid : PrefixSuffixPathValid σ cycle
  starts : PrefixSuffixPathStartsAt root cycle
  ends : PrefixSuffixPathEndsAt root cycle
  zero_prefix : ∀ e ∈ cycle, e.pre = []

structure ZeroPrefixLengthSpectrum {A : Type*} (σ : Substitution A)
    (b : A) (path : List (PrefixSuffixStep A)) where
  head : ℕ → List (PrefixSuffixStep A)
  length_eq : ∀ n, (head n).length = n
  zero_prefix : ∀ n e, e ∈ head n → e.pre = []
  valid : ∀ n, PrefixSuffixPathValid σ (head n ++ path)
  ends : ∀ n, PrefixSuffixPathEndsAt b (head n ++ path)

theorem ZeroPrefixLengthSpectrum.toMTZeroLeftExtendablePath
    {A : Type*} {σ : Substitution A} {b : A}
    {path : List (PrefixSuffixStep A)}
    (W : ZeroPrefixLengthSpectrum σ b path)
    (hpath : PrefixSuffixPathValid σ path)
    (hend : PrefixSuffixPathEndsAt b path) :
    MTZeroLeftExtendablePath σ b path := by
  refine ⟨hpath, hend, ?_⟩
  intro n
  exact ⟨W.head n, W.length_eq n, W.zero_prefix n,
    W.valid n, W.ends n⟩

def prefixSuffixPathEndsAtBool {A : Type*} [DecidableEq A]
    (b : A) (path : List (PrefixSuffixStep A)) : Bool :=
  match path.getLast? with
  | none => true
  | some e => e.letter == b

def zeroPrefixPathsAt
    {A : Type*} [Fintype A] [DecidableEq A]
  (σ : Substitution A) (T : AlphabetTable A)
    (root b : A) (n : ℕ) : List (List (PrefixSuffixStep A)) :=
  (graphPathsFrom T σ n root).filter fun path =>
    path.all fun e => e.pre == [] && prefixSuffixPathEndsAtBool b path

def zeroPrefixPathExistsAt
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (T : AlphabetTable A)
    (root b : A) (n : ℕ) : Bool :=
  !(zeroPrefixPathsAt σ T root b n).isEmpty

def zeroPrefixLengthProfile
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (T : AlphabetTable A)
    (root b : A) (cap : ℕ) : List (ℕ × Bool) :=
  (List.range (cap + 1)).map fun n =>
    (n, zeroPrefixPathExistsAt σ T root b n)

theorem prefixSuffixPathEndsAtBool_spec
    {A : Type*} [DecidableEq A] (b : A)
    (path : List (PrefixSuffixStep A)) :
    prefixSuffixPathEndsAtBool b path = true ↔
      PrefixSuffixPathEndsAt b path := by
  induction path with
  | nil => simp [prefixSuffixPathEndsAtBool, PrefixSuffixPathEndsAt]
  | cons e tail ih =>
      cases tail with
      | nil => simp [prefixSuffixPathEndsAtBool, PrefixSuffixPathEndsAt]
      | cons e₂ rest =>
          simpa [prefixSuffixPathEndsAtBool, PrefixSuffixPathEndsAt] using ih

def occurrencePathLetters {A : Type*}
    (path : List (PrefixSuffixStep A)) : List A :=
  path.map PrefixSuffixStep.letter

def occurrencePathsMatchingFrom
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (T : AlphabetTable A)
    (root : A) (letters : List A) :
    List (List (PrefixSuffixStep A)) :=
  (graphPathsFrom T σ letters.length root).filter fun path =>
    occurrencePathLetters path == letters

theorem occurrencePathsMatchingFrom_mem_iff
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} {T : AlphabetTable A}
    {root : A} {letters : List A}
    {path : List (PrefixSuffixStep A)} :
    path ∈ occurrencePathsMatchingFrom σ T root letters ↔
      path ∈ graphPathsFrom T σ letters.length root ∧
        occurrencePathLetters path = letters := by
  unfold occurrencePathsMatchingFrom
  simp [occurrencePathLetters]

def occurrencePathAt
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (T : AlphabetTable A)
    (root : A) (letters : List A) :
    Option (List (PrefixSuffixStep A)) :=
  (occurrencePathsMatchingFrom σ T root letters).head?

theorem occurrencePathAt_some_iff
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} {T : AlphabetTable A}
    {root : A} {letters : List A}
    {path : List (PrefixSuffixStep A)} :
    occurrencePathAt σ T root letters = some path ↔
      ∃ rest, occurrencePathsMatchingFrom σ T root letters = path :: rest := by
  unfold occurrencePathAt
  cases h : occurrencePathsMatchingFrom σ T root letters with
  | nil => simp [h]
  | cons x xs =>
      constructor
      · intro hp
        have hx : x = path := by simpa using hp
        subst path
        exact ⟨xs, rfl⟩
      · intro hp
        rcases hp with ⟨rest, hrest⟩
        cases hrest
        rfl

def ConstructorSemanticCertificate.normalizedOccurrencePaths
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (root : Fin ((S.at o l).alphabetLength p))
    (q : ExactScalarState (S.basis o l p)) :
    List (List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))) :=
  occurrencePathsMatchingFrom B.substitution B.alphabetTable root
    (B.constructorCoverageControl q).path.word

def ConstructorSemanticCertificate.normalizedOccurrencePathAt
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (root : Fin ((S.at o l).alphabetLength p))
    (q : ExactScalarState (S.basis o l p)) :
    Option (List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))) :=
  (B.normalizedOccurrencePaths root q).head?

theorem ConstructorSemanticCertificate.normalizedOccurrencePaths_mem_iff
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (root : Fin ((S.at o l).alphabetLength p))
    (q : ExactScalarState (S.basis o l p))
    {path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))} :
    path ∈ B.normalizedOccurrencePaths root q ↔
      path ∈ graphPathsFrom B.alphabetTable B.substitution
          (B.constructorCoverageControl q).cut root ∧
        occurrencePathLetters path =
          (B.constructorCoverageControl q).path.word := by
  exact occurrencePathsMatchingFrom_mem_iff

theorem ConstructorSemanticCertificate.constructorCoverage_nonempty_iff
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (root : Fin ((S.at o l).alphabetLength p))
    (q : ExactScalarState (S.basis o l p)) :
    (∃ path, path ∈ B.normalizedOccurrencePaths root q) ↔
      ∃ path,
        path ∈ graphPathsFrom B.alphabetTable B.substitution
          (B.constructorCoverageControl q).cut root ∧
        occurrencePathLetters path =
          (B.constructorCoverageControl q).path.word := by
  constructor
  · rintro ⟨path, hpath⟩
    exact ⟨path, (B.normalizedOccurrencePaths_mem_iff root q).mp hpath |>.1,
      (B.normalizedOccurrencePaths_mem_iff root q).mp hpath |>.2⟩
  · rintro ⟨path, hpath, hletters⟩
    exact ⟨path, (B.normalizedOccurrencePaths_mem_iff root q).mpr
      ⟨hpath, hletters⟩⟩

theorem ConstructorSemanticCertificate.constructorCoverage_of_valid_witness
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (root : Fin ((S.at o l).alphabetLength p))
    (q : ExactScalarState (S.basis o l p))
    {path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))}
    (hvalid : PrefixSuffixPathValid B.substitution path)
    (hstart : PrefixSuffixPathStartsAt root path)
    (hlen : path.length = (B.constructorCoverageControl q).cut)
    (hletters : occurrencePathLetters path =
      (B.constructorCoverageControl q).path.word) :
    path ∈ B.normalizedOccurrencePaths root q := by
  apply (B.normalizedOccurrencePaths_mem_iff root q).mpr
  refine ⟨?_, hletters⟩
  exact graphPathsFrom_mem_of_valid_start_length
    B.alphabetTable B.substitution _ root hvalid hstart hlen

theorem ConstructorSemanticCertificate.constructorCoverage_of_oneLetter
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (q : ExactScalarState (S.basis o l p))
    (root b : Fin ((S.at o l).alphabetLength p))
    (hqword : (B.constructorCoverageControl q).path.word = [b])
    (hb : b ∈ B.substitution root) :
    ∃ path,
      path ∈ B.normalizedOccurrencePaths root q ∧
      occurrencePathLetters path =
        (B.constructorCoverageControl q).path.word := by
  obtain ⟨e, he, hletter⟩ := stepsFrom_letter_mem_iff
    B.alphabetTable B.substitution root b |>.mpr hb
  have hword : B.collaredSourceInput.normalizedWord q = [b] := by
    simpa [ConstructorSemanticCertificate.constructorCoverageControl_word] using hqword
  refine ⟨[e], ?_, ?_⟩
  · apply B.constructorCoverage_of_valid_witness root q
    · exact (prefixSuffixPathValid_singleton B.substitution e).mpr
        (B.alphabetTable.mem_stepsFrom_valid B.substitution root he)
    · exact B.alphabetTable.mem_stepsFrom_parent B.substitution root he
    · simp [ConstructorSemanticCertificate.constructorCoverageControl_cut, hword]
      rfl
    · simp [occurrencePathLetters, hletter, hword]
  · simp [occurrencePathLetters, hletter, hword]

theorem ConstructorSemanticCertificate.normalizedOccurrencePathAt_some_iff
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (root : Fin ((S.at o l).alphabetLength p))
    (q : ExactScalarState (S.basis o l p))
    {path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))} :
    B.normalizedOccurrencePathAt root q = some path ↔
      ∃ rest, B.normalizedOccurrencePaths root q = path :: rest := by
  unfold ConstructorSemanticCertificate.normalizedOccurrencePathAt
  exact occurrencePathAt_some_iff

theorem ConstructorSemanticCertificate.normalizedOccurrencePathAt_some_certificate
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (root : Fin ((S.at o l).alphabetLength p))
    (q : ExactScalarState (S.basis o l p))
    {path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))}
    (hsome : B.normalizedOccurrencePathAt root q = some path) :
    PrefixSuffixPathValid B.substitution path ∧
      PrefixSuffixPathStartsAt root path ∧
      path.length = (B.collaredSourceInput.normalizedWord q).length ∧
      occurrencePathLetters path = B.collaredSourceInput.normalizedWord q := by
  have hhead := (B.normalizedOccurrencePathAt_some_iff root q).mp hsome
  rcases hhead with ⟨rest, hrest⟩
  have hmem : path ∈ B.normalizedOccurrencePaths root q := by
    rw [hrest]
    simp
  have hmatch := (B.normalizedOccurrencePaths_mem_iff root q).mp hmem
  exact ⟨(graphPathsFrom_mem_valid_start_length B.alphabetTable
    B.substitution _ root hmatch.1).1,
    (graphPathsFrom_mem_valid_start_length B.alphabetTable
      B.substitution _ root hmatch.1).2.1,
    (graphPathsFrom_mem_valid_start_length B.alphabetTable
      B.substitution _ root hmatch.1).2.2,
    hmatch.2⟩

def zeroPrefixPathAt
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} {T : AlphabetTable A}
    (root b : A) (n : ℕ) : Option (List (PrefixSuffixStep A)) :=
  (zeroPrefixPathsAt σ T root b n).head?

theorem zeroPrefixPathAt_some_iff
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} {T : AlphabetTable A}
    {root b : A} {n : ℕ} {path : List (PrefixSuffixStep A)} :
    zeroPrefixPathAt (σ := σ) (T := T) root b n = some path ↔
      ∃ rest, zeroPrefixPathsAt σ T root b n = path :: rest := by
  unfold zeroPrefixPathAt
  cases h : zeroPrefixPathsAt σ T root b n with
  | nil => simp [h]
  | cons x xs =>
      constructor
      · intro hp
        have hx : x = path := by simpa using hp
        subst path
        exact ⟨xs, rfl⟩
      · intro hp
        rcases hp with ⟨rest, hrest⟩
        cases hrest
        rfl

theorem prefixSuffixPathValid_append
    {A : Type*} [Fintype A] [DecidableEq A] {σ : Substitution A}
    {root : A} {cycle path : List (PrefixSuffixStep A)}
    (hcycle : PrefixSuffixPathValid σ cycle)
    (hcycle_end : PrefixSuffixPathEndsAt root cycle)
    (hpath : PrefixSuffixPathValid σ path)
    (hpath_start : PrefixSuffixPathStartsAt root path) :
    PrefixSuffixPathValid σ (cycle ++ path) := by
  induction path generalizing cycle root with
  | nil => simpa using hcycle
  | cons e tail ih =>
      have heparent : e.parent = root := by
        simpa [PrefixSuffixPathStartsAt] using hpath_start
      cases tail with
      | nil =>
          simpa using PrefixSuffixPathValid.append_singleton
            hcycle hcycle_end heparent hpath.1
      | cons e₂ rest =>
          have htail : PrefixSuffixPathValid σ (e₂ :: rest) := hpath.2.2
          have htail_start : PrefixSuffixPathStartsAt e.letter (e₂ :: rest) := by
            simpa [PrefixSuffixPathStartsAt, PrefixSuffixStep.Compatible]
              using hpath.2.1.symm
          have hfirst : PrefixSuffixPathValid σ (cycle ++ [e]) :=
            PrefixSuffixPathValid.append_singleton hcycle hcycle_end
              heparent hpath.1
          have hfirst_end : PrefixSuffixPathEndsAt e.letter (cycle ++ [e]) := by
            simpa [List.append_assoc] using
              PrefixSuffixPathEndsAt.append_singleton σ cycle e
          have hrest := ih (cycle := cycle ++ [e])
            (root := e.letter) hfirst hfirst_end htail htail_start
          simpa [List.append_assoc] using hrest

def zeroPrefixHead {A : Type*} {σ : Substitution A}
    (Z : ZeroPrefixLoop σ) : ℕ → List (PrefixSuffixStep A)
  | 0 => []
  | n + 1 => Z.loop :: zeroPrefixHead Z n

@[simp] theorem zeroPrefixHead_length {A : Type*} {σ : Substitution A}
    (Z : ZeroPrefixLoop σ)
    (n : ℕ) : (zeroPrefixHead Z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroPrefixHead, ih]

@[simp] theorem zeroPrefixHead_zeroPrefixes {A : Type*} {σ : Substitution A}
    (Z : ZeroPrefixLoop σ) (n : ℕ) :
    ∀ e ∈ zeroPrefixHead Z n, e.pre = [] := by
  induction n with
  | zero => simp [zeroPrefixHead]
  | succ n ih =>
      intro e he
      simp only [zeroPrefixHead, List.mem_cons] at he
      rcases he with rfl | he
      · exact Z.loop_pre
      · exact ih e he

theorem zeroPrefixHead_append_valid {A : Type*}
    {σ : Substitution A} (Z : ZeroPrefixLoop σ)
    (n : ℕ) {path : List (PrefixSuffixStep A)}
    (hvalid : PrefixSuffixPathValid σ path)
    (hstart : PrefixSuffixPathStartsAt Z.zero path) :
    PrefixSuffixPathValid σ (zeroPrefixHead Z n ++ path) := by
  induction n generalizing path with
  | zero => simpa [zeroPrefixHead] using hvalid
  | succ n ih =>
      have hvalidTail := ih hvalid hstart
      have hstartTail : PrefixSuffixPathStartsAt Z.zero
          (zeroPrefixHead Z n ++ path) := by
        cases n with
        | zero => simpa [zeroPrefixHead] using hstart
        | succ n => simp [zeroPrefixHead, PrefixSuffixPathStartsAt,
            Z.loop_parent]
      have hprepend : PrefixSuffixPathValid σ
          (Z.loop :: (zeroPrefixHead Z n ++ path)) := by
        cases htail : zeroPrefixHead Z n ++ path with
        | nil =>
            simp [PrefixSuffixPathValid, Z.loop_valid, htail]
        | cons e es =>
            have htailValid : PrefixSuffixPathValid σ (e :: es) := by
              simpa [htail] using hvalidTail
            have htailStart : PrefixSuffixPathStartsAt Z.zero (e :: es) := by
              simpa [htail] using hstartTail
            simp only [PrefixSuffixPathValid]
            refine ⟨Z.loop_valid, ?_, htailValid⟩
            simpa [PrefixSuffixStep.Compatible, Z.loop_letter,
              PrefixSuffixPathStartsAt] using htailStart.symm
      simpa [zeroPrefixHead, List.cons_append] using hprepend
      
theorem zeroPrefixHead_preserves_end {A : Type*}
    {σ : Substitution A} (Z : ZeroPrefixLoop σ) (n : ℕ) (b : A)
    {path : List (PrefixSuffixStep A)}
    (hend : PrefixSuffixPathEndsAt b path)
    (hne : path ≠ []) :
    PrefixSuffixPathEndsAt b (zeroPrefixHead Z n ++ path) := by
  cases path with
  | nil => exact (hne rfl).elim
  | cons e tail => simpa [PrefixSuffixPathEndsAt]
      using hend

theorem zeroPrefixHead_endsAt_zero {A : Type*}
    {σ : Substitution A} (Z : ZeroPrefixLoop σ) (n : ℕ) :
    PrefixSuffixPathEndsAt Z.zero (zeroPrefixHead Z n) := by
  induction n with
  | zero => simp [zeroPrefixHead, PrefixSuffixPathEndsAt]
  | succ n ih =>
      cases n with
      | zero => simp [zeroPrefixHead, PrefixSuffixPathEndsAt, Z.loop_letter]
      | succ n =>
          simpa [zeroPrefixHead, PrefixSuffixPathEndsAt] using ih

def ZeroPrefixLoop.zeroPrefixSpectrumForPath
    {A : Type*} {σ : Substitution A}
    (Z : ZeroPrefixLoop σ)
    {b : A} {path : List (PrefixSuffixStep A)}
    (hvalid : PrefixSuffixPathValid σ path)
    (hend : PrefixSuffixPathEndsAt b path)
    (hstart : PrefixSuffixPathStartsAt Z.zero path)
    (hbase : path = [] → b = Z.zero) :
    ZeroPrefixLengthSpectrum σ b path where
  head := zeroPrefixHead Z
  length_eq := fun n => zeroPrefixHead_length Z n
  zero_prefix := fun n e he => zeroPrefixHead_zeroPrefixes Z n e he
  valid := fun n => zeroPrefixHead_append_valid Z n hvalid hstart
  ends := by
    intro n
    by_cases hne : path = []
    · subst path
      have hb : b = Z.zero := hbase rfl
      subst b
      simpa using zeroPrefixHead_endsAt_zero Z n
    · exact zeroPrefixHead_preserves_end Z n b hend hne

theorem UniformZeroPrefixInvariant.zeroPrefixPathExists_head
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ) (root : A) (depth : ℕ) :
    zeroPrefixPathExistsAt σ T root H.head depth = true := by
  let Z := H.zeroLoop
  have hz : Z.zero = H.head := rfl
  have hloop : Z.loop ∈ T.stepsFrom σ H.head := by
    apply List.mem_filter.mpr
    refine ⟨T.valid_mem_steps σ Z.loop Z.loop_valid, ?_⟩
    simp [AlphabetTable.stepsFrom, Z.loop_parent, hz]
  have hloopPaths : ∀ k,
      zeroPrefixHead Z k ∈ graphPathsFrom T σ k H.head := by
    intro k
    induction k with
    | zero => simp [zeroPrefixHead, graphPathsFrom]
    | succ k ih =>
        rw [graphPathsFrom_succ]
        apply List.mem_flatMap.mpr
        refine ⟨Z.loop, hloop, ?_⟩
        apply List.mem_map.mpr
        exact ⟨zeroPrefixHead Z k, ih, rfl⟩
  let hfirst : PrefixSuffixStep A :=
    ⟨root, H.head, [], H.tail root⟩
  have hfirst_valid : hfirst.Valid σ := by
    unfold PrefixSuffixStep.Valid
    change σ root = H.head :: H.tail root
    exact H.image_eq root
  have hfirst_mem : hfirst ∈ T.stepsFrom σ root := by
    apply List.mem_filter.mpr
    refine ⟨T.valid_mem_steps σ hfirst hfirst_valid, ?_⟩
    simp [hfirst]
  have hpath : ∀ k,
      hfirst :: zeroPrefixHead Z k ∈
        graphPathsFrom T σ (k + 1) root := by
    intro k
    rw [graphPathsFrom_succ]
    apply List.mem_flatMap.mpr
    refine ⟨hfirst, hfirst_mem, ?_⟩
    apply List.mem_map.mpr
    exact ⟨zeroPrefixHead Z k, by simpa [hfirst] using hloopPaths k, rfl⟩
  cases depth with
  | zero =>
      have hm : ([] : List (PrefixSuffixStep A)) ∈
          zeroPrefixPathsAt σ T root H.head 0 := by
        apply List.mem_filter.mpr
        refine ⟨by simp [graphPathsFrom], ?_⟩
        simp [prefixSuffixPathEndsAtBool]
      have hne : zeroPrefixPathsAt σ T root H.head 0 ≠ [] := by
        intro hnil
        rw [hnil] at hm
        simp at hm
      simp [zeroPrefixPathExistsAt, hne]
  | succ k =>
      let path := hfirst :: zeroPrefixHead Z k
      have hend : PrefixSuffixPathEndsAt H.head path := by
        cases k with
        | zero =>
            dsimp [path, zeroPrefixHead, PrefixSuffixPathEndsAt]
        | succ k =>
            have htail : PrefixSuffixPathEndsAt H.head
                (zeroPrefixHead Z (k + 1)) := by
              simpa [hz] using zeroPrefixHead_endsAt_zero Z (k + 1)
            have hne : zeroPrefixHead Z (k + 1) ≠ [] := by
              simp [zeroPrefixHead]
            cases ht : zeroPrefixHead Z (k + 1) with
            | nil => exact (hne ht).elim
            | cons e es =>
                simp [path, ht, PrefixSuffixPathEndsAt] at htail ⊢
                exact htail
      have hbool : prefixSuffixPathEndsAtBool H.head path = true :=
        (prefixSuffixPathEndsAtBool_spec H.head path).2 hend
      have hpre0 : ∀ n : ℕ,
          (zeroPrefixHead Z n).all (fun e => e.pre == []) = true := by
        intro n
        induction n with
        | zero => simp [zeroPrefixHead]
        | succ k ih =>
            change (Z.loop.pre == [] &&
              (zeroPrefixHead Z k).all (fun e => e.pre == [])) = true
            rw [Bool.and_eq_true]
            exact ⟨by simp [Z.loop_pre], ih⟩
      have hpre := hpre0 k
      have hall : path.all (fun e => e.pre == [] &&
          prefixSuffixPathEndsAtBool H.head path) = true := by
        have hallpre : path.all (fun e => e.pre == []) = true := by
          cases k with
          | zero =>
              change (hfirst.pre == []) = true
              simp [hfirst]
          | succ k =>
              simp only [path, zeroPrefixHead, List.all_cons]
              rw [Bool.and_eq_true]
              exact ⟨by simp [hfirst], hpre0 (k + 1)⟩
        simpa [hbool] using hallpre
      have hm : path ∈ zeroPrefixPathsAt σ T root H.head (k + 1) := by
        apply List.mem_filter.mpr
        exact ⟨by simpa [path] using hpath k, hall⟩
      have hne : zeroPrefixPathsAt σ T root H.head (k + 1) ≠ [] := by
        intro hnil
        rw [hnil] at hm
        simp at hm
      simp [zeroPrefixPathExistsAt, hne]

theorem UniformZeroPrefixInvariant.zeroPrefixProfile_head
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ) (root : A) (cap : ℕ) :
    zeroPrefixLengthProfile σ T root H.head cap =
      (List.range (cap + 1)).map fun n => (n, true) := by
  unfold zeroPrefixLengthProfile
  apply List.map_congr_left
  intro n hn
  simp [H.zeroPrefixPathExists_head root n]

theorem UniformZeroPrefixInvariant.zeroPrefixPathAt_isSome_head
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ) (root : A) (n : ℕ) :
    (zeroPrefixPathAt (σ := σ) (T := T) root H.head n).isSome = true := by
  have h := H.zeroPrefixPathExists_head root n
  unfold zeroPrefixPathAt
  unfold zeroPrefixPathExistsAt at h
  cases hlist : zeroPrefixPathsAt σ T root H.head n with
  | nil => simp [hlist] at h
  | cons x xs => simp [hlist]

def zeroPrefixPathValue
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} {T : AlphabetTable A}
    (root b : A) (n : ℕ) : List (PrefixSuffixStep A) :=
  (zeroPrefixPathAt (σ := σ) (T := T) root b n).getD []

theorem UniformZeroPrefixInvariant.zeroPrefixPathValue_mem
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ) (root : A) (n : ℕ) :
    zeroPrefixPathValue (σ := σ) (T := T) root H.head n ∈
      zeroPrefixPathsAt σ T root H.head n := by
  have hs := H.zeroPrefixPathAt_isSome_head root n
  unfold zeroPrefixPathValue
  cases hopt : zeroPrefixPathAt (σ := σ) (T := T) root H.head n with
  | none => simp [hopt] at hs
  | some path =>
      have hp : path ∈ zeroPrefixPathsAt σ T root H.head n := by
        have hhead := (zeroPrefixPathAt_some_iff
          (σ := σ) (T := T) (root := root) (b := H.head) (n := n)
          (path := path)).mp hopt
        rcases hhead with ⟨rest, hrest⟩
        rw [hrest]
        simp
      simpa [hopt] using hp

def UniformZeroPrefixInvariant.zeroPrefixSpectrum
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ) (root : A) :
    ZeroPrefixLengthSpectrum σ H.head [] where
  head := fun n => zeroPrefixPathValue (σ := σ) (T := T) root H.head n
  length_eq := by
    intro n
    have hm := H.zeroPrefixPathValue_mem root n
    exact (graphPathsFrom_mem_valid_start_length T σ n root
      (List.mem_filter.mp hm).1).2.2
  zero_prefix := by
    intro n e he
    have hm := H.zeroPrefixPathValue_mem root n
    have hall := List.all_eq_true.mp (List.mem_filter.mp hm).2 e he
    have hall' := hall
    simp only [Bool.and_eq_true] at hall'
    exact (by simpa using hall'.1)
  valid := by
    intro n
    have hm := H.zeroPrefixPathValue_mem root n
    simpa using (graphPathsFrom_mem_valid_start_length T σ n root
      (List.mem_filter.mp hm).1).1
  ends := by
    intro n
    have hm := H.zeroPrefixPathValue_mem root n
    have hspec := List.all_eq_true.mp (List.mem_filter.mp hm).2
    by_cases hnil : zeroPrefixPathValue (σ := σ) (T := T) root H.head n = []
    · rw [hnil]
      simp [PrefixSuffixPathEndsAt]
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnil
      have heval := hspec e he
      have heval' : e.pre = [] ∧
          prefixSuffixPathEndsAtBool H.head
            (zeroPrefixPathValue (σ := σ) (T := T) root H.head n) = true := by
        simpa using heval
      simpa [List.append_nil] using
        (prefixSuffixPathEndsAtBool_spec H.head _).mp heval'.2

theorem UniformZeroPrefixInvariant.zeroPrefixSpectrum_leftExtendable
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ) (root : A) :
    MTZeroLeftExtendablePath σ H.head [] := by
  apply (H.zeroPrefixSpectrum root).toMTZeroLeftExtendablePath
  · simp [PrefixSuffixPathValid]
  · simp [PrefixSuffixPathEndsAt]

def UniformZeroPrefixInvariant.zeroPrefixSpectrumForPath
    {A : Type*} [Fintype A] [DecidableEq A]
    {T : AlphabetTable A} {σ : Substitution A}
    (H : UniformZeroPrefixInvariant T σ)
    {b : A} {path : List (PrefixSuffixStep A)}
    (hvalid : PrefixSuffixPathValid σ path)
    (hend : PrefixSuffixPathEndsAt b path)
    (hstart : PrefixSuffixPathStartsAt H.head path)
    (hbase : path = [] → b = H.head) :
    ZeroPrefixLengthSpectrum σ b path := by
  exact H.zeroLoop.zeroPrefixSpectrumForPath hvalid hend hstart hbase

theorem momentEdge_mem_exactQ_of_uniformZeroPrefix
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (H : UniformZeroPrefixInvariant B.alphabetTable B.substitution)
    {n : ℕ} (e : MomentEdge (S.at o l) p n)
    (hsource : e.source = H.head) :
    ∃ path,
      MTZeroLeftExtendablePath B.substitution e.target path ∧
      mtPathLatticeAddress B.substitution path ∈
        exactQ B.substitution e.target := by
  obtain ⟨path, hlen, hvalid, hend, hstart⟩ :=
    momentEdge_has_valid_prefixSuffixPath B e
  have hstart' : PrefixSuffixPathStartsAt H.head path := by
    simpa [hsource] using hstart
  have hbase : path = [] → e.target = H.head := by
    intro hpath
    subst path
    have hn : n = 0 := hlen.symm
    subst n
    have hpos : e.position.val = 0 := by
      have hlt := e.position.isLt
      simpa [blockWord] using hlt
    have hepos : e.position =
        ⟨0, by simpa [blockWord] using (show 0 <
          (blockWord (S.at o l) p 0 e.source).length by simp)⟩ := by
      apply Fin.ext
      exact hpos
    change (blockWord (S.at o l) p 0 e.source).get e.position = H.head
    rw [hepos]
    simpa [blockWord] using hsource
  have hz :=
    (H.zeroPrefixSpectrumForPath hvalid hend hstart' hbase).toMTZeroLeftExtendablePath
      hvalid hend
  exact ⟨path, hz, mem_exactQ_of_zeroLeftExtendablePath
    B.substitution e.target path hz⟩

theorem momentEdge_mem_exactImage_of_uniformZeroPrefix
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (H : UniformZeroPrefixInvariant B.alphabetTable B.substitution)
    {n : ℕ} (e : MomentEdge (S.at o l) p n)
    (hsource : e.source = H.head) :
    ∃ path,
      MTZeroLeftExtendablePath B.substitution e.target path ∧
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
        ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight e.target := by
  obtain ⟨path, hz, hq⟩ :=
    momentEdge_mem_exactQ_of_uniformZeroPrefix B H e hsource
  exact ⟨path, hz, ⟨mtPathLatticeAddress B.substitution path, hq, rfl⟩⟩

theorem momentEdge_mem_exactSubtile_of_uniformZeroPrefix
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (H : UniformZeroPrefixInvariant B.alphabetTable B.substitution)
    {n : ℕ} (e : MomentEdge (S.at o l) p n)
    (hsource : e.source = H.head) :
    ∃ path,
      MTZeroLeftExtendablePath B.substitution e.target path ∧
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
        exactSubtile B e.target := by
  obtain ⟨path, hz, himg⟩ :=
    momentEdge_mem_exactImage_of_uniformZeroPrefix B H e hsource
  refine ⟨path, hz, ?_⟩
  unfold exactSubtile
  rw [({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_eq_mtDiagonalClosure_exactImage
    B.perron B.alphabetTable B.weight e.target]
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).subset_mtDiagonalClosure B.perron
    (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight e.target) himg

theorem uniformZeroPrefixPath_point_mem_targetSubtile
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (H : UniformZeroPrefixInvariant B.alphabetTable B.substitution)
    {b : Fin ((S.at o l).alphabetLength p)}
    {path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))}
    (hvalid : PrefixSuffixPathValid B.substitution path)
    (hend : PrefixSuffixPathEndsAt b path)
    (hstart : PrefixSuffixPathStartsAt H.head path)
    (hbase : path = [] → b = H.head) :
    ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
      exactSubtile B b := by
  have hz0q : mtPathLatticeAddress B.substitution [] ∈
      exactQ B.substitution H.head :=
    mem_exactQ_of_zeroLeftExtendablePath B.substitution H.head []
      (H.zeroPrefixSpectrum_leftExtendable H.head)
  have hz0image : ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution []) ∈
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight H.head :=
    ⟨mtPathLatticeAddress B.substitution [], hz0q, rfl⟩
  have hz0 : ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution []) ∈ exactSubtile B H.head := by
    unfold exactSubtile
    rw [({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_eq_mtDiagonalClosure_exactImage
      B.perron B.alphabetTable B.weight H.head]
    exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).subset_mtDiagonalClosure B.perron
      (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight H.head)
      hz0image
  have hpath := completedAffinePath_mem_targetSubtile B hvalid hend
    hstart hbase hz0
  have hzero : mtPathLatticeAddress B.substitution [] = 0 := by rfl
  rw [hzero] at hpath
  rw [completedAffinePath_point_address] at hpath
  simpa using hpath

theorem zeroPrefixLoop_leftExtendable {A : Type*}
    {σ : Substitution A} (Z : ZeroPrefixLoop σ)
    (b : A) {path : List (PrefixSuffixStep A)}
    (hvalid : PrefixSuffixPathValid σ path)
    (hend : PrefixSuffixPathEndsAt b path)
    (hstart : PrefixSuffixPathStartsAt Z.zero path)
    (hbase : path = [] → b = Z.zero) :
    MTZeroLeftExtendablePath σ b path := by
  refine ⟨hvalid, hend, ?_⟩
  intro n
  by_cases hne : path = []
  · subst path
    have hb : b = Z.zero := hbase rfl
    subst b
    refine ⟨zeroPrefixHead Z n, zeroPrefixHead_length Z n,
      zeroPrefixHead_zeroPrefixes Z n, ?_, ?_⟩
    · exact zeroPrefixHead_append_valid Z n hvalid hstart
    · simpa using zeroPrefixHead_endsAt_zero Z n
  · refine ⟨zeroPrefixHead Z n, zeroPrefixHead_length Z n,
      zeroPrefixHead_zeroPrefixes Z n,
      zeroPrefixHead_append_valid Z n hvalid hstart, ?_⟩
    exact zeroPrefixHead_preserves_end Z n b hend hne

theorem momentEdge_mem_exactQ_of_zeroLoop
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    (Z : ZeroPrefixLoop B.substitution)
    {n : ℕ} (e : MomentEdge (S.at o l) p n)
    (hsource : e.source = Z.zero) :
    ∃ path,
      MTZeroLeftExtendablePath B.substitution e.target path ∧
      mtPathLatticeAddress B.substitution path ∈
        exactQ B.substitution e.target := by
  obtain ⟨path, hlen, hvalid, hend, hstart⟩ :=
    momentEdge_has_valid_prefixSuffixPath B e
  have hstart' : PrefixSuffixPathStartsAt Z.zero path := by
    simpa [hsource] using hstart
  have hbase : path = [] → e.target = Z.zero := by
    intro hpath
    subst path
    have hn : n = 0 := hlen.symm
    subst n
    have hpos : e.position.val = 0 := by
      have hlt := e.position.isLt
      simpa [blockWord] using hlt
    have hepos : e.position =
        ⟨0, by simpa [blockWord] using (show 0 <
          (blockWord (S.at o l) p 0 e.source).length by simp)⟩ := by
      apply Fin.ext
      exact hpos
    change (blockWord (S.at o l) p 0 e.source).get e.position = Z.zero
    rw [hepos]
    simpa [blockWord] using hsource
  have hz := zeroPrefixLoop_leftExtendable Z e.target hvalid hend hstart' hbase
  exact ⟨path, hz, mem_exactQ_of_zeroLeftExtendablePath
    B.substitution e.target path hz⟩

theorem momentEdge_mem_exactSubtile_of_zeroPrefixLoopCandidate
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (root : Fin ((S.at o l).alphabetLength p))
    {Z : ZeroPrefixLoop B.substitution}
    (_hloop : zeroPrefixLoopCandidate B.alphabetTable B.substitution root = some Z)
    {n : ℕ} (e : MomentEdge (S.at o l) p n)
    (hsource : e.source = Z.zero) :
    ∃ path,
      MTZeroLeftExtendablePath B.substitution e.target path ∧
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
        exactSubtile B e.target := by
  obtain ⟨path, hz, hq⟩ :=
    momentEdge_mem_exactQ_of_zeroLoop B Z e hsource
  refine ⟨path, hz, ?_⟩
  have himg : ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight e.target :=
    ⟨mtPathLatticeAddress B.substitution path, hq, rfl⟩
  unfold exactSubtile
  rw [({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_eq_mtDiagonalClosure_exactImage
    B.perron B.alphabetTable B.weight e.target]
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).subset_mtDiagonalClosure B.perron
    (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight e.target) himg

theorem momentEdge_mem_exactSubtile_of_computedZeroPrefixLoop
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (root : Fin ((S.at o l).alphabetLength p))
    {Z : ZeroPrefixLoop B.substitution}
    (hloop : zeroPrefixLoopCandidate B.alphabetTable B.substitution root = some Z)
    {n : ℕ} (e : MomentEdge (S.at o l) p n)
    (hsource : e.source = root) :
    ∃ path,
      MTZeroLeftExtendablePath B.substitution e.target path ∧
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
        exactSubtile B e.target := by
  have hroot := zeroPrefixLoopCandidate_some_zero_eq_root hloop
  exact momentEdge_mem_exactSubtile_of_zeroPrefixLoopCandidate B root hloop e
    (hsource.trans hroot.symm)

theorem momentEdge_mem_exactQ_of_lengthSpectrum
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    {b : Fin ((S.at o l).alphabetLength p)}
    (W : ∀ path, ZeroPrefixLengthSpectrum B.substitution b path)
    {n : ℕ} (e : MomentEdge (S.at o l) p n)
    (htarget : e.target = b) :
    ∃ path,
      MTZeroLeftExtendablePath B.substitution b path ∧
      mtPathLatticeAddress B.substitution path ∈ exactQ B.substitution b := by
  obtain ⟨path, hlen, hvalid, hend, hstart⟩ :=
    momentEdge_has_valid_prefixSuffixPath B e
  have hend' : PrefixSuffixPathEndsAt b path := by
    simpa [htarget] using hend
  have hz := (W path).toMTZeroLeftExtendablePath hvalid hend'
  exact ⟨path, hz, mem_exactQ_of_zeroLeftExtendablePath
    B.substitution b path hz⟩

theorem momentEdge_mem_exactSubtile_of_lengthSpectrum
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    {b : Fin ((S.at o l).alphabetLength p)}
    (W : ∀ path, ZeroPrefixLengthSpectrum B.substitution b path)
    {n : ℕ} (e : MomentEdge (S.at o l) p n)
    (htarget : e.target = b) :
    ∃ path,
      MTZeroLeftExtendablePath B.substitution b path ∧
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
        exactSubtile B b := by
  obtain ⟨path, hz, hq⟩ :=
    momentEdge_mem_exactQ_of_lengthSpectrum B W e htarget
  refine ⟨path, hz, ?_⟩
  have himg : ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight b :=
    ⟨mtPathLatticeAddress B.substitution path, hq, rfl⟩
  unfold exactSubtile
  rw [({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_eq_mtDiagonalClosure_exactImage
    B.perron B.alphabetTable B.weight b]
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).subset_mtDiagonalClosure B.perron
    (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight b) himg

theorem normalizedOccurrencePath_mem_exactSubtile_of_lengthSpectrum
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L)
    {root b : Fin ((S.at o l).alphabetLength p)}
    {q : ExactScalarState (S.basis o l p)}
    {path : List (PrefixSuffixStep (Fin ((S.at o l).alphabetLength p)))}
    (hsome : B.normalizedOccurrencePathAt root q = some path)
    (hend : PrefixSuffixPathEndsAt b path)
    (W : ZeroPrefixLengthSpectrum B.substitution b path) :
    ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
      exactSubtile B b := by
  have hcert := B.normalizedOccurrencePathAt_some_certificate root q hsome
  have hz := W.toMTZeroLeftExtendablePath hcert.1 hend
  have hq : mtPathLatticeAddress B.substitution path ∈
      exactQ B.substitution b :=
    mem_exactQ_of_zeroLeftExtendablePath B.substitution b path hz
  have himg : ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQPoint B.perron B.alphabetTable B.weight
        (mtPathLatticeAddress B.substitution path) ∈
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight b :=
    ⟨mtPathLatticeAddress B.substitution path, hq, rfl⟩
  unfold exactSubtile
  rw [({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_eq_mtDiagonalClosure_exactImage
    B.perron B.alphabetTable B.weight b]
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).subset_mtDiagonalClosure B.perron
    (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight b) himg

theorem exactSubtile_completedRHS
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (b : Fin ((S.at o l).alphabetLength p)) :
    exactSubtile B b =
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQCompletedRHS B.places_valid B.perron
        B.alphabetTable B.weight b := by
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_eq_completedRHS B.places_valid B.perron
    B.alphabetTable B.weight B.weight_valid b

theorem exactImage_graphEquation
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (b : Fin ((S.at o l).alphabetLength p)) :
    ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight b =
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImageRHS B.places_valid B.perron
        B.alphabetTable B.weight b := by
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage_eq_rhs B.places_valid B.perron
    B.alphabetTable B.weight B.weight_valid b

theorem exactImage_eq_completedQRealization_image
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (b : Fin ((S.at o l).alphabetLength p)) :
    ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQExactImage B.perron B.alphabetTable B.weight b =
      B.completedQRealization.point '' exactQ B.substitution b := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem exactSubtile_eq_completedQRealization_closure
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (b : Fin ((S.at o l).alphabetLength p)) :
    exactSubtile B b =
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtDiagonalClosure B.perron
        (B.completedQRealization.point '' exactQ B.substitution b) := by
  unfold exactSubtile
  rw [({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_eq_mtDiagonalClosure_exactImage
    B.perron B.alphabetTable B.weight b]
  rw [exactImage_eq_completedQRealization_image B b]

theorem exactSubtile_graphEquation
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (b : Fin ((S.at o l).alphabetLength p)) :
    exactSubtile B b =
      ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQCompletedBranchRHS B.places_valid B.perron
        B.alphabetTable B.weight b := by
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_eq_completedBranchRHS B.places_valid B.perron
    B.alphabetTable B.weight B.weight_valid b

theorem exactSubtile_closed
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (B : ConstructorSemanticCertificate S o l p L) (b : Fin ((S.at o l).alphabetLength p)) :
    ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).MTClosed B.perron (({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile B.perron
      B.alphabetTable B.weight b) := by
  exact ({ ring := B.ring, places := B.places } : DisplayedFiniteAdelicCompletionFamily).mtQSubtile_mtClosed B.perron B.alphabetTable B.weight b

noncomputable def promotedMTRepresentation
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    ProperExactQAffineRealization C.substitution C.alphabetTable
      (C.mtData.stable.Space × L) :=
  C.mtRepresentation

theorem promotedStrongCoincidence
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence C.substitution :=
  C.strongCoincidence

theorem promotedGapRankDescentCoverage
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      C.dual C.lowerFaces
        (exactGammaStates F.ring C.substitution C.alphabetTable C.weight
          C.perron C.expanding) :=
  C.gammaGapRankDescentCoverage

theorem promotedGammaAddress
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F)
    {q : QCoordinateState F.ring.rank × B}
    (hq : q ∈ exactGammaStates F.ring C.substitution C.alphabetTable C.weight
      C.perron C.expanding) :
    ∃ n : ℕ, q ∈ C.dual^[n] C.lowerFaces :=
  C.gammaAddress hq

def promotedMTSubtile
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) (b : B) :
    Set (C.mtData.stable.Space × L) :=
  C.mtSubtile b

theorem promotedMTSubtile_compact
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) (b : B) :
    IsCompact (promotedMTSubtile C b) := by
  exact C.mtSubtile_compact b

theorem promotedMTGIFS
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) (b : B) :
    promotedMTSubtile C b = C.mtRepresentation.completedRHS b := by
  exact C.mtGIFS b

theorem promotedMTBranch
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F)
    (e : PrefixSuffixStep B)
    (he : e ∈ C.alphabetTable.steps C.substitution) :
    C.mtRepresentation.exact.affine e '' promotedMTSubtile C e.parent ⊆
      promotedMTSubtile C e.letter := by
  exact C.mtBranch e he

theorem promotedFamilyAdelicValid
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    F.AdelicValid :=
  C.family_adelicValid

theorem promotedFamilyStrictBetaContractive
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    (∀ i : Fin F.places.length, (F.affineTowerAt i).StrictBetaContractive) :=
  C.family_strictContractive

theorem promotedSeparatingPlace
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    0 < F.places.length → F.HasSeparatingPlace :=
  C.separatingPlace

theorem promotedCompletedLocalSeparation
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
      latticePowerBasisVector F.ring.rank C.alphabetTable C.weight y :=
  C.completedLocalSeparation hplaces hlocal

theorem promotedFinalConclusions
    {B : Type*} [Fintype B] [DecidableEq B]
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    {F : DisplayedFiniteAdelicCompletionFamily}
    (C : AdelicBargeKwapiszConclusionCertificate B L F) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence C.substitution ∧
      Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
        C.dual C.lowerFaces
          (exactGammaStates F.ring C.substitution C.alphabetTable C.weight
            C.perron C.expanding) ∧
      (∀ b : B, IsCompact (promotedMTSubtile C b)) ∧
      ∀ b : B, promotedMTSubtile C b = C.mtRepresentation.completedRHS b := by
  simpa [promotedMTSubtile] using C.finalConclusions

end
end Foundations.Substitutions.Semantics
