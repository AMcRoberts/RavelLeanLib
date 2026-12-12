import Foundations.Substitutions.ParameterizedSubstitutionConstructor
import Foundations.Substitutions.ComponentActions.HistoryComponents

/-! Ordered constructor output. The legacy emission-law identifier remains
compatible, but new code uses `ParameterizedEmissionLaw`. Generator residuals,
additive prefix coordinates, and unreduced occurrence histories are separate. -/
namespace Foundations.Substitutions
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.ComponentActions.PointedHistory

abbrev ParameterizedEmissionLaw := SkewProductLaw

structure EmissionEvent (F : ParameterizedEmissionLaw) (p : F.Param) where
  source : Fin (F.alphabetLength p)
  offset : ℕ
  before : ExactScalarState (F.basis p)
  letter : Fin (F.alphabetLength p)
  after : ExactScalarState (F.basis p)

def emissionEventsAux (F : ParameterizedEmissionLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    ℕ → ℕ → ExactScalarState (F.basis p) → List (EmissionEvent F p)
  | 0, _, _ => []
  | n+1, offset, state =>
      let letter := F.emit p a offset state
      let next := F.advance p a offset state
      ⟨a,offset,state,letter,next⟩ :: emissionEventsAux F p a n (offset+1) next

def emissionEvents (F : ParameterizedEmissionLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) : List (EmissionEvent F p) :=
  emissionEventsAux F p a (F.blockLength p a) 0 (F.initial p a)

theorem emissionEventsAux_letters (F : ParameterizedEmissionLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    ∀ n offset state,
      (emissionEventsAux F p a n offset state).map EmissionEvent.letter =
        (emittedBlockAux F p a n offset state).1 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
      intro offset state
      simp only [emissionEventsAux, emittedBlockAux, List.map_cons]
      rw [ih]

theorem emissionEvents_letters (F : ParameterizedEmissionLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    (emissionEvents F p a).map EmissionEvent.letter = derivedSubstitution F p a :=
  emissionEventsAux_letters F p a _ _ _

structure HistoryAwareConstructorOutput (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l) where
  arithmetic : UniversalQConstructorOutput S o l p
  events : Fin (S.alphabetLength o l p) → List (EmissionEvent (S.at o l) p)
  events_eq : ∀ a, events a = emissionEvents (S.at o l) p a
  words : Substitution (Fin (S.alphabetLength o l p))
  words_eq : ∀ a, words a = (events a).map EmissionEvent.letter

def universalHistoryAwareConstructor (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l) :
    HistoryAwareConstructorOutput S o l p where
  arithmetic := universalSourceConstructor S o l p
  events := emissionEvents (S.at o l) p
  events_eq _ := rfl
  words a := (emissionEvents (S.at o l) p a).map EmissionEvent.letter
  words_eq _ := rfl

namespace HistoryAwareConstructorOutput
variable {S : ParametricSubstitutionSchema} {o : S.Outer}
  {l : S.LawParam o} {p : S.SourceParam o l}

theorem words_are_constructor_words (C : HistoryAwareConstructorOutput S o l p) :
    C.words = derivedSubstitution (S.at o l) p := by
  funext a
  exact (C.words_eq a).trans
    ((congrArg (List.map EmissionEvent.letter) (C.events_eq a)).trans
      (emissionEvents_letters (S.at o l) p a))

def input (C : HistoryAwareConstructorOutput S o l p) :
    Input (Fin (S.alphabetLength o l p)) := ⟨C.words⟩

def histories (C : HistoryAwareConstructorOutput S o l p) (depth : ℕ)
    (a : Fin (S.alphabetLength o l p)) : List (List (Edge C.input)) :=
  Foundations.Substitutions.Dynamics.ProperReturnProcess.histories C.input depth a

theorem every_emitted_history_replays (C : HistoryAwareConstructorOutput S o l p)
    (depth : ℕ) (a : Fin (S.alphabetLength o l p))
    (es : List (Edge C.input)) (present : es ∈ C.histories depth a) :
    es.length = depth ∧ ∃ t,
      run C.input (singleton a) es = some t ∧
      t.full = (substituteWord C.words)^[depth] [a] := by
  obtain ⟨hlen,b,hlegal⟩ := histories_sound C.input depth a es present
  obtain ⟨t,ht,_⟩ := reconstruct_every_source_history C.input hlegal (singleton a) rfl
  refine ⟨hlen,t,ht.run_some C.input,?_⟩
  have h := ht.full_word C.input
  simp only [ComponentActions.PointedHistory.singleton, MarkedWord.full,
    List.nil_append] at h ⊢
  exact h.trans (congrArg (fun k => (substituteWord C.words)^[k] [a]) hlen)

def orderedWords (C : HistoryAwareConstructorOutput S o l p) : List (List ℕ) :=
  (List.finRange (S.alphabetLength o l p)).map fun a => (C.words a).map Fin.val

def eventCoordinates (C : HistoryAwareConstructorOutput S o l p) :=
  (List.finRange (S.alphabetLength o l p)).map fun a =>
    (C.events a).map fun e =>
      (e.source.val,e.offset,e.letter.val,exactStateCoordinates e.before,exactStateCoordinates e.after)

def unreducedPrefixes (C : HistoryAwareConstructorOutput S o l p) :=
  (List.finRange (S.alphabetLength o l p)).map fun a =>
    (List.range ((C.words a).length+1)).map fun k =>
      (List.finRange (S.alphabetLength o l p)).map fun b =>
        (word ((C.words a).take k) b : ℚ)

/-- Additive digit observations of physical-word prefixes. This is distinct
from positional beta-address evaluation and from generator residual states. -/
def additivePrefixes (C : HistoryAwareConstructorOutput S o l p) :=
  (List.finRange (S.alphabetLength o l p)).map fun a =>
    (List.range ((C.words a).length+1)).map fun k =>
      exactStateCoordinates
        (((C.words a).take k).map ((S.at o l).normalizer p).digit).sum

def incidencePolynomial (C : HistoryAwareConstructorOutput S o l p) : Array ℚ :=
  Foundations.Spectral.qCharpoly (S.alphabetLength o l p)
    ((incidenceMatrix C.words).map (fun n : ℕ => (n : ℚ)))

def sourceIdentity (C : HistoryAwareConstructorOutput S o l p) :=
  ((S.basis o l p).rank,(S.basis o l p).relation,C.orderedWords,
    (List.finRange (S.alphabetLength o l p)).map fun a =>
      exactStateCoordinates (((S.at o l).normalizer p).digit a),C.eventCoordinates)

theorem incidence_is_same_source (C : HistoryAwareConstructorOutput S o l p) :
    incidenceMatrix C.words = incidenceMatrix (derivedSubstitution (S.at o l) p) := by
  rw [C.words_are_constructor_words]
  rfl

theorem incidencePolynomial_eq (C : HistoryAwareConstructorOutput S o l p) :
    C.incidencePolynomial = incidenceCharpoly (S.at o l) p := by
  unfold incidencePolynomial incidenceCharpoly incidenceMatrixQ
  rw [C.incidence_is_same_source]
  rfl

/-- Finite exact check against the full emitted operator, rather than a
selected factor. No search budget occurs in this correspondence. -/
def fullRelationCheck (C : HistoryAwareConstructorOutput S o l p) : Bool :=
  decide ((S.basis o l p).rank = S.alphabetLength o l p) &&
    (List.range (S.alphabetLength o l p)).all (fun i =>
      decide ((((S.basis o l p).relation.getD i 0 : ℤ) : ℚ) =
        C.incidencePolynomial.getD i 0))

theorem fullRelationCheck_iff (C : HistoryAwareConstructorOutput S o l p) :
    C.fullRelationCheck = true ↔ S.basisCoupling o l p := by
  simp only [fullRelationCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, C.incidencePolynomial_eq,
    ParametricSubstitutionSchema.basisCoupling]

end HistoryAwareConstructorOutput
end Foundations.Substitutions
