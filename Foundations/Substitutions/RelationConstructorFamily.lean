import Foundations.Substitutions.ConstructorHistories
import Foundations.Substitutions.ComponentActions.OrderedWindowAlignment
import Foundations.RelationPolynomialFacts

/-! A relation determines a family, not canonical words. The two choices are
the full incidence matrix and the order of letters in each image. Their exact
finite checks preserve the complete characteristic polynomial. -/
namespace Foundations.Substitutions
open Foundations.WordSubstitution Foundations.RootIsolation
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.ComponentActions.PointedHistory
open Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable

def chosenMatrixQ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    Matrix (Fin n) (Fin n) ℚ := M.map (fun k : ℕ => (k : ℚ))

def relationMatrixCheck (rel : List ℤ)
    (M : Matrix (Fin rel.length) (Fin rel.length) ℕ) : Bool :=
  decide (0 < rel.length) && (List.range rel.length).all (fun i =>
    decide ((qCharpoly rel.length (chosenMatrixQ M)).getD i 0 =
      -((rel.getD i 0 : ℤ) : ℚ)))

theorem relation_low_coefficient (rel : List ℤ) (i : ℕ) (hi : i < rel.length) :
    (quotientRelationPolynomial rel).toPolynomial.coeff i = -((rel.getD i 0 : ℤ) : ℚ) := by
  induction rel generalizing i with
  | nil => simp at hi
  | cons c rel ih =>
    cases i with
    | zero => simpa using quotientRelationPolynomial_coeff_zero_cons c rel
    | succ i =>
      have h := ih i (by simpa using hi)
      rw [quotientRelationPolynomial_cons, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
      simp only [Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, sub_zero]
      simpa using h

theorem relationMatrixCheck_charpoly (rel : List ℤ)
    (M : Matrix (Fin rel.length) (Fin rel.length) ℕ)
    (checked : relationMatrixCheck rel M = true) :
    (chosenMatrixQ M).charpoly = (quotientRelationPolynomial rel).toPolynomial := by
  have checks : 0 < rel.length ∧ ∀ i < rel.length,
      (qCharpoly rel.length (chosenMatrixQ M)).getD i 0 = -((rel.getD i 0 : ℤ) : ℚ) := by
    simpa only [relationMatrixCheck, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range] using checked
  have degree : (chosenMatrixQ M).charpoly.natDegree = rel.length := by simp
  apply Polynomial.ext
  intro i
  rcases lt_trichotomy i rel.length with low | top | high
  · rw [← qCharpoly_getD_eq_charpoly_coeff _ _ checks.1 i low.le,
      checks.2 i low, relation_low_coefficient rel i low]
  · subst i
    have left := (Matrix.charpoly_monic (chosenMatrixQ M)).coeff_natDegree
    have right := (quotientRelationPolynomial_monic rel).coeff_natDegree
    rw [degree] at left
    rw [quotientRelationPolynomial_natDegree] at right
    exact left.trans right.symm
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [degree] using high),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simpa [quotientRelationPolynomial_natDegree] using high)]

structure FullRelationMatrixChoice (rel : List ℤ) where
  matrix : Matrix (Fin rel.length) (Fin rel.length) ℕ
  checked : relationMatrixCheck rel matrix = true

structure WordOrderChoice {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) where
  images : Substitution (Fin n)
  counts : ∀ a b, (images b).count a = M a b

/-- The specialized source retains its actual matrix and ordered words. -/
structure ChosenRelationSource (rel : List ℤ) where
  incidence : FullRelationMatrixChoice rel
  order : WordOrderChoice incidence.matrix

namespace ChosenRelationSource
variable {rel : List ℤ}

def input (C : ChosenRelationSource rel) : Input (Fin rel.length) := ⟨C.order.images⟩

def ring (_C : ChosenRelationSource rel) : ExactPowerBasisRing :=
  ⟨rel.length,rel.map Neg.neg⟩

def words (C : ChosenRelationSource rel) : List (List ℕ) :=
  (List.finRange rel.length).map (fun a => (C.order.images a).map Fin.val)

def histories (C : ChosenRelationSource rel) (depth : ℕ) (a : Fin rel.length) :=
  Foundations.Substitutions.Dynamics.ProperReturnProcess.histories C.input depth a

theorem incidence_eq_choice (C : ChosenRelationSource rel) :
    incidenceMatrix C.order.images = C.incidence.matrix := by
  funext a b
  exact C.order.counts a b

theorem full_charpoly (C : ChosenRelationSource rel) :
    (ComponentActions.sourceOperator C.input).charpoly =
      (quotientRelationPolynomial rel).toPolynomial := by
  rw [ComponentActions.sourceOperator_charpoly]
  change (chosenMatrixQ (incidenceMatrix C.order.images)).charpoly = _
  rw [C.incidence_eq_choice]
  exact relationMatrixCheck_charpoly rel C.incidence.matrix C.incidence.checked

theorem irreducible_operator (C : ChosenRelationSource rel)
    (law : Irreducible (quotientRelationPolynomial rel).toPolynomial) :
    Irreducible (ComponentActions.sourceOperator C.input).charpoly := by
  rw [C.full_charpoly]
  exact law

theorem observation_injective (C : ChosenRelationSource rel)
    (weights : Fin rel.length → QCoordinateState rel.length)
    (nonzero : ComponentActions.sourceObservation C.input weights ≠ 0)
    (compatible : LetterIntertwines C.input C.ring weights)
    (law : Irreducible (quotientRelationPolynomial rel).toPolynomial) :
    Function.Injective (coordinateMap C.input weights) :=
  ComponentActions.sourceObservation_injective C.input C.ring weights nonzero
    compatible (C.irreducible_operator law)

theorem every_history_replays (C : ChosenRelationSource rel)
    (depth : ℕ) (a : Fin rel.length) (es : List (Edge C.input))
    (present : es ∈ C.histories depth a) :
    es.length = depth ∧ ∃ t, run C.input (singleton a) es = some t ∧
      t.full = (substituteWord C.order.images)^[depth] [a] := by
  obtain ⟨hlen,b,legal⟩ := histories_sound C.input depth a es present
  obtain ⟨t,history,_⟩ := reconstruct_every_source_history C.input legal (singleton a) rfl
  refine ⟨hlen,t,history.run_some C.input,?_⟩
  have expanded := history.full_word C.input
  simp only [ComponentActions.PointedHistory.singleton, MarkedWord.full,
    List.nil_append] at expanded ⊢
  exact expanded.trans (congrArg (fun n => (substituteWord C.order.images)^[n] [a]) hlen)
end ChosenRelationSource

/-- F2: all admissible matrix and word-order choices for the given relation. -/
abbrev RelationConstructorFamily (rel : List ℤ) :=
  (matrix : FullRelationMatrixChoice rel) → WordOrderChoice matrix.matrix → ChosenRelationSource rel

/-- F1: return the specialization function without selecting canonical words. -/
def constructRelationFamily (rel : List ℤ) : RelationConstructorFamily rel :=
  fun matrix order => ⟨matrix,order⟩

def wordOrderCheck {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (images : Substitution (Fin n)) : Bool :=
  (List.finRange n).all (fun a => (List.finRange n).all
    (fun b => decide ((images b).count a = M a b)))

theorem wordOrderCheck_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (images : Substitution (Fin n)) :
    wordOrderCheck M images = true ↔ ∀ a b, (images b).count a = M a b := by
  simp only [wordOrderCheck, List.all_eq_true, List.mem_finRange,
    forall_true_left, decide_eq_true_eq]

/-- Validate raw choices and construct their actual source. Both checks are
finite exact computations. Valid choices do not require a search budget. -/
def tryConstructRelationSource (rel : List ℤ)
    (M : Matrix (Fin rel.length) (Fin rel.length) ℕ)
    (images : Substitution (Fin rel.length)) : Option (ChosenRelationSource rel) :=
  if polynomial : relationMatrixCheck rel M = true then
    if counts : wordOrderCheck M images = true then
      some (constructRelationFamily rel ⟨M,polynomial⟩
        ⟨images,(wordOrderCheck_iff M images).mp counts⟩)
    else none
  else none

theorem tryConstructRelationSource_complete (rel : List ℤ)
    (matrix : FullRelationMatrixChoice rel) (order : WordOrderChoice matrix.matrix) :
    tryConstructRelationSource rel matrix.matrix order.images =
      some (constructRelationFamily rel matrix order) := by
  simp only [tryConstructRelationSource, dif_pos matrix.checked,
    dif_pos ((wordOrderCheck_iff matrix.matrix order.images).mpr order.counts)]

#print axioms ChosenRelationSource.full_charpoly
#print axioms ChosenRelationSource.every_history_replays
end Foundations.Substitutions
