import Foundations.Substitutions.ComponentActions.PointedHistory

/-! Exact finite-history replay without expanding exponentially long words.
The ordered occurrence list remains the input; only the final word storage is
replaced by its full rational prefix vector and terminal letter. -/
namespace Foundations.Substitutions.ComponentActions.PointedHistory
open Foundations.Substitutions.Dynamics.ProperReturnProcess
variable {A : Type*} [Fintype A] [DecidableEq A]

structure PrefixState (A : Type*) where
  counts : Coord A
  label : A

def MarkedWord.prefixState (s : MarkedWord A) : PrefixState A := ⟨s.prefix,s.label⟩

/-- Exact finite-basis representation of the rational source vector. -/
def frozenCoord (v : Coord A) : Coord A := ∑ a : A, v a • basis a

theorem frozenCoord_eq (v : Coord A) : frozenCoord v = v :=
  (basis_decomposition v).symm

def runSummary (I : Input A) (state : PrefixState A) : List (Edge I) → Option (PrefixState A)
  | [] => some state
  | e :: es =>
      if state.label = e.source then
        runSummary I ⟨frozenCoord (act I state.counts + e.digit I),e.target I⟩ es
      else none

/-- The compressed computation is the exact prefix/letter projection of
every actual pointed-word history, at arbitrary finite depth. -/
theorem LegalHistory.runSummary_some (I : Input A) {s t : MarkedWord A}
    {es : List (Edge I)} (history : LegalHistory I s es t) :
    runSummary I s.prefixState es = some t.prefixState := by
  induction history with
  | nil s => rfl
  | @cons s i es t history ih =>
      simp only [runSummary, MarkedWord.prefixState, MarkedWord.edge]
      have next :
          (⟨frozenCoord (act I s.prefix + (s.edge I i).digit I), (s.edge I i).target I⟩ : PrefixState A) =
            (s.descend I i).prefixState := by
        rw [frozenCoord_eq, ← descend_prefix I s i]
        rfl
      change runSummary I _ es = _
      exact (congrArg (fun state => runSummary I state es) next).trans ih

theorem summary_covers_every_source_history (I : Input A) {a b : A}
    {es : List (Edge I)} (legal : Legal I a es b) :
    ∃ state, runSummary I ⟨0,a⟩ es = some state ∧
      state.label = b ∧ state.counts = value I es.reverse := by
  obtain ⟨t,history,label⟩ := reconstruct_every_source_history I legal (singleton a) rfl
  refine ⟨t.prefixState,history.runSummary_some I,label,?_⟩
  have prefixIdentity := history.prefix_formula I
  simpa only [MarkedWord.prefixState, MarkedWord.prefix, singleton, word_nil,
    iterate_zero_vector, add_zero] using prefixIdentity

/-- Independently evaluate the backward address formula with each rational
vector stored eagerly. Chronological histories must be reversed at the call. -/
def materializedValue (I : Input A) : List (Edge I) → Coord A
  | [] => 0
  | e :: es => frozenCoord (e.digit I + act I (materializedValue I es))

theorem materializedValue_eq (I : Input A) (es : List (Edge I)) :
    materializedValue I es = value I es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [materializedValue, frozenCoord_eq, value, ih]

/-- The runtime state stores coefficients as data, rather than as a partially
applied function that can reevaluate its ancestry at every coordinate access. -/
structure StoredPrefixState (n : ℕ) where
  counts : Vector ℚ n
  label : Fin n

def StoredPrefixState.toPrefixState {n : ℕ} (state : StoredPrefixState n) : PrefixState (Fin n) :=
  ⟨fun a => state.counts.get a,state.label⟩

def runStoredSummary {n : ℕ} (I : Input (Fin n)) (state : StoredPrefixState n) :
    List (Edge I) → Option (StoredPrefixState n)
  | [] => some state
  | e :: es =>
      if state.label = e.source then
        runStoredSummary I
          ⟨Vector.ofFn (fun a => act I (fun b => state.counts.get b) a + e.digit I a),e.target I⟩ es
      else none

theorem runStoredSummary_eq {n : ℕ} (I : Input (Fin n)) (state : StoredPrefixState n)
    (es : List (Edge I)) :
    (runStoredSummary I state es).map StoredPrefixState.toPrefixState =
      runSummary I state.toPrefixState es := by
  induction es generalizing state with
  | nil => rfl
  | cons e es ih =>
      simp only [runStoredSummary, runSummary, StoredPrefixState.toPrefixState]
      split
      · rename_i equal
        rw [ih]
        simp [equal, StoredPrefixState.toPrefixState, Vector.get, Fin.cast, frozenCoord_eq]
        rfl
      · rename_i distinct
        simp [distinct]

def storedValue {n : ℕ} (I : Input (Fin n)) : List (Edge I) → Vector ℚ n
  | [] => Vector.replicate n 0
  | e :: es =>
    let previous := storedValue I es
    Vector.ofFn (fun a => e.digit I a + act I (fun b => previous.get b) a)

theorem storedValue_eq {n : ℕ} (I : Input (Fin n)) (es : List (Edge I)) :
    (fun a => (storedValue I es).get a) = value I es := by
  induction es with
  | nil => funext a; simp [storedValue, value, Vector.get]
  | cons e es ih =>
      have unpack : (fun a => (storedValue I (e :: es)).get a) =
          e.digit I + act I (fun b => (storedValue I es).get b) := by
        funext a
        simp [storedValue, Vector.get, Fin.cast]
      rw [unpack, ih]
      rfl

#print axioms LegalHistory.runSummary_some
#print axioms summary_covers_every_source_history
#print axioms runStoredSummary_eq
#print axioms storedValue_eq
end Foundations.Substitutions.ComponentActions.PointedHistory
