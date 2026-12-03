import Foundations.FiniteAdelicCarrier.ReturnCarrier

/-! Executable selection of an actual serialized row by exact coordinates
and label. Existence guarantees lookup success; it never selects the row. -/
namespace Foundations.FiniteAdelicCarrier.Executable
variable {B Phase Contact : Type*} [DecidableEq B] {R : ExactPowerBasisRing}

def coordinateRowMatches (label : ExactReturnCarrierState Phase Contact R → B)
    (q : QCoordinateState R.rank × B) (s : ExactReturnCarrierState Phase Contact R) : Bool :=
  decide (q.2 = label s) && (List.finRange R.rank).all (fun i => decide (q.1 i = s.qDefect i))

theorem coordinateRowMatches_iff (label : ExactReturnCarrierState Phase Contact R → B)
    (q : QCoordinateState R.rank × B) (s : ExactReturnCarrierState Phase Contact R) :
    coordinateRowMatches label q s = true ↔ q = (s.qDefect,label s) := by
  simp only [coordinateRowMatches,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨labels,coordinates⟩
    exact Prod.ext (funext (fun i => coordinates i (by simp))) labels
  · intro same
    rw [same]
    exact ⟨rfl,fun _ _ => by simp⟩

def findCoordinateRow (label : ExactReturnCarrierState Phase Contact R → B)
    (rows : List (ExactReturnCarrierState Phase Contact R)) (q : QCoordinateState R.rank × B) :
    Option (ExactReturnCarrierState Phase Contact R) := rows.find? (coordinateRowMatches label q)

theorem findCoordinateRow_covered (label : ExactReturnCarrierState Phase Contact R → B)
    (rows : List (ExactReturnCarrierState Phase Contact R)) (q : QCoordinateState R.rank × B)
    (covered : ∃ s, s ∈ rows ∧ q = (s.qDefect,label s)) :
    (findCoordinateRow label rows q).isSome := by
  obtain ⟨s,present,same⟩ := covered
  exact List.find?_isSome.mpr ⟨s,present,(coordinateRowMatches_iff label q s).mpr same⟩

def coordinateRow (label : ExactReturnCarrierState Phase Contact R → B)
    (rows : List (ExactReturnCarrierState Phase Contact R)) (q : QCoordinateState R.rank × B)
    (covered : ∃ s, s ∈ rows ∧ q = (s.qDefect,label s)) : ExactReturnCarrierState Phase Contact R :=
  (findCoordinateRow label rows q).get (findCoordinateRow_covered label rows q covered)

theorem coordinateRow_correct (label : ExactReturnCarrierState Phase Contact R → B)
    (rows : List (ExactReturnCarrierState Phase Contact R)) (q : QCoordinateState R.rank × B)
    (covered : ∃ s, s ∈ rows ∧ q = (s.qDefect,label s)) :
    coordinateRow label rows q covered ∈ rows ∧
      q = ((coordinateRow label rows q covered).qDefect,label (coordinateRow label rows q covered)) := by
  have found : findCoordinateRow label rows q = some (coordinateRow label rows q covered) :=
    (Option.some_get (findCoordinateRow_covered label rows q covered)).symm
  exact ⟨List.mem_of_find?_eq_some found,
    (coordinateRowMatches_iff label q _).mp (List.find?_some found)⟩

#print axioms coordinateRow_correct
end Foundations.FiniteAdelicCarrier.Executable
