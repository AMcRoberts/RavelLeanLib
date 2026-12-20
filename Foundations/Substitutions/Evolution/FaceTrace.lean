import Foundations.Substitutions.Evolution.FaceOracle

namespace Foundations.Substitutions.Evolution.FaceOracle
variable {n : Nat}

/-- Columns of M₀ ... M_{t-1} before the t-th substitution. -/
def traceLevels (P : Program n) : List (Rule n) → List ((Fin n → Vec n) × Rule n)
  | [] => []
  | s::ss => (P.col,s)::traceLevels (extend P s) ss

abbrev TracePoint (n : Nat) := Fin n × Vec n

/-- Replay the occurrence path from its query toward the seed. -/
def retreat (q : TracePoint n) (col : Fin n → Vec n) (s : Rule n)
    (k : Nat) : Option (TracePoint n) := do
  let i ← (s q.1)[k]?
  let delta := width col ((s q.1).take k)
  return (i,(cache (minus q.2 delta)).get)

def backwards (q : TracePoint n) :
    List ((Fin n → Vec n) × Rule n) → List Nat → Option (List (TracePoint n))
  | [], [] => some [q]
  | (col,s)::ls, k::ks => do
      let p ← retreat q col s k
      let rest ← backwards p ls ks
      return q::rest
  | _, _ => none

theorem retreat_displacement {q p : TracePoint n} {col : Fin n → Vec n}
    {s : Rule n} {k : Nat} (h : retreat q col s k = some p) :
    (s q.1)[k]? = some p.1 ∧
    ∀ i, p.2 i + width col ((s q.1).take k) i = q.2 i := by
  unfold retreat at h
  cases e : (s q.1)[k]? with
  | none => simp [e] at h
  | some a =>
    simp [e] at h
    subst p
    refine ⟨rfl, fun i => ?_⟩
    simp [cache,Vector.get,minus]
    <;> exact Int.sub_add_cancel _ _

end Foundations.Substitutions.Evolution.FaceOracle
