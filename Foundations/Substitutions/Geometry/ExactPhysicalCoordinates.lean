import Foundations.Substitutions.Geometry.HistoryPhysicalRealization
import Foundations.Substitutions.ComponentActions.HistorySummary

/-! Executable physical endpoint data in exact rational power-basis
coordinates. Real-valued interpretation is used only in correctness proofs.
No root approximation or noncomputable choice occurs in the producer. -/
namespace Foundations.Substitutions.Geometry.ExactPhysicalCoordinates
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.Substitutions.Geometry.HistoryPhysicalRealization
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.WordSubstitution

abbrev Coordinates (rank : ℕ) := Vector ℚ rank

def coordinateFunction {rank : ℕ} (v : Coordinates rank) : Fin rank → ℚ :=
  fun i => v.get i

def add {rank : ℕ} (x y : Coordinates rank) : Coordinates rank :=
  Vector.ofFn (fun i => x.get i+y.get i)

def sub {rank : ℕ} (x y : Coordinates rank) : Coordinates rank :=
  Vector.ofFn (fun i => x.get i-y.get i)

theorem coordinateFunction_add {rank : ℕ} (x y : Coordinates rank) :
    coordinateFunction (add x y) = coordinateFunction x+coordinateFunction y := by
  funext i
  simp [coordinateFunction,add,Vector.get,Fin.cast]

theorem coordinateFunction_sub {rank : ℕ} (x y : Coordinates rank) :
    coordinateFunction (sub x y) = coordinateFunction x-coordinateFunction y := by
  funext i
  simp [coordinateFunction,sub,Vector.get,Fin.cast]

variable {A : Type*} {rank : ℕ}

def forward (weights : A → Coordinates rank) (label : ℤ → A) : ℕ → Coordinates rank
  | 0 => Vector.replicate rank 0
  | n+1 => add (forward weights label n) (weights (label (n : ℤ)))

def backward (weights : A → Coordinates rank) (label : ℤ → A) : ℕ → Coordinates rank
  | 0 => Vector.replicate rank 0
  | n+1 => add (backward weights label n) (weights (label (-((n : ℤ)+1))))

def endpoint (weights : A → Coordinates rank) (label : ℤ → A) (origin : Coordinates rank) :
    ℤ → Coordinates rank
  | .ofNat n => add origin (forward weights label n)
  | .negSucc n => sub origin (backward weights label (n+1))

theorem forward_interpretation (weights : A → Coordinates rank) (label : ℤ → A)
    (evaluate : (Fin rank → ℚ) →+ ℝ) (n : ℕ) :
    evaluate (coordinateFunction (forward weights label n)) =
      forwardMass (fun a => evaluate (coordinateFunction (weights a))) label n := by
  induction n with
  | zero =>
      simp only [forward,forwardMass]
      have zero : coordinateFunction (Vector.replicate rank (0 : ℚ)) = 0 := by
        funext i; simp [coordinateFunction,Vector.get]
      rw [zero,map_zero]
  | succ n ih => rw [forward,coordinateFunction_add,map_add,forwardMass,ih]

theorem backward_interpretation (weights : A → Coordinates rank) (label : ℤ → A)
    (evaluate : (Fin rank → ℚ) →+ ℝ) (n : ℕ) :
    evaluate (coordinateFunction (backward weights label n)) =
      backwardMass (fun a => evaluate (coordinateFunction (weights a))) label n := by
  induction n with
  | zero =>
      simp only [backward,backwardMass]
      have zero : coordinateFunction (Vector.replicate rank (0 : ℚ)) = 0 := by
        funext i; simp [coordinateFunction,Vector.get]
      rw [zero,map_zero]
  | succ n ih => rw [backward,coordinateFunction_add,map_add,backwardMass,ih]

/-- The exact coordinate producer agrees with the semantic endpoint at every
signed tile index. Interpretation never enters the executable definition. -/
theorem endpoint_interpretation (weights : A → Coordinates rank) (label : ℤ → A)
    (origin : Coordinates rank) (evaluate : (Fin rank → ℚ) →+ ℝ) (i : ℤ) :
    evaluate (coordinateFunction (endpoint weights label origin i)) =
      PhysicalWordRealization.endpoint
        (fun a => evaluate (coordinateFunction (weights a))) label
        (evaluate (coordinateFunction origin)) i := by
  cases i with
  | ofNat n =>
    rw [endpoint,coordinateFunction_add,map_add,forward_interpretation]
    rfl
  | negSucc n =>
    rw [endpoint,coordinateFunction_sub,map_sub,backward_interpretation]
    rfl

/-- Exact coefficient identity for every tile interval, independently of
the chosen real embedding. This is a proof, not a numerical comparison. -/
theorem endpoint_step_exact [Fintype A] [DecidableEq A]
    (weights : A → Coordinates rank) (label : ℤ → A)
    (origin : Coordinates rank) (i : ℤ) :
    coordinateFunction (endpoint weights label origin (i+1)) =
      coordinateFunction (endpoint weights label origin i) +
        coordinateFunction (weights (label i)) := by
  funext j
  let projection : (Fin rank → ℚ) →+ ℝ :=
    { toFun := fun v => (v j : ℝ)
      map_zero' := by simp
      map_add' := by intro x y; simp }
  have step := PhysicalWordRealization.endpoint_step
    (fun a => projection (coordinateFunction (weights a))) label
    (projection (coordinateFunction origin)) i
  rw [← endpoint_interpretation weights label origin projection (i+1),
    ← endpoint_interpretation weights label origin projection i] at step
  change (coordinateFunction (endpoint weights label origin (i+1)) j : ℝ) =
    (coordinateFunction (endpoint weights label origin i) j : ℝ) +
      (coordinateFunction (weights (label i)) j : ℝ) at step
  exact_mod_cast step

/-- Exact coordinate translation is coefficient addition at every endpoint. -/
theorem endpoint_translation_exact (weights : A → Coordinates rank) (label : ℤ → A)
    (origin offset : Coordinates rank) (i : ℤ) :
    coordinateFunction (endpoint weights label (add origin offset) i) =
      coordinateFunction (endpoint weights label origin i) + coordinateFunction offset := by
  cases i <;> simp only [endpoint,coordinateFunction_add,coordinateFunction_sub] <;> abel

structure TileRecord (A : Type*) (rank : ℕ) where
  index : ℤ
  label : A
  left : Coordinates rank
  right : Coordinates rank
  deriving Repr

/-- Finite, exact tile artifacts. The integer interval is an explicit output
request; it is not a constraint on the semantic source's coverage. -/
def tilesBetween (weights : A → Coordinates rank) (label : ℤ → A)
    (origin : Coordinates rank) (start : ℤ) (count : ℕ) : List (TileRecord A rank) :=
  (List.range count).map (fun j : ℕ =>
    let i := start+(j : ℤ)
    ⟨i,label i,endpoint weights label origin i,endpoint weights label origin (i+1)⟩)

def tilesFromHistory {σ : Substitution A} (H : CofinalHistory σ)
    (weights : A → Coordinates rank) (origin : Coordinates rank) (start : ℤ) (count : ℕ) :
    List (TileRecord A rank) := tilesBetween weights H.label origin start count

theorem history_endpoint_agrees [Fintype A] [DecidableEq A] {σ : Substitution A}
    (H : CofinalHistory σ) (weights : A → Coordinates rank) (origin : Coordinates rank)
    (evaluate : (Fin rank → ℚ) →+ ℝ)
    (positive : ∀ a, 0 < evaluate (coordinateFunction (weights a))) (i : ℤ) :
    evaluate (coordinateFunction (endpoint weights H.label origin i)) =
      (realizeHistory H (fun a => evaluate (coordinateFunction (weights a))) positive
        (evaluate (coordinateFunction origin))).endpoint i :=
  endpoint_interpretation weights H.label origin evaluate i

#print axioms endpoint_interpretation
#print axioms endpoint_step_exact
#print axioms endpoint_translation_exact
#print axioms history_endpoint_agrees
end Foundations.Substitutions.Geometry.ExactPhysicalCoordinates
