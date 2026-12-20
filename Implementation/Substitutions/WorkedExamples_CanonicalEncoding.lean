import Foundations.Substitutions.Geometry.UniformRoofOwner

/-! Exact canonical encoding regression: distinct integer marks normalize
identically, and a boundary at zero belongs to the tile beginning there. -/
namespace Implementation.Substitutions.CanonicalEncodingExamples
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry
open PhysicalWordRealization HistoryPhysicalRealization ExactPhysicalCoordinates

def rule : Substitution (Fin 1) := fun _ => [0,0,0]

def ancestors : History rule where
  ancestor _ := 0
  occurrence _ := ⟨0,0,[0],[0]⟩
  actual _ := rfl
  parent _ := rfl
  child _ := rfl

def seed : CofinalHistory rule := ancestors.cofinalOfInterior
  (fun _ => by simp [rule])
  (fun _ => by change ([0] : List (Fin 1)) ≠ []; decide)
  (fun _ => by change ([0] : List (Fin 1)) ≠ []; decide)

def word := legalWordOfHistory seed
def vector (q : ℚ) : Coordinates 1 := Vector.ofFn (fun _ => q)
def weights : Fin 1 → Coordinates 1 := fun _ => vector 1

def sign (v : Coordinates 1) : Ordering :=
  if 0 < v.get 0 then .gt else if v.get 0 < 0 then .lt else .eq

noncomputable def evaluate : (Fin 1 → ℚ) →+ ℝ where
  toFun v := (v 0 : ℝ)
  map_zero' := by simp
  map_add' v w := by simp

theorem signs_correct (v : Coordinates 1) :
    (sign v ≠ .gt ↔ evaluate (coordinateFunction v) ≤ 0) ∧
    (sign v = .gt ↔ 0 < evaluate (coordinateFunction v)) := by
  simp only [evaluate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,coordinateFunction,
    Rat.cast_nonpos,Rat.cast_pos]
  by_cases hp : 0 < v.get 0
  · simp [sign,hp]
  · have nonpos := le_of_not_gt hp
    by_cases hn : v.get 0 < 0 <;> simp [sign,hp,hn,nonpos]

def initial : ExactCanonicalEncoding.WordEncoding rule 1 := ⟨word,vector (-7/3)⟩
def shifted : ExactCanonicalEncoding.WordEncoding rule 1 := ⟨word.repoint 5,vector (8/3)⟩
def boundary : ExactCanonicalEncoding.WordEncoding rule 1 := ⟨word,vector (-2)⟩

def initialCanonical := UniformRoofOwner.normalizeWord initial.word (-7/3) 1
def shiftedCanonical := UniformRoofOwner.normalizeWord shifted.word (8/3) 1
def boundaryCanonical := UniformRoofOwner.normalizeWord boundary.word (-2) 1

#eval (initialCanonical.origin.toArray.toList,shiftedCanonical.origin.toArray.toList,
  boundaryCanonical.origin.toArray.toList)
#eval ([-3,-2,-1,0,1,2,3] : List ℤ).map (fun i =>
  (initialCanonical.word.label i,shiftedCanonical.word.label i))

example : initialCanonical.origin = shiftedCanonical.origin := by decide +kernel
example : boundaryCanonical.origin = vector 0 := by decide +kernel

#print axioms signs_correct
#print axioms ExactCanonicalEncoding.canonicalize_correct
end Implementation.Substitutions.CanonicalEncodingExamples
