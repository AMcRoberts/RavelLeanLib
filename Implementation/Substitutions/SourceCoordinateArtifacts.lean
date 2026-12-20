import Implementation.Substitutions.SourceSolenoidCoordinates
import Foundations.Spectral.CompanionSolenoidFourier

/-! Finite exact description of all companion-solenoid frequency coordinates
and the row's tile lengths. This is not a substitute for the outstanding
measure-conjugacy to Parry configurations. Seeds here are candidate phases. -/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable

structure CoordinateAtlas where
  relation : List ℤ
  frequencyNumerators : List (List ℚ)
  frequencyDenominator : List ℚ
  inverseBetaMatrix : List (List ℚ)
  characterRefinementMatrix : List (List ℤ)
  tileLabelsAndLengths : List (ℕ × List ℤ)
  deriving Repr, DecidableEq

/-- For arbitrary level k and integer vector m, combine these numerator rows
with m, apply inverseBetaMatrix k times, and divide at beta by the denominator.
The basis characters evaluate at coordinate k of the chosen phase. -/
def coordinateAtlas (p : ParrySourceParam) : CoordinateAtlas :=
  let indices := List.finRange p.rel.length
  ⟨p.rel,indices.map (fun i => indices.map (rq p.rel i)),indices.map (derivq p.rel),
    indices.map (fun i => indices.map fun j => invβ p.rel (Pi.single j 1) i),
    indices.map (fun i => indices.map fun j => (companion p).transpose i j),exactTileLengths p⟩

theorem atlas_relation (p : ParrySourceParam) : (coordinateAtlas p).relation = p.rel := rfl
theorem atlas_tile_lengths (p : ParrySourceParam) :
    (coordinateAtlas p).tileLabelsAndLengths = exactTileLengths p := rfl

/-- Completeness is attached to the actual companion of this row, not a text
tag or an unrelated finite-dimensional diagonal representation. -/
theorem row_target_characters_complete (p : ParrySourceParam)
    (μ : MeasureTheory.Measure (PhaseSpace p)) [MeasureTheory.IsFiniteMeasure μ] [μ.WeaklyRegular] :
    (Submodule.span ℂ (Set.range (CompanionSolenoid.characterL2 (companion p) μ))).topologicalClosure = ⊤ :=
  CompanionSolenoid.span_charactersL2_dense _ _

def coordinateReport (rel : List ℤ) : Option CoordinateAtlas :=
  (ParrySourceParam.ofClassification rel 24).map coordinateAtlas

def requestedFrequencyReport (rel : List ℤ) (r : FrequencyRequest) : Option ExactFrequency :=
  (ParrySourceParam.ofClassification rel 24).map fun p => exactFrequency p r

def seedAngleReport (rel : List ℤ) (s : PhaseSeedCode) (r : FrequencyRequest) : Option ℚ :=
  (ParrySourceParam.ofClassification rel 24).map fun p => seedCharacterAngle p s r

-- #eval requestedFrequencyReport [1,1] ⟨0,[1,0]⟩
-- #eval requestedFrequencyReport [-1,3] ⟨1,[0,1]⟩
-- #eval requestedFrequencyReport [2,3] ⟨1,[1,0]⟩
-- #eval requestedFrequencyReport [3] ⟨2,[1]⟩
-- #eval coordinateReport [3]
-- #eval seedAngleReport [3] ⟨[1/7],[[1],[2]]⟩ ⟨2,[1]⟩
-- 
end Implementation.Substitutions.SourceCoordinates
