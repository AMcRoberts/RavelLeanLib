import Mathlib
import Foundations.NaturalExtensionDynamics
import Foundations.Substitutions.Dynamics.FiniteStrand

namespace Foundations.Substitutions.Dynamics.CompatibleReturnHistory

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.LevelNaturality
open Foundations.FirstEntryCarrier
open MeasureTheory

variable {A : Type*} [Fintype A] [DecidableEq A]

structure ReturnHistory
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (σ : Substitution A) where
  channels : FirstEntryCarrier.MeasurableSystem Ω μ
  tower : ForwardLevelTower (incidenceMatrixInt σ)
  returnVector : ℕ → ℕ → StrandLattice A
  return_mem : ∀ channel level,
    returnVector channel level ∈ tower.carrier level
  level_natural : ∀ channel level,
    returnVector channel (level + 1) =
      (incidenceMatrixInt σ).mulVec (returnVector channel level)

def ReturnHistory.section
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : Substitution A}
    (R : ReturnHistory μ σ) (channel : ℕ) :
    CompatibleSection (incidenceMatrixInt σ) R.tower where
  value level := R.returnVector channel level
  mem level := R.return_mem channel level
  natural level := R.level_natural channel level

theorem ReturnHistory.level_naturality
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : Substitution A}
    (R : ReturnHistory μ σ)
    (channel level k : ℕ) :
    R.returnVector channel (level + k) =
      Foundations.LevelNaturality.advance (incidenceMatrixInt σ) k
        (R.returnVector channel level) :=
  (R.section channel).value_add level k

end Foundations.Substitutions.Dynamics.CompatibleReturnHistory
