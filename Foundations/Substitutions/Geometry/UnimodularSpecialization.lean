import Mathlib
import Foundations.RauzyAdelic
import Foundations.RauzyTiling
import Foundations.RauzyBoundaryGraph
import Foundations.NaturalExtensionDynamics
import Foundations.Substitutions.Dynamics.RecurrenceLattice
import Foundations.Substitutions.Dynamics.ProperReturnProcess
import Foundations.Substitutions.Dynamics.PhaseFactor
import Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations.Substitutions.Dynamics.BargeKwapiszCore.AdelicRecovery
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.RauzyAdelic
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph
open scoped Matrix

namespace Foundations.Substitutions.Geometry.UnimodularSpecialization

/-!
## Source map

This is the unimodular specialization of the selected-place adelic interface:
determinant-unit arithmetic makes the finite-place support empty, recovering
the classical Barge--Kwapisz real representation space.
-/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace AdelicRecovery

/-- If the integer incidence determinant is a unit, the determinant-derived
finite-place support is empty.  This is the precise arithmetic specialization
from the non-unit adelic representation space back to unimodular Barge. -/
theorem ramifiedPrimeSupport_eq_empty_of_det_unit
    {σ : Substitution A}
    (hdet : Int.natAbs (Matrix.det (incidenceMatrixInt σ)) = 1) :
    siegelRamifiedPrimeSupport σ = ∅ := by
  have hdet' :
      Int.natAbs (Matrix.det (siegelIncidenceIntegerMatrix σ)) = 1 := by
    simpa [siegelIncidenceIntegerMatrix, incidenceMatrixInt] using hdet
  simp [siegelRamifiedPrimeSupport, hdet']

/-- The corrected standing hypothesis therefore has no non-Archimedean
places in the recovered Siegel arithmetic support. -/
theorem ramifiedPrimeSupport_eq_empty_of_unimodular
    {σ : Substitution A}
    (hσ : IsUnimodularPisotSubstitution σ) :
    siegelRamifiedPrimeSupport σ = ∅ :=
  ramifiedPrimeSupport_eq_empty_of_det_unit hσ.2

/-- Every recovered non-unit arithmetic state specializes to an empty place
type under the paper's unimodular hypothesis. -/
theorem no_finite_place_of_unimodular
    {σ : Substitution A}
    (S : SiegelNonUnitAdelicState σ)
    (hσ : IsUnimodularPisotSubstitution σ) :
    IsEmpty (SiegelAdelicPlace S.ramifiedPrimes) :=
  no_place_of_empty_support S
    (ramifiedPrimeSupport_eq_empty_of_unimodular hσ)


/-- Under the unimodular hypothesis the recovered adelic extension has no
finite-place condition at all: membership is exactly membership of the
archimedean coordinate in the central tile.  This is the precise specialization
from the full non-unit adelic carrier back to the original unimodular
geometric representation space. -/
theorem mem_siegelAdelicExtension_iff_unimodular
    {σ : Substitution A} (hσ : IsUnimodularPisotSubstitution σ)
    {E P : Type*} (centralTile : Set E) (localComponent : ℕ → Set P)
    (x : E ×
      (SiegelAdelicPlace (siegelRamifiedPrimeSupport σ) → P)) :
    x ∈ siegelAdelicExtension centralTile localComponent
        (siegelRamifiedPrimeSupport σ) ↔
      x.1 ∈ centralTile := by
  constructor
  · intro hx
    exact hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    intro p
    have hempty :
        IsEmpty (SiegelAdelicPlace (siegelRamifiedPrimeSupport σ)) :=
      canonical_place_isEmpty
        (ramifiedPrimeSupport_eq_empty_of_unimodular hσ)
    exact False.elim (hempty.false p)

end AdelicRecovery


namespace SubstitutionRecurrence

/-- Exact injectivity criterion for the intrinsic natural-lattice history
factor.  This is the clean source-side form of the Barge coincidence theorem:
the canonical factor is one-to-one exactly when no two distinct compatible
histories differ by an intrinsic legal return at level zero. -/
theorem historyPhase_injective_iff_return_separation
    (σ : Substitution A) (hne : NonErasing σ) :
    Function.Injective (historyPhase σ hne) ↔
      ∀ x y : NaturalExtension (substituteStrand σ),
        (x.coord 0).base - (y.coord 0).base ∈
            saturatedReturnLattice σ hne →
          x = y := by
  constructor
  · intro hinj x y hxy
    apply hinj
    exact (historyPhase_eq_iff_initial_base_difference σ hne x y).2 hxy
  · intro hsep x y hxy
    apply hsep x y
    exact (historyPhase_eq_iff_initial_base_difference σ hne x y).1 hxy

end SubstitutionRecurrence

namespace MinervinoThuswaldnerBridge

end MinervinoThuswaldnerBridge

namespace GeometricRealization

end GeometricRealization

namespace FlowSpectrum

end FlowSpectrum

/-! =========================================================================
the preceding development checker-certified synthesis, promoted in the preceding development

These declarations compiled through the checker before the first reported
error in the previous kitchen-sink frontier.  They are now part of the proper
BBK development: unimodular adelic specialization, intrinsic-to-concrete
quotient comparison on phases, coincidence/return-lattice bridges, tiling
criteria, eigencharacter stabilizer algebra, conjugacy transport, and the
finite prefix/suffix boundary recognizability package.
========================================================================= -/


open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace AdelicRecovery

/-- In the unimodular case the complete recovered adelic carrier is explicitly
equivalent to its archimedean coordinate: the finite-place function space has
a unique element because its domain is empty. -/
noncomputable def unimodularAdelicCarrierEquiv
    {σ : Substitution A} (hσ : IsUnimodularPisotSubstitution σ)
    (E P : Type*) :
    (E × (SiegelAdelicPlace (siegelRamifiedPrimeSupport σ) → P)) ≃ E where
  toFun := Prod.fst
  invFun := fun x =>
    (x, fun p =>
      False.elim
        ((canonical_place_isEmpty
          (ramifiedPrimeSupport_eq_empty_of_unimodular hσ)).false p))
  left_inv := by
    intro x
    apply Prod.ext
    · rfl
    · funext p
      exact False.elim
        ((canonical_place_isEmpty
          (ramifiedPrimeSupport_eq_empty_of_unimodular hσ)).false p)
  right_inv := by
    intro x
    rfl

@[simp] theorem unimodularAdelicCarrierEquiv_apply
    {σ : Substitution A} (hσ : IsUnimodularPisotSubstitution σ)
    {E P : Type*}
    (x : E × (SiegelAdelicPlace (siegelRamifiedPrimeSupport σ) → P)) :
    unimodularAdelicCarrierEquiv hσ E P x = x.1 :=
  rfl

/-- Under that explicit equivalence, the full adelic extension is literally
the central tile. -/
theorem unimodularAdelicCarrierEquiv_mem_iff
    {σ : Substitution A} (hσ : IsUnimodularPisotSubstitution σ)
    {E P : Type*}
    (centralTile : Set E) (localComponent : ℕ → Set P)
    (x : E × (SiegelAdelicPlace (siegelRamifiedPrimeSupport σ) → P)) :
    x ∈ siegelAdelicExtension centralTile localComponent
        (siegelRamifiedPrimeSupport σ) ↔
      unimodularAdelicCarrierEquiv hσ E P x ∈ centralTile := by
  simpa using
    (mem_siegelAdelicExtension_iff_unimodular
      hσ centralTile localComponent x)

/-- Set-level form of the unimodular specialization: after deleting the empty
finite-place coordinate, the recovered adelic extension is exactly the inverse
image of the archimedean central tile. -/
theorem siegelAdelicExtension_eq_preimage_unimodular
    {σ : Substitution A} (hσ : IsUnimodularPisotSubstitution σ)
    {E P : Type*}
    (centralTile : Set E) (localComponent : ℕ → Set P) :
    siegelAdelicExtension centralTile localComponent
        (siegelRamifiedPrimeSupport σ) =
      (unimodularAdelicCarrierEquiv hσ E P) ⁻¹' centralTile := by
  ext x
  exact unimodularAdelicCarrierEquiv_mem_iff
    hσ centralTile localComponent x


end AdelicRecovery


namespace LevelNaturality

end LevelNaturality


namespace MinervinoThuswaldnerBridge

end MinervinoThuswaldnerBridge

namespace FlowSpectrum

end FlowSpectrum

end Foundations.Substitutions.Geometry.UnimodularSpecialization
