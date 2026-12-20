/- Ravel Project, various models
The normal core fixes the normal closure of the chosen ground field.
The scalar correction factors through the resulting finite group.
No solvability hypothesis is needed for this Galois-side calculation. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceDescent
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PlaceSystem

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj
noncomputable section

variable (F : Type) [Field F] [NumberField F]

abbrev baseSubgroup : Subgroup Galois := (intoClosure F).fieldRange.fixingSubgroup
abbrev core : Subgroup Galois := (baseSubgroup F).normalCore

theorem base_open : IsOpen (baseSubgroup F : Set Galois) := by
  have : FiniteDimensional ℚ (intoClosure F).fieldRange :=
    Module.Finite.equiv (intoClosure F).equivFieldRange.toLinearEquiv
  exact IntermediateField.fixingSubgroup_isOpen _

instance base_index : (baseSubgroup F).FiniteIndex := by
  have alg : Algebra.IsAlgebraic ℚ Closure := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure ℚ Closure := ⟨inferInstance,alg⟩
  have : IsGalois ℚ Closure := (isGalois_iff ..).mpr ⟨inferInstance,inferInstance⟩
  have : Finite (Galois ⧸ baseSubgroup F) :=
    Subgroup.quotient_finite_of_isOpen _ (base_open F)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem core_open : IsOpen (core F : Set Galois) := by
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    ((baseSubgroup F).normalCore_isClosed (Subgroup.isClosed_of_isOpen _ (base_open F)))

theorem fixes_field (g : Galois) (h : g ∈ core F) (x : F) :
    g (intoClosure F x) = intoClosure F x := by
  have hg : g ∈ baseSubgroup F := (baseSubgroup F).normalCore_le h
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ ⟨x,rfl⟩

theorem frob_over_base (v : Place F) : chosenFrob F v ∈ baseSubgroup F := by
  apply (baseSubgroup F).inv_mem_iff.mp
  rw [baseSubgroup,IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨x,rfl⟩
  exact (chosen_spec F v).1 x

variable {K : Type} [Field K] (θ : Galois →* K)

def finiteCharacter (triv : ∀ g ∈ core F, θ g = 1) :
    (Galois ⧸ core F) →* Kˣ :=
  QuotientGroup.lift _ θ.toHomUnits (by
    intro g hg
    exact Units.ext (triv g hg))

theorem finite_order (triv : ∀ g ∈ core F, θ g = 1) (g : Galois) :
    θ g ^ (core F).index = 1 := by
  rw [← map_pow]
  exact triv _ ((core F).pow_index_mem g)

theorem finite_continuous [TopologicalSpace K] (triv : ∀ g ∈ core F, θ g = 1) :
    Continuous θ := by
  have : DiscreteTopology (Galois ⧸ core F) := QuotientGroup.discreteTopology (core_open F)
  exact (continuous_of_discreteTopology
    (f := fun x => (finiteCharacter F θ triv x).val)).comp QuotientGroup.continuous_mk

variable {p : ℕ} [Fact p.Prime]
  (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (b : Module.Basis (Fin 4) ℤ_[p] (Integral A p))

theorem finite_descent (σ : Galois →* ZMat 4 p)
    (a : Fin 16 → core F)
    (full : (TraceComparison.gram (fun i => rationalSystem A b (a i))).det ≠ 0)
    (h : covers ((integralSystem A b).comp (core F).subtype) (σ.comp (core F).subtype))
    (S T : FourUnits p) (leftMult rightMult : Galois → ℚ_[p])
    (same : ∀ x ∈ core F, leftMult x = rightMult x)
    (left : ∀ g, (rationalSystem A b g)ᵀ * S.val * rationalSystem A b g = leftMult g • S.val)
    (right : ∀ g, (rationalize σ g)ᵀ * T.val * rationalize σ g = rightMult g • T.val) :
    ∃ (P : FourUnits p) (ξ : (Galois ⧸ core F) →* ℚ_[p]ˣ),
      (∀ g : Galois, (ξ (QuotientGroup.mk g)).val ^ (core F).index = 1) ∧
      (∀ g : Galois, rightMult g = (ξ (QuotientGroup.mk g)).val^2 * leftMult g) ∧
      (∀ g : Galois, (ξ (QuotientGroup.mk g)).val⁻¹ • Spin.based (rationalize σ) P g =
        rationalSystem A b g) ∧
      ∀ g : Galois, ((ξ (QuotientGroup.mk g)).val⁻¹ • rationalize σ g).charpoly =
        (rationalSystem A b g).charpoly := by
  obtain ⟨P,χ,triv,mult,eq⟩ := descend A b σ (core F) a full h S T leftMult rightMult same left right
  refine ⟨P,finiteCharacter F χ triv,finite_order F χ triv,mult,eq,?_⟩
  intro g
  rw [← eq g]
  change ((χ g)⁻¹ • rationalize σ g).charpoly = ((χ g)⁻¹ • ((↑P⁻¹ : Matrix (Fin 4) (Fin 4) ℚ_[p]) * rationalize σ g * P.val)).charpoly
  rw [← smul_mul_assoc,← mul_smul_comm,Matrix.coe_units_inv]
  exact (Matrix.charpoly_units_conj' P _).symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
