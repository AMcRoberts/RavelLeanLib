import PisotProof

/-! The central project statement and the tiling-flow theorem, with their axioms. -/

open PisotSpec MeasureTheory Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.PhysicalWordRealization CompactOriginalPhysicalSource

example : ∀ (n : ℕ) (σ : Subst n), σ.IrredPisot → ¬ σ.HasRealTrap := Resolution.pisot_conjecture

example : NeverHalts := Resolution.neverHalts

example : NeverHalts ∧ LinearCarrierPrinciple ∧ PisotConjectureTrap ∧
    (NeverHalts ↔ LinearCarrierPrinciple) ∧
    (LinearCarrierPrinciple ↔ PisotConjectureTrap) := main_theorem

example {n : ℕ} {σ : Subst n} (hirr : σ.IrredPisot) (a : Fin n) :
    ∃ β : ℝ, ∃ ℓ : Fin n → ℝ, IsPisotPoly σ.mat.charpoly β ∧ σ.LengthVec β ℓ ∧
      (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
        ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
      ∀ (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
        (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ),
        PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) :=
  Resolution.irreduciblePisot_tiling_spectrum hirr a

#print axioms PisotSpec.Resolution.pisot_conjecture
#print axioms PisotSpec.Resolution.neverHalts
#print axioms PisotSpec.main_theorem
#print axioms PisotSpec.Resolution.irreduciblePisot_tiling_spectrum
