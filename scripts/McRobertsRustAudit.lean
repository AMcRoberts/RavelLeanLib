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

/-! Dan Rust's S-adic extension: Theorems A and B for every compatible family, at its canonical
geometric context, with no premise. -/

open PisotSpec.SadicCommonMatrix in
example {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d) (σ : ℕ → F.ι) :
    (canonicalCtx F).volumeA σ = 1 := sadic_volume_eq_one F σ

#print axioms PisotSpec.LatticeNoTrap.no_pair_family
#print axioms PisotSpec.SadicCommonMatrix.canonicalCtx
#print axioms PisotSpec.SadicCommonMatrix.sadic_noTrap
#print axioms PisotSpec.SadicCommonMatrix.sadic_volume_eq_one
#print axioms PisotSpec.SadicCommonMatrix.sadic_is_tiling
#print axioms PisotSpec.SadicCommonMatrix.sadic_subtile_measure
#print axioms PisotSpec.SadicCommonMatrix.sadic_subtiles_measure_disjoint
#print axioms PisotSpec.SadicCommonMatrix.sadic_fundamental_domain
#print axioms PisotSpec.SadicCommonMatrix.sadic_dynamics
