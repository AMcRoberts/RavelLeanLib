import Foundations.Substitutions.SpectralBridge.PisotMismatch
import Foundations.Substitutions.SpectralBridge.InvariantMeasure

/-! Pure point spectrum of irreducible Pisot substitution tiling flows.

The space is the actual space of labelled tilings of the line whose patches are legal,
the flow is translation, and the spectrum is that of its Koopman action on `L²`. -/

namespace SpectralBridge.PisotSpectrum

open PisotSpec Foundations Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

theorem irreducible_map (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) :
    Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) := by
  have h0 : σ.mat.charpoly.coeff 0 ≠ 0 := by
    intro z
    apply det
    rw [Matrix.det_eq_sign_charpoly_coeff, z, mul_zero]
  rw [Matrix.charpoly_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pisot.1.isPrimitive).mp (irreducible_of_pisot pisot h0)

/-- For every invariant probability measure the eigenfunctions of the translation flow span `L²`. -/
theorem pure_point (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ)
    (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
    (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) :
    PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) :=
  HullSpectrum.pureDiscrete_of_smallMismatch lengths.1
    (PisotMismatch.smallMismatch pisot (irreducible_map pisot det) det lengths) μ preserving

/-- The tiling space is nonempty and carries an invariant probability measure. -/
theorem invariant_exists (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ) (a : Fin n) :
    ∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ := by
  have := physical_source_compact σ.img ℓ lengths.1
  have := HullObservables.hull_metrizable (σ := σ.img) lengths.1
  have len (b : Fin n) : ActualSubstitutionTileBijection.total ℓ (σ.img b) = β*ℓ b := by
    have h := σ.len_iter lengths 1 b
    simp only [Subst.iter, List.flatMap_cons, List.flatMap_nil, List.append_nil, pow_one] at h
    exact h
  have := physical_source_nonempty σ.img ℓ lengths.1 β pisot.2.1 len a
  exact InvariantMeasure.exists_invariant (physicalFlow σ.img ℓ) (physicalFlow_continuous σ.img ℓ)
    (physicalFlow_orbit_continuous σ.img ℓ)

/-- The two facts together: an invariant probability measure exists, and every one has pure point spectrum. -/
theorem pisot_flow (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ) (a : Fin n) :
    (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
    ∀ (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
      (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ),
      PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) :=
  ⟨invariant_exists pisot lengths a,fun μ _ preserving => pure_point pisot det lengths μ preserving⟩

end SpectralBridge.PisotSpectrum
