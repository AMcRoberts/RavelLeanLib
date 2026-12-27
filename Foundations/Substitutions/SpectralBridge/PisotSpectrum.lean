import Foundations.Substitutions.SpectralBridge.PisotMismatch
import Foundations.Substitutions.SpectralBridge.InvariantMeasure

/-! Pure point spectrum of substitution tiling flows, in full generality: every primitive substitution
whose realized overlaps are finite and trap free, at every eigenvalue (no irreducibility, no
expansion hypothesis). Without expansion the language is finite and there is no tiling
(`PisotMismatch.tiling_isEmpty`), so the spectral statement holds there with nothing to check, and an
invariant probability measure exists exactly when a tiling does.

The space is the actual space of labelled tilings of the line whose patches are legal,
the flow is translation, and the spectrum is that of its Koopman action on `L²`. -/

namespace SpectralBridge.PisotSpectrum

open PisotSpec Foundations Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- For every invariant probability measure the eigenfunctions of the translation flow span `L²`. -/
theorem pure_point (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Subst.Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ)
    (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
    (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) :
    PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) :=
  HullSpectrum.pureDiscrete_of_smallMismatch lengths.1
    (PisotMismatch.smallMismatch prim lengths finite noTrap) μ preserving

/-- **Invariant probability measures exist exactly when tilings do** (Krylov–Bogolyubov on the compact
tiling space; a probability measure needs a point). -/
theorem invariant_exists_iff (lengths : σ.LengthVec β ℓ) :
    Nonempty (PhysicalTiling σ.img ℓ) ↔ ∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ := by
  constructor
  · intro tiling
    have := physical_source_compact σ.img ℓ lengths.1
    have := HullObservables.hull_metrizable (σ := σ.img) lengths.1
    exact InvariantMeasure.exists_invariant (physicalFlow σ.img ℓ) (physicalFlow_continuous σ.img ℓ)
      (physicalFlow_orbit_continuous σ.img ℓ)
  · rintro ⟨μ, hμ, -⟩
    by_contra none
    haveI := not_nonempty_iff.mp none
    exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)

/-- **A tiling exists exactly when the substitution expands** (on a nonempty alphabet). -/
theorem tiling_nonempty_iff (lengths : σ.LengthVec β ℓ) (a : Fin n) :
    Nonempty (PhysicalTiling σ.img ℓ) ↔ 1 < β := by
  refine ⟨fun ⟨T⟩ => PisotMismatch.one_lt_of_tiling lengths T, fun expands => ?_⟩
  have len (b : Fin n) : ActualSubstitutionTileBijection.total ℓ (σ.img b) = β*ℓ b := by
    have h := σ.len_iter lengths 1 b
    simp only [Subst.iter, List.flatMap_cons, List.flatMap_nil, List.append_nil, pow_one] at h
    exact h
  exact physical_source_nonempty σ.img ℓ lengths.1 β expands len a

/-- The two facts together: an invariant probability measure exists exactly when a tiling does, and every
one has pure point spectrum. -/
theorem flow_spectrum (prim : σ.mat.IsPrimitive) (lengths : σ.LengthVec β ℓ)
    (finite : {o : Subst.Overlap n | σ.RealOverlap β ℓ o}.Finite) (noTrap : PisotSpec.SplitSlow.TrapFree σ β ℓ) :
    (Nonempty (PhysicalTiling σ.img ℓ) ↔ ∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
    ∀ (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
      (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ),
      PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) :=
  ⟨invariant_exists_iff lengths,fun μ _ preserving => pure_point prim lengths finite noTrap μ preserving⟩

end SpectralBridge.PisotSpectrum
