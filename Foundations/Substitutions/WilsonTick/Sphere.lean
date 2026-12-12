import Mathlib

/-! The unit 3-sphere of quaternions: its surface measure is invariant under unit-quaternion
multiplication.

`σ = volume.toSphere` is Mathlib's surface measure on the unit sphere of `ℍ` (built from the
volume of cones). For a unit quaternion `u`, left multiplication `x ↦ u x` is a linear isometry of
`ℍ ≅ ℝ⁴` (`mulLeftIso`), so it preserves volume and hence `σ` (`sphere_mul_left`). Right
multiplication is the same (`sphere_mul_right`). Normalized, `σ` is therefore a bi-invariant
probability measure on the unit quaternions, which is the defining property of their Haar measure.
-/

namespace Foundations.Substitutions.WilsonTick.Sphere

open MeasureTheory Metric Set Quaternion
open scoped Pointwise

noncomputable section

set_option autoImplicit false

instance : MeasurableSpace ℍ[ℝ] := borel _
instance : BorelSpace ℍ[ℝ] := ⟨rfl⟩

/-- Left multiplication by a unit quaternion, as a linear isometry. -/
def mulLeftIso (u : ℍ[ℝ]) (hu : ‖u‖ = 1) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨LinearMap.mulLeft ℝ u, fun x => by simp [norm_mul, hu]⟩ rfl

/-- Right multiplication by a unit quaternion, as a linear isometry. -/
def mulRightIso (u : ℍ[ℝ]) (hu : ‖u‖ = 1) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨LinearMap.mulRight ℝ u, fun x => by simp [norm_mul, hu]⟩ rfl

/-- The surface measure on the unit sphere of `ℍ`. -/
def σ : Measure (sphere (0 : ℍ[ℝ]) 1) := (volume : Measure ℍ[ℝ]).toSphere

instance : IsFiniteMeasure σ := by unfold σ; infer_instance

/-- A linear isometry, restricted to the unit sphere. -/
def onSphere (f : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : sphere (0 : ℍ[ℝ]) 1) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨f x, by simp⟩

lemma onSphere_meas (f : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Measurable (onSphere f) :=
  (f.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

/-- **Invariance**: every linear isometry of `ℍ` preserves the sphere measure. -/
theorem sphere_isometry (f : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : MeasurePreserving (onSphere f) σ σ := by
  refine ⟨onSphere_meas f, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (onSphere_meas f) hs, σ, Measure.toSphere_apply' volume hs,
    Measure.toSphere_apply' volume (onSphere_meas f hs)]
  congr 1
  have himg : ((↑) '' (onSphere f ⁻¹' s) : Set ℍ[ℝ]) = f ⁻¹' ((↑) '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨onSphere f x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      have hy : y ∈ sphere (0 : ℍ[ℝ]) 1 := by
        have := x.2; rw [mem_sphere_zero_iff_norm] at this ⊢
        rw [← f.norm_map y, ← hxy]; exact this
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      have : onSphere f ⟨y, hy⟩ = x := Subtype.ext (by simp [onSphere, hxy])
      simpa [this] using hx
  have hsmul : Ioo (0 : ℝ) 1 • (f ⁻¹' ((↑) '' s) : Set ℍ[ℝ]) = f ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext y
    simp only [mem_preimage, mem_smul]
    constructor
    · rintro ⟨c, hc, z, hz, rfl⟩; exact ⟨c, hc, f z, hz, by simp⟩
    · rintro ⟨c, hc, z, hz, hzy⟩
      refine ⟨c, hc, f.symm z, by simpa using hz, ?_⟩
      apply f.injective; simp [hzy]
  rw [himg, hsmul]
  have hmp : MeasurePreserving (f.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv : ℍ[ℝ] ≃ᵐ ℍ[ℝ])
      volume volume := f.measurePreserving
  exact hmp.measure_preimage_equiv _

/-- Left multiplication by a unit quaternion preserves the sphere measure. -/
theorem sphere_mul_left (u : ℍ[ℝ]) (hu : ‖u‖ = 1) :
    MeasurePreserving (onSphere (mulLeftIso u hu)) σ σ := sphere_isometry _

/-- Right multiplication by a unit quaternion preserves the sphere measure. -/
theorem sphere_mul_right (u : ℍ[ℝ]) (hu : ‖u‖ = 1) :
    MeasurePreserving (onSphere (mulRightIso u hu)) σ σ := sphere_isometry _

end

end Foundations.Substitutions.WilsonTick.Sphere
