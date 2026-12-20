/- Ravel Project, various models
Normalize once, then use the actual compact support, so no assertion
about the boundary of the parameter box is needed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicVolume
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Set Topology
open scoped ENNReal
noncomputable section

theorem support_probability {G : Type} [TopologicalSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
    [IsFiniteMeasureOnCompacts dg] {B : Set G} (hc : IsCompact B) (hb : dg B ≠ 0) :
    ∃ (S : Set G) (vol : Measure S), IsCompact S ∧ S.Nonempty ∧ IsProbabilityMeasure vol ∧
      vol.IsOpenPosMeasure ∧ vol.map Subtype.val = (dg B)⁻¹ • dg.restrict B := by
  let ρ := (dg B)⁻¹ • dg.restrict B
  have prob : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hb hc.measure_lt_top.ne
  let S := ρ.support
  have hs : IsClosed S := Measure.isClosed_support
  have sub : S ⊆ B := by
    apply Measure.support_subset_of_isClosed hc.isClosed
    change ρ Bᶜ = 0
    simp [ρ,Measure.restrict_apply,hc.measurableSet]
  let vol := ρ.comap (Subtype.val : S → G)
  have eq : vol.map Subtype.val = ρ := by
    unfold vol
    rw [map_comap_subtype_coe hs.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem (show S ∈ ae ρ from Measure.support_mem_ae)
  refine ⟨S,vol,hc.of_isClosed_subset hs sub,Measure.nonempty_support (μ := ρ)
    (by intro h; have := prob.measure_univ; simp [h] at this),?_,?_,eq⟩
  · constructor
    have e := congrArg (fun μ : Measure G => μ univ) eq
    simpa [Measure.map_apply measurable_subtype_coe] using e
  · constructor
    intro V hV
    obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hV
    rintro ⟨x,hx⟩
    have e := congrArg (fun μ : Measure G => μ W) eq
    change vol.map Subtype.val W = ρ W at e
    rw [Measure.map_apply measurable_subtype_coe hW.measurableSet] at e
    rw [e]
    exact ((Measure.mem_support_iff_forall (μ := ρ) x.val).mp x.property W (hW.mem_nhds hx)).ne'

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
