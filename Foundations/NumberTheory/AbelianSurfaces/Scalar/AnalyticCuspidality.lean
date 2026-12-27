/- Ravel Project, various models
Vanishing of both standard parabolic periods in the locally compact
Borel realization, by real weight and critical quotient volume. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ChartInterior
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GroupTopology
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory MeasureTheory.Measure Betti NumberField Topology Set
noncomputable section

theorem finite_near {G X : Type} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] [MeasurableSpace X] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (φ : X → ℂ) (cf : Continuous φ) (hf : MemLp φ 2 μ)
    (nz : φ ≠ 0) : IsLocallyFiniteMeasure μ := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  change φ x ≠ 0 at hx
  let f := fun z => ‖φ z‖^2
  have hi : Integrable f μ :=
    (show MemLp φ (↑(2:ℕ)) μ by simpa using hf).integrable_norm_pow (by decide)
  have pos : 0 < f x := pow_pos (norm_pos_iff.mpr hx) 2
  have e : {z | f x / 2 < f z} ∈ 𝓝 x :=
    (cf.norm.pow 2).continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self pos))
  constructor
  intro y
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G y x
  refine ⟨(fun z => g • z) ⁻¹' {z | f x / 2 < f z},?_,?_⟩
  · exact (continuous_id.const_smul g).continuousAt.preimage_mem_nhds (by change _ ∈ 𝓝 (g • y); rwa [hg])
  · rw [measure_preimage_smul]; exact hi.measure_gt_lt_top (half_pos pos)

variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)
    [MeasurableSpace (Ambient F)] [BorelSpace (Ambient F)]
    (m : Measure (Ambient F)) [m.IsOpenPosMeasure]
    [SMulInvariantMeasure (Global F) (Ambient F) m]
    [∀ r, MeasurableSpace (Orbit F r)] [∀ r, BorelSpace (Orbit F r)]
    [∀ r, CompactSpace (Orbit F r)] (ν : ∀ r, Measure (Orbit F r))
    [∀ r, IsProbabilityMeasure (ν r)] (r : Parabolic)
    [MeasurableConstSMul (radical F r) (Orbit F r)]
    [SMulInvariantMeasure (radical F r) (Orbit F r) (ν r)]

include hv in
theorem analytic_cuspidal {K : Subgroup (FinitePart F)} (f : analyticSections K)
    (op : IsOpen (K : Set (FinitePart F))) (φ : Ambient F → ℂ) (hf : MemLp φ 2 m)
    (η : Global F →* ℂ) (cη : Continuous η)
    (lift : ∀ y : Global F, φ (QuotientGroup.mk y) = adelic K f.val y⁻¹ / η y⁻¹)
    (g : Global F) : constantTerm ν φ r g = 0 := by
  have := Places.global_t2 F
  have := Places.global_countable F
  have := Places.global_compact F
  by_cases h : φ = 0
  · simp [h,constantTerm]
  have : IsLocallyFiniteMeasure m := finite_near (G := Global F) m φ
    (reading_continuous f op φ η cη lift) hf h
  have : IsFiniteMeasureOnCompacts m := isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure
  have : SecondCountableTopology (radical F r) :=
    TopologicalSpace.Subtype.secondCountableTopology (radical F r : Set (Global F))
  have : SecondCountableTopology (Orbit F r) :=
    (QuotientGroup.isQuotientMap_mk _).secondCountableTopology QuotientGroup.isOpenMap_coe
  borelize (Global F)
  obtain ⟨S,hs,nh⟩ := exists_compact_mem_nhds (1 : Global F)
  have pos : (haar (G := Global F)).inv (rootChart hv S) ≠ 0 :=
    (measure_pos_of_mem_nhds _ (chart_interior hv S nh)).ne'
  exact chart_vanishing hv haar m ν r f op φ hf η cη lift hs pos g
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
