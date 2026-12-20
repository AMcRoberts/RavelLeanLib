import Implementation.Substitutions.SourceTilingBlock
import Foundations.Substitutions.ComponentActions.CoverFibreTransport

/-! A finite carrier derived uniformly from the ACTUAL source covering
fibres. No rpd-family uniqueness, numbered sheet adapter, norm-one condition,
or linear phase hypothesis. This does not identify the carrier with a
submodule of ORIGINAL incidence or its length kernel. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions.ComponentActions.CoverFibreTransport

abbrev sourceCoverCarrier (p : SourceData) (z : PT p) :=
  Fibre (sourceTiling p) z →₀ ℚ

def sourceRegularCoverOrbit (p : SourceData) : Set (PT p) := regularOrbit (sourceTiling p)

theorem sourceRegularCoverOrbit_dense (p : SourceData) : Dense (sourceRegularCoverOrbit p) :=
  regularOrbit_dense (sourceTiling p)

theorem source_cover_base_orbit_bounded (p : SourceData) (z : PT p) :
    ∃ R : ℝ, ∀ n : ℕ, ‖(sourceTiling p).Φ^[n] z‖≤R := by
  have tends : Filter.Tendsto (fun n : ℕ => (sourceΦ p)^[n] z) Filter.atTop (nhds 0) := by
    apply tendsto_subtype_rng.mpr
    simpa only [sourceΦ_iterate_val,ZeroMemClass.coe_zero] using sourceMTInflate_iterates_tendsto_zero p z.val z.property
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto _ tends).exists_norm_le
  exact ⟨R,fun n => hR _ ⟨n,rfl⟩⟩

noncomputable def sourceCoverTransport (p : SourceData) (z : PT p)
    (regular : z ∈ sourceRegularCoverOrbit p) (n : ℕ) :
    sourceCoverCarrier p z ≃ₗ[ℚ] sourceCoverCarrier p ((sourceTiling p).Φ^[n] z) :=
  linearTransport (sourceTiling p) z n regular.1 (by simpa using regular.2 0) (regular.2 n)

theorem sourceCoverCarrier_dimension (p : SourceData) (z : PT p)
    (regular : z ∈ sourceRegularCoverOrbit p) :
    Module.finrank ℚ (sourceCoverCarrier p z)=pmult p := by
  rw [carrier_dimension]
  exact (pmult_eq p z (by simpa using regular.2 0)).symm

/-- This is a derived finite linear carrier for persistent distinctions,
before the still-missing ORIGINAL-module descent. Its rank is the actual
covering multiplicity, not an inferred count of original factors. -/
theorem multiple_source_has_persistent_finite_carrier (p : SourceData) (multiple : 1<pmult p) :
    ∃ z : PT p, ∃ regular : z ∈ sourceRegularCoverOrbit p,
      ∃ x : sourceCoverCarrier p z, x≠0 ∧ augmentation x=0 ∧
        ∀ n : ℕ, sourceCoverTransport p z regular n x≠0 := by
  classical
  obtain ⟨z,regular⟩ := (sourceRegularCoverOrbit_dense p).nonempty
  have hdeg : 1<(sourceTiling p).degree z := by
    rw [← pmult_eq p z (by simpa using regular.2 0)]
    exact multiple
  obtain ⟨r,hr,s,hs,distinct⟩ := (Set.one_lt_ncard ((sourceTiling p).cov_finite z)).mp hdeg
  let r' : Fibre (sourceTiling p) z := ⟨r,hr⟩
  let s' : Fibre (sourceTiling p) z := ⟨s,hs⟩
  have separate : r'≠s' := fun h => distinct (congrArg Subtype.val h)
  refine ⟨z,regular,Finsupp.single r' 1-Finsupp.single s' 1,
    basis_difference_nonzero r' s' separate,?_,?_⟩
  · simp [augmentation]
  · intro n
    exact (transported_distinction (sourceTiling p) z n regular.1
      (by simpa using regular.2 0) (regular.2 n) r' s' separate).2

/-- Multiplicity supplies two DISTINCT periodic contact states over one
actual frontier-free point. The base point need not be periodic; the
contact-coordinate periodicity is proved using the full arithmetic slab. -/
theorem multiple_source_has_periodic_contacts (p : SourceData) (multiple : 1<pmult p) :
    ∃ w : PT p, w ∈ (sourceTiling p).Off ∧
      ∃ r ∈ (sourceTiling p).cov w, ∃ s ∈ (sourceTiling p).cov w,
        r≠s ∧ ∃ period : ℕ, 0<period ∧
          (sourceTiling p).pmap^[period] r=r ∧ (sourceTiling p).pmap^[period] s=s := by
  classical
  obtain ⟨z,regular⟩ := (sourceRegularCoverOrbit_dense p).nonempty
  have hdeg : 1<(sourceTiling p).degree z := by
    rw [← pmult_eq p z (by simpa using regular.2 0)]
    exact multiple
  obtain ⟨r,hr,s,hs,distinct⟩ := (Set.one_lt_ncard ((sourceTiling p).cov_finite z)).mp hdeg
  obtain ⟨start,period,positive,separate,rperiod,speriod⟩ :=
    persistent_pair_has_periodic_tail (sourceTiling p) z regular.1
      (source_cover_base_orbit_bounded p z) r s hr hs distinct
  refine ⟨(sourceTiling p).Φ^[start] z,regular.2 start,
    (sourceTiling p).pmap^[start] r,(sourceTiling p).pmap_iter_mem_cov z start r hr,
    (sourceTiling p).pmap^[start] s,(sourceTiling p).pmap_iter_mem_cov z start s hs,
    separate,period,positive,rperiod,speriod⟩

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
