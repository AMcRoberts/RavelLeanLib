/- Ravel Project, various models
One quotient comparison constant for a compact set of orbit points.
The rational subgroup need not be assumed discrete. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.QuotientVolume
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Set MeasureTheory Topology Betti
open scoped Pointwise ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (N : Subgroup G)

theorem compact_representatives {S : Set (G ⧸ N)} (hs : IsCompact S) :
    ∃ R : Set G, IsCompact R ∧ S ⊆ QuotientGroup.mk '' R := by
  choose W hw nw using fun g : G => exists_compact_mem_nhds g
  let π : G → G ⧸ N := QuotientGroup.mk
  have op (g : G) : IsOpen (π '' interior (W g)) :=
    QuotientGroup.isOpenMap_coe _ isOpen_interior
  have cover : S ⊆ ⋃ g, π '' interior (W g) := by
    intro y _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_iUnion.mpr ⟨g,g,mem_interior_iff_mem_nhds.mpr (nw g),rfl⟩
  obtain ⟨s,h⟩ := hs.elim_finite_subcover _ op cover
  refine ⟨⋃ g ∈ s, W g, s.finite_toSet.isCompact_biUnion (fun i _ => hw i),?_⟩
  intro x hx
  obtain ⟨g,ig⟩ := mem_iUnion.mp (h hx)
  obtain ⟨hg,y,hy,eq⟩ := mem_iUnion.mp ig
  exact ⟨y,mem_iUnion₂.mpr ⟨g,hg,interior_subset hy⟩,eq⟩

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    (dg : Measure G) [IsFiniteMeasureOnCompacts dg] [dg.IsMulRightInvariant]
    (m : Measure (G ⧸ N)) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    [SMulInvariantMeasure G (G ⧸ N) m]

theorem uniform_volume {S : Set (G ⧸ N)} (hs : IsCompact S)
    {K : Set G} (hk : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x ∈ S,
      (dg.restrict K).map (fun g : G => g • x) ≤ C • m := by
  obtain ⟨R,cr,cover⟩ := compact_representatives N hs
  obtain ⟨W,cw,nw⟩ := exists_compact_mem_nhds (1:G)
  let π : G → G ⧸ N := QuotientGroup.mk
  let Ω := π '' interior W
  have op : IsOpen Ω := QuotientGroup.isOpenMap_coe _ isOpen_interior
  have pos : 0 < m Ω := op.measure_pos m
    ⟨π 1,1,mem_interior_iff_mem_nhds.mpr nw,rfl⟩
  have fin : m Ω ≠ ⊤ := ne_top_of_le_ne_top
    (cw.image (show Continuous π from QuotientGroup.continuous_mk)).measure_lt_top.ne
    (measure_mono (image_mono interior_subset))
  let H := R * W⁻¹
  have cl : IsCompact (K * H) := hk.mul (cr.mul cw.inv)
  refine ⟨dg (K*H) / m Ω,ENNReal.div_ne_top cl.measure_lt_top.ne pos.ne',?_⟩
  intro x hx
  obtain ⟨g,hg,rfl⟩ := cover hx
  apply compact_push dg m _ K H (K*H) Ω op.measurableSet cl.measurableSet pos fin
  · rintro y ⟨h,hh,rfl⟩
    refine ⟨g*h⁻¹,mul_mem_mul hg (inv_mem_inv.mpr (interior_subset hh)),?_⟩
    change QuotientGroup.mk (g*h⁻¹*h) = (QuotientGroup.mk g : G ⧸ N)
    rw [inv_mul_cancel_right]
  · exact fun _ a _ b => mul_mem_mul a b

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
