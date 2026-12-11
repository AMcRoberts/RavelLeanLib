import Foundations.Substitutions.Geometry.CompactModelMeasure
import Foundations.Substitutions.Geometry.DiscreteFundamentalDomain

/-! # The return lattice is a separated cocompact lattice; the compact model is compact

For an arbitrary self-replicating tiling: the return lattice `g(Q) ⊆ T × ℝ` is countable,
discrete and closed (packing radius), so the compact model is Hausdorff; it is compact (a compact
set meets every coset); and it has a measurable fundamental domain
(`exists_fundamentalDomain`). -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory Topology

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

instance returnLattice_countable [Countable Q] : Countable S.returnLattice := by
  have hsurj : Function.Surjective (fun q : Q => (⟨S.g q, q, rfl⟩ : S.returnLattice)) := by
    rintro ⟨_, q, rfl⟩; exact ⟨q, rfl⟩
  exact hsurj.countable

theorem zero_mem_box {r : ℝ} (hr0 : 0 < r) :
    (0 : T × ℝ) ∈ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r := by
  refine ⟨Metric.mem_ball_self hr0, ?_⟩
  simp only [Prod.snd_zero, Set.mem_Ioo]
  constructor <;> linarith

/-- The packing box contains no nonzero lattice vector. -/
theorem lattice_mem_box_eq_zero {r : ℝ}
    (hr : ∀ q : Q, q ≠ 0 → ∀ x ∈ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r,
      x + S.g q ∉ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r) (hr0 : 0 < r)
    {l : T × ℝ} (hl : l ∈ S.returnLattice) (hbox : l ∈ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r) :
    l = 0 := by
  obtain ⟨q, rfl⟩ := hl
  by_contra hne
  have hq : q ≠ 0 := by rintro rfl; exact hne (map_zero _)
  have h0 : (0 : T × ℝ) ∈ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r := zero_mem_box hr0
  exact hr q hq 0 h0 (by simpa using hbox)

instance returnLattice_discrete : DiscreteTopology S.returnLattice := by
  obtain ⟨r, hr0, hr⟩ := S.exists_packing_radius
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hopen : IsOpen (Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r) :=
    Metric.isOpen_ball.prod isOpen_Ioo
  have : ({0} : Set S.returnLattice) =
      Subtype.val ⁻¹' (Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r) := by
    ext ⟨l, hl⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · intro h
      have : l = 0 := congrArg Subtype.val h
      subst this
      exact zero_mem_box hr0
    · intro hbox
      exact Subtype.ext (S.lattice_mem_box_eq_zero hr hr0 hl hbox)
  rw [this]
  exact hopen.preimage continuous_subtype_val

theorem returnLattice_isClosed : IsClosed (S.returnLattice : Set (T × ℝ)) :=
  AddSubgroup.isClosed_of_discrete

instance compactModel_compact : CompactSpace S.CompactModel := by
  obtain ⟨C, hC, hcov⟩ := S.exists_cocompact
  refine ⟨?_⟩
  have himage : (QuotientAddGroup.mk '' C : Set S.CompactModel) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨q, hq⟩ := hcov y
      refine ⟨y - S.g q, hq, ?_⟩
      apply QuotientAddGroup.eq.mpr
      exact ⟨q, by abel⟩
  rw [← himage]
  exact hC.image continuous_quotient_mk'

/-- **A measurable fundamental domain for the return lattice.** -/
theorem exists_fundamentalDomain_returnLattice [Countable Q] [ProperSpace T] [MeasurableSpace (T × ℝ)]
    [OpensMeasurableSpace (T × ℝ)] :
    ∃ F : Set (T × ℝ), MeasurableSet F ∧
      (∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) ∧
      ∃ K : Set (T × ℝ), IsCompact K ∧ F ⊆ K := by
  obtain ⟨r, hr0, hr⟩ := S.exists_packing_radius
  obtain ⟨C, hC, hcov⟩ := S.exists_cocompact
  set V : Set (T × ℝ) := Metric.ball (0 : T) (r / 2) ×ˢ Set.Ioo (-(r / 2)) (r / 2) with hVdef
  refine exists_fundamentalDomain S.returnLattice V (Metric.isOpen_ball.prod isOpen_Ioo)
    (zero_mem_box (by linarith)) ?_ C hC ?_
    (Metric.closedBall (0 : T) (r / 2) ×ˢ Set.Icc (-(r / 2)) (r / 2))
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)
  · intro c x y hx hy hl
    have hbox : y - x ∈ Metric.ball (0 : T) r ×ˢ Set.Ioo (-r) r := by
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_Ioo, Prod.fst_sub,
        Prod.snd_sub] at hx1 hx2 hy1 hy2 ⊢
      refine ⟨?_, ?_, ?_⟩
      · have : (y - x).1 = (y.1 - c.1) - (x.1 - c.1) := by simp
        rw [this, mem_ball_zero_iff]
        calc ‖(y.1 - c.1) - (x.1 - c.1)‖ ≤ ‖y.1 - c.1‖ + ‖x.1 - c.1‖ := norm_sub_le _ _
          _ < r / 2 + r / 2 := add_lt_add hy1 hx1
          _ = r := by ring
      · simp only [Prod.snd_sub]; linarith [hx2.1, hx2.2, hy2.1, hy2.2]
      · simp only [Prod.snd_sub]; linarith [hx2.1, hx2.2, hy2.1, hy2.2]
    have := S.lattice_mem_box_eq_zero hr hr0 hl hbox
    exact (sub_eq_zero.mp this).symm
  · intro x
    obtain ⟨q, hq⟩ := hcov x
    exact ⟨S.g q, ⟨q, rfl⟩, hq⟩

instance returnLattice_isClosed_inst : IsClosed (S.returnLattice : Set (T × ℝ)) :=
  S.returnLattice_isClosed

/-- A frontier strip: the image in the compact model of `frontier (tile b) × [n, n+1]`. -/
def frontierStrip (b : B) (n : ℤ) : Set S.CompactModel :=
  QuotientAddGroup.mk '' (frontier (S.tile b) ×ˢ Set.Icc (n : ℝ) (n + 1))

theorem frontierStrip_isCompact (b : B) (n : ℤ) : IsCompact (S.frontierStrip b n) :=
  (((S.tile_compact b).of_isClosed_subset isClosed_frontier
      (S.tile_compact b).isClosed.frontier_subset).prod isCompact_Icc).image
    continuous_quotient_mk'

theorem frontierStrip_isClosed (b : B) (n : ℤ) : IsClosed (S.frontierStrip b n) :=
  (S.frontierStrip_isCompact b n).isClosed

/-- Every irregular point of the compact model lies in a frontier strip. -/
theorem not_regular_subset :
    {x : S.CompactModel | ¬ S.Regular x} ⊆ ⋃ b : B, ⋃ n : ℤ, S.frontierStrip b n := by
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change ¬ S.AmbientRegular y at hx
    simp only [AmbientRegular, not_forall] at hx
    obtain ⟨q, hq⟩ := hx
    simp only [Off, Set.mem_setOf_eq, not_forall, not_not] at hq
    obtain ⟨p, hp, hfr⟩ := hq
    set y' : T × ℝ := y + S.g (q - p.1) with hy'
    refine Set.mem_iUnion₂.2 ⟨p.2, ⌊y'.2⌋, y', ⟨?_, ?_⟩, ?_⟩
    · have : y'.1 = y.1 + S.γ q - S.γ p.1 := by simp [hy', g, map_sub]; abel
      rw [this]; exact hfr
    · exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    · apply QuotientAddGroup.eq.mpr
      exact ⟨-(q - p.1), by simp [hy']⟩

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  (μ : Measure T) [μ.IsAddHaarMeasure]

/-- The preimage of a frontier strip is null for `μ × Lebesgue`, when frontiers are null. -/
theorem frontierStrip_preimage_null (hfr : ∀ b, μ (frontier (S.tile b)) = 0) (b : B) (n : ℤ) :
    (μ.prod volume) (QuotientAddGroup.mk ⁻¹' S.frontierStrip b n) = 0 := by
  rw [frontierStrip, QuotientAddGroup.preimage_image_mk_eq_iUnion_image]
  refine measure_iUnion_null fun l => ?_
  rw [Set.image_add_right, measure_preimage_add_right, Measure.prod_prod, hfr b, zero_mul]

theorem frontierStrip_measurableSet (b : B) (n : ℤ) :
    MeasurableSet (S.frontierStrip b n) := by
  rw [measurableSet_quotient]
  change MeasurableSet (QuotientAddGroup.mk ⁻¹' S.frontierStrip b n)
  rw [frontierStrip, QuotientAddGroup.preimage_image_mk_eq_iUnion_image]
  refine MeasurableSet.iUnion fun l => ?_
  rw [Set.image_add_right]
  exact (isClosed_frontier.prod isClosed_Icc).measurableSet.preimage (measurable_add_const _)

/-- The quotient measure of a fundamental domain (or of any measurable set) of `T × ℝ`. -/
noncomputable def foldedMeasure (F : Set (T × ℝ)) : Measure S.CompactModel :=
  Measure.map QuotientAddGroup.mk ((μ.prod volume).restrict F)

/-- **Almost every point of the compact model is regular.** -/
theorem ae_regular_compactModel (hfr : ∀ b, μ (frontier (S.tile b)) = 0) (F : Set (T × ℝ)) :
    ∀ᵐ x ∂ S.foldedMeasure μ F, S.Regular x := by
  rw [ae_iff]
  refine measure_mono_null (S.not_regular_subset) ?_
  refine measure_iUnion_null fun b => measure_iUnion_null fun n => ?_
  rw [foldedMeasure, Measure.map_apply (measurable_quotient_mk'') (S.frontierStrip_measurableSet b n)]
  exact nonpos_iff_eq_zero.mp
    ((Measure.restrict_apply_le _ _).trans (S.frontierStrip_preimage_null μ hfr b n).le)

/-- A fundamental domain for the left translation action is one for the opposite action. -/
theorem isAddFundamentalDomain_op (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    IsAddFundamentalDomain S.returnLattice.op F (μ.prod volume) := by
  refine IsAddFundamentalDomain.mk' hF.nullMeasurableSet fun x => ?_
  obtain ⟨g, hg, hgu⟩ := huniq x
  refine ⟨⟨AddOpposite.op (g : T × ℝ), AddSubgroup.mem_op.2 g.property⟩, ?_, ?_⟩
  · change x + (g : T × ℝ) ∈ F
    rw [add_comm]; exact hg
  · rintro ⟨g', hg'mem⟩ hg'
    change x + AddOpposite.unop g' ∈ F at hg'
    have := hgu ⟨AddOpposite.unop g', AddSubgroup.mem_op.1 hg'mem⟩ (by
      change AddOpposite.unop g' + x ∈ F
      rw [add_comm]; exact hg')
    apply Subtype.ext
    change g' = AddOpposite.op (g : T × ℝ)
    rw [← congrArg Subtype.val this]
    rfl

/-- **The folded measure of a fundamental domain is translation invariant.** -/
theorem foldedMeasure_isAddLeftInvariant (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    (S.foldedMeasure μ F).IsAddLeftInvariant := by
  have hfd := S.isAddFundamentalDomain_op μ F hF huniq
  haveI : HasAddFundamentalDomain S.returnLattice.op (T × ℝ) (μ.prod volume) := ⟨⟨F, hfd⟩⟩
  haveI : AddQuotientMeasureEqMeasurePreimage (μ.prod volume) (S.foldedMeasure μ F) :=
    hfd.addQuotientMeasureEqMeasurePreimage_addQuotientMeasure
  exact AddQuotientMeasureEqMeasurePreimage.addInvariantMeasure_quotient (μ.prod volume)

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
