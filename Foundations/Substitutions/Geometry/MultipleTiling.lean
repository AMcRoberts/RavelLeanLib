import Foundations.Substitutions.Geometry.ModelInflation
import Foundations.Substitutions.Geometry.ClosedSetErgodicity

/-! # The multiple-tiling theorem, measure side

For a self-replicating tiling with a `Presentation` and dense `γ(Q)`, the covering degree exceeds
its generic value (its value off all tile frontiers) only on a Haar-null set of `T`.  In
particular, if the generic degree is one, distinct translated tiles overlap in a null set; this is
the hypothesis `hinter` that turns the exact off-frontier statements into almost-everywhere
statements.

Proof outline.
1. Inflation maps each closed prism to a child prism, injectively off a null bad set
   (`cC_le_inflate`): the covering count on the compact model satisfies `cX ≤ cX ∘ modelInflate`
   almost everywhere.
2. `modelInflate` preserves Haar measure, so the closed superlevel sets `{cX ≥ j}` are almost
   invariant; inflation expands the flow direction and the flow is dense, so each has measure
   `0` or full (`closed_inv_trivial`).
3. Near a frontier-free point at a small negative height the count equals the generic degree, and
   the count is upper semicontinuous, so `{cX ≤ d}` contains an open set: `{cX ≥ d + 1}` is null.
4. A positive-measure set of points with degree `≥ d + 1` would thicken, by right-continuity of
   the half-open tile intervals, into a positive-measure subset of `{cC ≥ d + 1}`. -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations.FiniteAdelicCarrier.Executable Filter Topology
open scoped ENNReal NNReal

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

/-- Almost-containment plus equal finite measure gives almost-invariance. -/
theorem symmDiff_null_of_sub_null {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (I : X → X) (hI : MeasurePreserving I ν ν) (M : Set X)
    (hM : MeasurableSet M) (h : ν (M \ I ⁻¹' M) = 0) : ν (symmDiff (I ⁻¹' M) M) = 0 := by
  have hIM : MeasurableSet (I ⁻¹' M) := hI.measurable hM
  have h1 : ν (I ⁻¹' M) = ν M := hI.measure_preimage hM.nullMeasurableSet
  have h2 : ν (M ∩ I ⁻¹' M) = ν M := by
    have := measure_sdiff_add_inter (μ := ν) M hIM
    rwa [h, zero_add] at this
  have h3 : ν (I ⁻¹' M \ M) = 0 := by
    have := measure_sdiff_add_inter (μ := ν) (I ⁻¹' M) hM
    rw [h1, Set.inter_comm, h2] at this
    have hfin : ν M ≠ ⊤ := measure_ne_top ν M
    have : ν (I ⁻¹' M \ M) + ν M = 0 + ν M := by simpa using this
    exact (ENNReal.add_left_inj hfin).1 this
  rw [Set.symmDiff_def]
  exact measure_union_null h3 h

namespace SelfReplicatingTiling

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]

theorem exists_off : ∃ z : T, z ∈ S.Off := S.Off_gδ_dense.2.nonempty

/-- The generic covering degree: the degree at a point off all tile frontiers. -/
noncomputable def genericDegree : ℕ := S.degree S.exists_off.choose

theorem degree_eq_generic {z : T} (hz : z ∈ S.Off) : S.degree z = S.genericDegree :=
  S.degree_eq_of_off _ _ hz S.exists_off.choose_spec

/-- A Haar measure on the compact model, with nullity transferring both ways to `T × ℝ`. -/
theorem exists_haarModel (μ : Measure T) [μ.IsAddHaarMeasure] :
    ∃ ν : Measure S.CompactModel, ν.IsAddHaarMeasure ∧
      (∀ A : Set S.CompactModel, (μ.prod (volume : Measure ℝ)) (QuotientAddGroup.mk ⁻¹' A) = 0 →
        ν A = 0) ∧
      (∀ A : Set S.CompactModel, MeasurableSet A → ν A = 0 →
        (μ.prod (volume : Measure ℝ)) (QuotientAddGroup.mk ⁻¹' A) = 0) := by
  obtain ⟨F, hFm, huniq, K, hK, hFK⟩ := S.exists_fundamentalDomain_returnLattice
  refine ⟨S.foldedMeasure μ F, S.foldedMeasure_isAddHaarMeasure μ hFm huniq hK hFK,
    fun A hA => S.foldedMeasure_null_of_preimage_null μ F hA, fun A hA h0 => ?_⟩
  set ν' : Measure (T × ℝ) := μ.prod (volume : Measure ℝ)
  have hFU : ν' (F ∩ QuotientAddGroup.mk ⁻¹' A) = 0 := by
    rw [foldedMeasure, Measure.map_apply measurable_quotient_mk'' hA,
      Measure.restrict_apply (measurable_quotient_mk'' hA)] at h0
    rw [Set.inter_comm]; exact h0
  have hcov : (QuotientAddGroup.mk ⁻¹' A : Set (T × ℝ)) ⊆
      ⋃ g : S.returnLattice, (fun x => x + -(g : T × ℝ)) '' (F ∩ QuotientAddGroup.mk ⁻¹' A) := by
    intro y hy
    obtain ⟨g, hg, -⟩ := huniq y
    refine Set.mem_iUnion.2 ⟨g, (g : T × ℝ) + y, ⟨hg, ?_⟩, by abel⟩
    have : (QuotientAddGroup.mk ((g : T × ℝ) + y) : S.CompactModel) = QuotientAddGroup.mk y := by
      apply QuotientAddGroup.eq.mpr
      have : -((g : T × ℝ) + y) + y = -(g : T × ℝ) := by abel
      rw [this]; exact S.returnLattice.neg_mem g.property
    simp only [Set.mem_preimage, this]; exact hy
  refine measure_mono_null hcov (measure_iUnion_null fun g => ?_)
  rw [Set.image_add_right, measure_preimage_add_right]
  exact hFU

/-- Bad sets are Haar-null, given null branch overlaps and the modulus of `Φ`. -/
theorem measure_badSet_null (μ : Measure T) [μ.IsAddHaarMeasure] (κ : ℝ≥0) (hκ0 : κ ≠ 0)
    (hκ : ∀ A : Set T, MeasurableSet A → μ (S.Φ '' A) = (κ : ℝ≥0∞) * μ A)
    (hbr : ∀ e e' : E, e ≠ e' → S.letter e = S.letter e' → μ (S.branch e ∩ S.branch e') = 0)
    (i : Q × E × E) : μ (S.badSet i) = 0 := by
  classical
  unfold badSet
  split_ifs with h
  · set N : Set T := S.branch i.2.1 ∩ S.branch i.2.2 with hN
    have hNc : IsClosed N := ((S.branch_compact _).isClosed).inter (S.branch_compact _).isClosed
    have hN0 : μ N = 0 := hbr _ _ h.1 h.2
    set N' : Set T := (fun y => y - S.γ i.1) ⁻¹' N with hN'
    have hN'c : IsClosed N' := hNc.preimage (continuous_id.sub continuous_const)
    have hN'0 : μ N' = 0 := by
      have : N' = (fun y => y + -S.γ i.1) ⁻¹' N := by ext y; simp [hN', sub_eq_add_neg]
      rw [this, measure_preimage_add_right]; exact hN0
    have hset : {z | S.Φ z - S.γ i.1 ∈ S.branch i.2.1 ∩ S.branch i.2.2} = S.Φ ⁻¹' N' := rfl
    rw [hset]
    have hmeas : MeasurableSet (S.Φ ⁻¹' N') := (hN'c.preimage S.Φ_cont).measurableSet
    have := hκ _ hmeas
    rw [Set.image_preimage_eq _ S.Φ.surjective, hN'0] at this
    rcases mul_eq_zero.1 this.symm with h0 | h0
    · exact absurd (by exact_mod_cast h0) hκ0
    · exact h0
  · exact measure_empty

/-- **Thickening**: a positive-measure set of points of degree `> d` would give a positive-measure
set of ambient points with count `≥ d + 1`. -/
theorem degree_gt_null_of_cC_null (μ : Measure T) [μ.IsAddHaarMeasure] (d : ℕ)
    (hnull : (μ.prod (volume : Measure ℝ)) {x : T × ℝ | d + 1 ≤ S.cC x} = 0) :
    μ {z | d < S.degree z} = 0 := by
  classical
  set Nk : ℕ → Set T := fun k => {z | ∃ P : Set (Q × B), P ⊆ S.cov z ∧ P.ncard = d + 1 ∧
      ∀ p ∈ P, 1 / ((k : ℝ) + 1) ≤ S.w p.2 - S.v p.1} with hNk
  have hsub : {z : T | d < S.degree z} ⊆ ⋃ k, Nk k := by
    intro z hz
    have hz' : d + 1 ≤ (S.cov z).ncard := hz
    obtain ⟨P, hP, hPc⟩ := Set.exists_subset_card_eq hz'
    have hPfin : P.Finite := (S.cov_finite z).subset hP
    have hmpos : ∀ p ∈ P, 0 < S.w p.2 - S.v p.1 := fun p hp => by
      have := (hP hp).1.2; linarith
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ P, δ ≤ S.w p.2 - S.v p.1 := by
      by_cases hne : P.Nonempty
      · obtain ⟨p0, hp0, hmin⟩ := Set.exists_min_image P (fun p => S.w p.2 - S.v p.1) hPfin hne
        exact ⟨_, hmpos p0 hp0, hmin⟩
      · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact Set.mem_iUnion.2 ⟨k, P, hP, hPc, fun p hp => (hk.le).trans (hδle p hp)⟩
  have hk : ∀ k, μ (Nk k) = 0 := by
    intro k
    have hrect : Nk k ×ˢ Set.Ioc (-(1 / ((k : ℝ) + 1))) 0 ⊆ {x : T × ℝ | d + 1 ≤ S.cC x} := by
      rintro ⟨z, s⟩ ⟨⟨P, hP, hPc, hm⟩, hs1, hs2⟩
      show d + 1 ≤ S.cC (z, s)
      have hsubP : P ⊆ S.prismC (z, s) := by
        intro p hp
        have hpc := hP hp
        have hs1' : -(1 / ((k : ℝ) + 1)) < s := hs1
        have hs2' : s ≤ 0 := hs2
        refine ⟨hpc.2, ?_, ?_⟩
        · show s ≤ S.v p.1
          linarith [hpc.1.1]
        · show S.v p.1 ≤ s + S.w p.2
          linarith [hm p hp]
      rw [← hPc]
      unfold cC
      exact Set.ncard_le_ncard hsubP (S.prismC_finite _)
    have h0 := measure_mono_null hrect hnull
    rw [Measure.prod_prod, Real.volume_Ioc] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exfalso
      have h1 := ENNReal.ofReal_eq_zero.1 h
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  exact measure_mono_null hsub (measure_iUnion_null hk)

/-- **The multiple-tiling theorem (measure side).**  With a presentation and dense `γ(Q)`, the
covering degree exceeds its generic value only on a Haar-null set. -/
theorem degree_gt_generic_null (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (μ1 : Measure T) [μ1.IsAddHaarMeasure] : μ1 {z | S.genericDegree < S.degree z} = 0 := by
  obtain ⟨μ, hμ, κ, hκ0, hκ, -, hbr⟩ := S.exists_haar_branch_null
  have hbad : μ (⋃ i, S.badSet i) = 0 :=
    measure_iUnion_null fun i => S.measure_badSet_null μ κ hκ0 hκ hbr i
  obtain ⟨ν, hνH, hν1, hν2⟩ := S.exists_haarModel μ
  set d := S.genericDegree with hd
  set M : Set S.CompactModel := {ω | d + 1 ≤ S.cX ω} with hM
  have hMc : IsClosed M := S.isClosed_cX_ge (d + 1)
  -- the count does not decrease under inflation, almost everywhere
  have hae : ν {ω | ¬ S.cX ω ≤ S.cX (S.modelInflate ω)} = 0 := by
    apply hν1
    have hsub : (QuotientAddGroup.mk ⁻¹' {ω | ¬ S.cX ω ≤ S.cX (S.modelInflate ω)} : Set (T × ℝ)) ⊆
        (⋃ i, S.badSet i) ×ˢ (Set.univ : Set ℝ) := by
      intro x hx
      refine ⟨?_, trivial⟩
      by_contra hxb
      apply hx
      show S.cX (QuotientAddGroup.mk x) ≤ S.cX (S.modelInflate (QuotientAddGroup.mk x))
      rw [S.modelInflate_mk, S.cX_mk, S.cX_mk]
      exact P.cC_le_inflate x hxb
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, hbad, zero_mul]
  have hmp : MeasurePreserving S.modelInflate ν ν :=
    AddMonoidHom.measurePreserving (f := S.modelInflate.toAddMonoidHom)
      S.modelInflate_continuous S.modelInflate.surjective rfl
  have hsub0 : ν (M \ S.modelInflate ⁻¹' M) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hae
    obtain ⟨h1, h2⟩ := hω
    simp only [hM, Set.mem_setOf_eq, Set.mem_preimage, not_le] at h1 h2 ⊢
    omega
  have hinv := symmDiff_null_of_sub_null ν S.modelInflate hmp M hMc.measurableSet hsub0
  have htriv := closed_inv_trivial S.flowHom S.modelInflate S.flowHom_continuous
    (S.flowHom_denseRange hdense) hmp S.lam S.lam_gt S.modelInflate_flowHom M hMc hinv
  have hMnull : ν M = 0 := by
    rcases htriv with h0 | h0
    · exact h0
    · exfalso
      -- a frontier-free point at small negative height has count `d`, so `{cX ≤ d}` has interior
      have hz0 := S.exists_off.choose_spec
      obtain ⟨ε, hε, hεeq⟩ := S.exists_prismC_eq_cov S.exists_off.choose
      have hc : S.cC (S.exists_off.choose, -ε) = d := by
        unfold cC; rw [hεeq]; rfl
      have hev := S.cC_usc (S.exists_off.choose, -ε)
      rw [hc] at hev
      obtain ⟨U, hUsub, hUopen, hxU⟩ := eventually_nhds_iff.1 hev
      have hW : IsOpen ((QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' U) :=
        QuotientAddGroup.isOpenMap_coe _ hUopen
      have hWpos : 0 < ν ((QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' U) :=
        hW.measure_pos ν ⟨_, ⟨_, hxU, rfl⟩⟩
      have hWsub : (QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' U ⊆ Mᶜ := by
        rintro _ ⟨y, hy, rfl⟩ h
        have h1 := hUsub y hy
        simp only [hM, Set.mem_setOf_eq, cX_mk] at h
        omega
      exact hWpos.ne' (measure_mono_null hWsub h0)
  have hprod : (μ.prod (volume : Measure ℝ)) {x : T × ℝ | d + 1 ≤ S.cC x} = 0 :=
    hν2 M hMc.measurableSet hMnull
  have hμnull : μ {z | d < S.degree z} = 0 := S.degree_gt_null_of_cC_null μ d hprod
  exact (Measure.absolutelyContinuous_isAddHaarMeasure μ1 μ) hμnull

/-- Generic degree one gives degree one at every frontier-free point. -/
theorem degree_one_off_of_generic (hgen : S.genericDegree = 1) : ∀ y ∈ S.Off, S.degree y = 1 :=
  fun y hy => (S.degree_eq_generic hy).trans hgen

/-- **Null overlaps** (`hinter`): when the generic degree is one, distinct translated tiles
overlap in a Haar-null set. -/
theorem overlap_null_of_generic_one (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (hgen : S.genericDegree = 1) (μ : Measure T) [μ.IsAddHaarMeasure] :
    ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0 := by
  intro p hp p' hp' hne
  refine measure_mono_null ?_ (hgen ▸ S.degree_gt_generic_null P hdense μ)
  intro z hz
  show 1 < S.degree z
  have hsub : ({p, p'} : Set (Q × B)) ⊆ S.cov z := by
    intro q hq
    rcases hq with rfl | rfl
    · exact ⟨hp, hz.1⟩
    · exact ⟨hp', hz.2⟩
  have h2 : ({p, p'} : Set (Q × B)).ncard = 2 := Set.ncard_pair hne
  have := Set.ncard_le_ncard hsub (S.cov_finite z)
  unfold degree
  omega

/-- Frontiers are null when the generic degree is one. -/
theorem frontier_null_of_generic_one (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (hgen : S.genericDegree = 1) (μ : Measure T) [μ.IsAddHaarMeasure] (b : B) :
    μ (frontier (S.tile b)) = 0 :=
  S.frontier_null μ (S.overlap_null_of_generic_one P hdense hgen μ) b

/-- Upper semicontinuity of the covering degree. -/
theorem degree_usc (z : T) : ∀ᶠ z' in 𝓝 z, S.degree z' ≤ S.degree z := by
  classical
  obtain ⟨K, hK⟩ := S.tile_bound
  set F : Set (Q × B) := {p | p ∈ S.Gam ∧ ‖S.γ p.1‖ ≤ ‖z‖ + 1 + K} with hF
  have hFfin : F.Finite := by
    refine ((S.slab (max (‖z‖ + 1 + K) (∑ c, S.w c))).prod Set.finite_univ).subset ?_
    intro p hp
    obtain ⟨⟨h0, h1⟩, h2⟩ := hp
    refine ⟨⟨h2.trans (le_max_left _ _), ?_⟩, trivial⟩
    rw [abs_of_nonneg h0]
    exact (h1.le.trans (S.w_le_sum _)).trans (le_max_right _ _)
  have hball : ∀ᶠ z' in 𝓝 z, dist z' z < 1 := Metric.ball_mem_nhds z one_pos
  have hF' : ∀ z', dist z' z < 1 → S.cov z' ⊆ F := by
    intro z' hz' p hp
    obtain ⟨hpG, hmem⟩ := hp
    refine ⟨hpG, ?_⟩
    have h1 := hK _ _ hmem
    have hd : ‖z' - z‖ < 1 := by rw [← dist_eq_norm]; exact hz'
    have a1 : ‖z'‖ ≤ ‖z‖ + ‖z' - z‖ := by
      calc ‖z'‖ = ‖z + (z' - z)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖z' - z‖ := norm_add_le _ _
    calc ‖S.γ p.1‖ = ‖z' - (z' - S.γ p.1)‖ := by congr 1; abel
      _ ≤ ‖z'‖ + ‖z' - S.γ p.1‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + 1 + K := by linarith
  have hall : ∀ᶠ z' in 𝓝 z, ∀ p ∈ F, z' - S.γ p.1 ∈ S.tile p.2 → z - S.γ p.1 ∈ S.tile p.2 := by
    rw [Filter.eventually_all_finite hFfin]
    intro p _
    by_cases hin : z - S.γ p.1 ∈ S.tile p.2
    · exact Filter.Eventually.of_forall fun _ _ => hin
    · have hcont : Continuous (fun z' : T => z' - S.γ p.1) := continuous_id.sub continuous_const
      filter_upwards [hcont.continuousAt.eventually
        ((S.tile_compact _).isClosed.isOpen_compl.mem_nhds hin)] with z' hz' h
      exact absurd h hz'
  filter_upwards [hball, hall] with z' hz'b hz'a
  unfold degree
  refine Set.ncard_le_ncard (fun p hp => ?_) (S.cov_finite z)
  exact ⟨hp.1, hz'a p (hF' z' hz'b hp) hp.2⟩

/-- Every point is covered at least once. -/
theorem one_le_degree (z : T) : 1 ≤ S.degree z := by
  obtain ⟨q, b, h0, h1, hz⟩ := S.cover z
  have hmem : (q, b) ∈ S.cov z := ⟨⟨h0, h1⟩, hz⟩
  exact (Set.ncard_pos (S.cov_finite z)).2 ⟨_, hmem⟩

/-- **The generic degree is the minimal degree** (the coincidence rank is the least fibre size):
every point is covered at least `genericDegree` times. -/
theorem genericDegree_le_degree (z : T) : S.genericDegree ≤ S.degree z := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (S.degree_usc z)
  obtain ⟨y, hyOff, hyU⟩ := S.Off_gδ_dense.2.exists_mem_open hUo ⟨z, hzU⟩
  have h1 := hU y hyU
  rw [S.degree_eq_generic hyOff] at h1
  omega

/-- **Multiplicity one is a single point covered once.** -/
theorem genericDegree_eq_one_iff : S.genericDegree = 1 ↔ ∃ z : T, S.degree z = 1 := by
  constructor
  · intro h
    exact ⟨S.exists_off.choose, (S.degree_eq_generic S.exists_off.choose_spec).trans h⟩
  · rintro ⟨z, hz⟩
    have h1 := S.genericDegree_le_degree z
    have h2 : 1 ≤ S.genericDegree := by
      rw [← S.degree_eq_generic S.exists_off.choose_spec]
      exact S.one_le_degree _
    omega

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry

#print axioms Foundations.Substitutions.Geometry.SelfReplicatingTiling.genericDegree_eq_one_iff
