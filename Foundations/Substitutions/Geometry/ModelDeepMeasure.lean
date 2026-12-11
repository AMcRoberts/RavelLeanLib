import Foundations.Substitutions.Geometry.ModelDeepPoints
import Foundations.Substitutions.Geometry.CompactModelHaar
import Foundations.Substitutions.Geometry.SeparatedHits

/-! # Almost every point is deep

Level-`k` supertile boundaries of a point are `λ^k w_min`-separated and move with the flow.  By
flow invariance of the folded measure and Tonelli, the set of points having a level-`k` boundary in
`(-L, L]` has measure at most `2L / (λ^k w_min)` times the covolume; letting `k → ∞`, almost every
point has, for every `L`, a supertile containing `[-L, L]`. -/
namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations.FiniteAdelicCarrier.Executable

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- The ambient tiling statement: tiles of an ambient-regular point partition `ℝ`. -/
theorem ambientTiling (hdeg : ∀ y ∈ S.Off, S.degree y = 1) {x : T × ℝ} (hx : S.AmbientRegular x) :
    (∀ h : ℝ, ∃ r ∈ S.ambientTileSet x, h ∈ S.tileInterval r) ∧
    (∀ r ∈ S.ambientTileSet x, ∀ r' ∈ S.ambientTileSet x, r ≠ r' →
      Disjoint (S.tileInterval r) (S.tileInterval r')) :=
  S.compactTiling hdeg (x := QuotientAddGroup.mk x) hx

/-- Tiles always cover the line (no regularity needed). -/
theorem ambient_cover (x : T × ℝ) (h : ℝ) : ∃ r ∈ S.ambientTileSet x, h ∈ S.tileInterval r := by
  obtain ⟨⟨q, b⟩, hq, hh⟩ := S.modelTile_cover x.1 (h - x.2)
  refine ⟨(-S.v q + x.2, b), ⟨q, hq, rfl⟩, ?_⟩
  simp only [modelInterval, Set.mem_Ico] at hh
  simp only [tileInterval, Set.mem_Ico]
  constructor <;> linarith [hh.1, hh.2]

/-- Closed form of the deflation iterate. -/
theorem deflateIter_eq : ∀ (k : ℕ) (x : T × ℝ),
    S.deflateIter k x = ((⇑S.Φ.symm)^[k] x.1, x.2 / S.lam ^ k)
  | 0, x => by simp [deflateIter]
  | k + 1, x => by
    simp only [deflateIter]
    rw [deflateIter_eq k (S.deflate x)]
    simp only [deflate, Function.iterate_succ_apply, pow_succ]
    congr 1
    field_simp

theorem gamma_A_symm (q : Q) : S.γ (S.A.symm q) = S.Φ.symm (S.γ q) := by
  apply S.Φ.injective
  rw [← S.A_γ, S.A.apply_symm_apply, S.Φ.apply_symm_apply]

theorem v_A_symm (q : Q) : S.v (S.A.symm q) = S.v q / S.lam := by
  have h := S.A_v (S.A.symm q)
  rw [S.A.apply_symm_apply] at h
  have := S.lam_pos
  field_simp
  linarith

/-- Deflation commutes with lattice translation (up to `A⁻¹`). -/
theorem deflate_add_lattice (x : T × ℝ) (q : Q) :
    S.deflate (x + S.g q) = S.deflate x + S.g (S.A.symm q) := by
  ext
  · simp [deflate, g, gamma_A_symm]
  · simp only [deflate, g, Prod.snd_add, AddMonoidHom.prod_apply, v_A_symm]; ring

theorem deflateIter_add_lattice : ∀ (k : ℕ) (x : T × ℝ) (q : Q),
    ∃ q' : Q, S.deflateIter k (x + S.g q) = S.deflateIter k x + S.g q'
  | 0, x, q => ⟨q, rfl⟩
  | k + 1, x, q => by
    simp only [deflateIter]
    rw [S.deflate_add_lattice]
    exact deflateIter_add_lattice k (S.deflate x) (S.A.symm q)

theorem deflateIter_add_time (k : ℕ) (x : T × ℝ) (t : ℝ) :
    S.deflateIter k ((0, t) + x) = (0, t / S.lam ^ k) + S.deflateIter k x := by
  rw [S.deflateIter_eq, S.deflateIter_eq]
  ext
  · simp
  · simp only [Prod.snd_add]; ring

/-- Points with a level-`k` supertile boundary in `(-L, L]`. -/
def hitSet (k : ℕ) (L : ℝ) : Set (T × ℝ) :=
  {y | ∃ r ∈ S.ambientTileSet (S.deflateIter k y), S.lam ^ k * (r.1 + S.w r.2) ∈ Set.Ioc (-L) L}

/-- Level-`k` supertile boundaries of a point. -/
def boundaries (k : ℕ) (x : T × ℝ) : Set ℝ :=
  (fun r : ℝ × B => S.lam ^ k * (r.1 + S.w r.2)) '' S.ambientTileSet (S.deflateIter k x)

theorem hitSet_saturated (k : ℕ) (L : ℝ) (x : T × ℝ) (q : Q) :
    x + S.g q ∈ S.hitSet k L ↔ x ∈ S.hitSet k L := by
  obtain ⟨q', hq'⟩ := S.deflateIter_add_lattice k x q
  simp only [hitSet, Set.mem_setOf_eq, hq', S.ambientTileSet_add_lattice]

theorem mem_hitSet_add_time (k : ℕ) (L : ℝ) (x : T × ℝ) (t : ℝ) :
    x + (0, t) ∈ S.hitSet k L ↔ ∃ β ∈ S.boundaries k x, β + t ∈ Set.Ioc (-L) L := by
  have hk : S.lam ^ k ≠ 0 := pow_ne_zero _ S.lam_pos.ne'
  simp only [hitSet, boundaries, Set.mem_setOf_eq, Set.mem_image]
  rw [add_comm x, S.deflateIter_add_time, S.ambientTileSet_add_time]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hmem⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    convert hmem using 1
    field_simp
    ring
  · rintro ⟨_, ⟨r, hr, rfl⟩, hmem⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    convert hmem using 1
    field_simp
    ring

/-- At a point whose deflation is regular, level-`k` boundaries are `λ^k δ`-separated for any
`δ` below every window height. -/
theorem boundaries_separated (hdeg : ∀ y ∈ S.Off, S.degree y = 1) (k : ℕ) {x : T × ℝ}
    (hx : S.AmbientRegular (S.deflateIter k x)) {δ : ℝ} (hδ : ∀ b, δ ≤ S.w b) :
    Separated (S.lam ^ k * δ) (S.boundaries k x) := by
  have hk : 0 < S.lam ^ k := pow_pos S.lam_pos k
  rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ hne
  have hrr : r ≠ r' := by rintro rfl; exact hne rfl
  have hdisj := (S.ambientTiling hdeg hx).2 r hr r' hr' hrr
  -- right endpoints of disjoint intervals are at least one length apart
  have key : ∀ u u' : ℝ × B, Disjoint (S.tileInterval u) (S.tileInterval u') →
      u.1 + S.w u.2 < u'.1 + S.w u'.2 → δ ≤ (u'.1 + S.w u'.2) - (u.1 + S.w u.2) := by
    intro u u' hd hlt
    have hu' : u.1 + S.w u.2 ≤ u'.1 := by
      by_contra hc
      push Not at hc
      have hw := S.w_pos u'.2
      have hw' := S.w_pos u.2
      -- the point `max u.1 u'.1` lies in both intervals
      have h1 : max u.1 u'.1 ∈ S.tileInterval u := by
        refine ⟨le_max_left _ _, ?_⟩
        rcases le_total u.1 u'.1 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have h2 : max u.1 u'.1 ∈ S.tileInterval u' := by
        refine ⟨le_max_right _ _, ?_⟩
        rcases le_total u.1 u'.1 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      exact Set.disjoint_left.mp hd h1 h2
    linarith [hδ u'.2]
  rcases lt_trichotomy (r.1 + S.w r.2) (r'.1 + S.w r'.2) with hlt | heq | hgt
  · have := key r r' hdisj hlt
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  · exact absurd (by simp only [heq]) hne
  · have := key r' r hdisj.symm hgt
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  (μ : Measure T) [μ.IsAddHaarMeasure]

theorem hitSet_eq (k : ℕ) (L : ℝ) :
    S.hitSet k L = ⋃ q : Q, ⋃ b : B,
      ({y : T × ℝ | (⇑S.Φ.symm)^[k] y.1 - S.γ q ∈ S.tile b} ∩
        {y | S.lam ^ k * (-S.v q + y.2 / S.lam ^ k + S.w b) ∈ Set.Ioc (-L) L}) := by
  ext y
  simp only [hitSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, S.deflateIter_eq]
  constructor
  · rintro ⟨r, ⟨q, hq, hr⟩, hmem⟩
    refine ⟨q, r.2, hq, ?_⟩
    rw [← hr]; exact hmem
  · rintro ⟨q, b, hq, hmem⟩
    exact ⟨(-S.v q + y.2 / S.lam ^ k, b), ⟨q, hq, rfl⟩, hmem⟩

theorem hitSet_measurable (k : ℕ) (L : ℝ) : MeasurableSet (S.hitSet k L) := by
  rw [S.hitSet_eq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun b => ?_
  refine MeasurableSet.inter ?_ ?_
  · have hc : Continuous (fun y : T × ℝ => (⇑S.Φ.symm)^[k] y.1 - S.γ q) :=
      ((S.Φ_cont'.iterate k).comp continuous_fst).sub continuous_const
    exact ((S.tile_compact b).isClosed.preimage hc).measurableSet
  · have hc : Measurable (fun y : T × ℝ => S.lam ^ k * (-S.v q + y.2 / S.lam ^ k + S.w b)) := by
      fun_prop
    exact hc measurableSet_Ioc

/-- Saturated sets are unions of cosets. -/
theorem preimage_image_mk_of_saturated {Es : Set (T × ℝ)}
    (hsat : ∀ x (q : Q), x + S.g q ∈ Es ↔ x ∈ Es) :
    (QuotientAddGroup.mk ⁻¹' (QuotientAddGroup.mk '' Es : Set S.CompactModel)) = Es := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h : -y + x ∈ S.returnLattice := QuotientAddGroup.eq.mp hxy
    obtain ⟨q, hq⟩ := h
    have : x = y + S.g q := by rw [hq]; abel
    rw [this]; exact (hsat y q).2 hy
  · intro hx; exact ⟨x, hx, rfl⟩

/-- **Flow invariance of the fundamental-domain measure of saturated sets.** -/
theorem measure_inter_shift {F : Set (T × ℝ)} (hFm : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    {Es : Set (T × ℝ)} (hEm : MeasurableSet Es) (hsat : ∀ x (q : Q), x + S.g q ∈ Es ↔ x ∈ Es)
    (t : ℝ) :
    (μ.prod volume) (F ∩ {x | x + (0, t) ∈ Es}) = (μ.prod volume) (F ∩ Es) := by
  haveI := S.foldedMeasure_isAddLeftInvariant μ F hFm huniq
  set A : Set S.CompactModel := QuotientAddGroup.mk '' Es with hA
  have hpre : QuotientAddGroup.mk ⁻¹' A = Es := S.preimage_image_mk_of_saturated hsat
  have hAm : MeasurableSet A := by
    rw [measurableSet_quotient]; exact hpre ▸ hEm
  set τ : S.CompactModel := QuotientAddGroup.mk ((0, t) : T × ℝ)
  have hpreB : QuotientAddGroup.mk ⁻¹' ((fun ω => τ + ω) ⁻¹' A) = {x | x + (0, t) ∈ Es} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [← QuotientAddGroup.mk_add, ← Set.mem_preimage, hpre, add_comm]
  have hBm : MeasurableSet ((fun ω => τ + ω) ⁻¹' A) := by
    rw [measurableSet_quotient]
    change MeasurableSet (QuotientAddGroup.mk ⁻¹' ((fun ω => τ + ω) ⁻¹' A))
    rw [hpreB]
    exact hEm.preimage (measurable_add_const _)
  have h1 : S.foldedMeasure μ F A = (μ.prod volume) (F ∩ Es) := by
    rw [foldedMeasure, Measure.map_apply measurable_quotient_mk'' hAm,
      Measure.restrict_apply (measurable_quotient_mk'' hAm)]
    change (μ.prod volume) (QuotientAddGroup.mk ⁻¹' A ∩ F) = _
    rw [hpre, Set.inter_comm]
  have h2 : S.foldedMeasure μ F ((fun ω => τ + ω) ⁻¹' A) =
      (μ.prod volume) (F ∩ {x | x + (0, t) ∈ Es}) := by
    rw [foldedMeasure, Measure.map_apply measurable_quotient_mk'' hBm,
      Measure.restrict_apply (measurable_quotient_mk'' hBm)]
    change (μ.prod volume) (QuotientAddGroup.mk ⁻¹' ((fun ω => τ + ω) ⁻¹' A) ∩ F) = _
    rw [hpreB, Set.inter_comm]
  rw [← h1, ← h2, measure_preimage_add]

/-- **Averaging.**  Slice bounds over a time window bound the fundamental-domain measure. -/
theorem measure_inter_le_of_slices {F : Set (T × ℝ)} (hFm : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    {Es : Set (T × ℝ)} (hEm : MeasurableSet Es) (hsat : ∀ x (q : Q), x + S.g q ∈ Es ↔ x ∈ Es)
    {R : ℝ} (hR : 0 ≤ R) (c : ENNReal)
    (hslice : ∀ᵐ x ∂(μ.prod volume), volume {t ∈ Set.Icc 0 R | x + (0, t) ∈ Es} ≤ c) :
    ENNReal.ofReal R * (μ.prod volume) (F ∩ Es) ≤ c * (μ.prod volume) F := by
  set ν : Measure (T × ℝ) := μ.prod (volume : Measure ℝ) with hν
  set W : Set (ℝ × (T × ℝ)) := {p | p.1 ∈ Set.Icc 0 R ∧ p.2 ∈ F ∧ p.2 + (0, p.1) ∈ Es} with hW
  have hcont : Continuous (fun p : ℝ × (T × ℝ) => p.2 + ((0 : T), p.1)) := by fun_prop
  have hWm : MeasurableSet W :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((hFm.preimage measurable_snd).inter (hEm.preimage hcont.measurable))
  have hleft : ((volume : Measure ℝ).prod ν) W = ENNReal.ofReal R * ν (F ∩ Es) := by
    rw [Measure.prod_apply hWm]
    have hsl : ∀ t : ℝ, ν (Prod.mk t ⁻¹' W) =
        Set.indicator (Set.Icc 0 R) (fun _ => ν (F ∩ Es)) t := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 R
      · rw [Set.indicator_of_mem ht, ← S.measure_inter_shift μ hFm huniq hEm hsat t]
        congr 1
        ext x
        simp only [hW, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_inter_iff]
        exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨ht, h.1, h.2⟩⟩
      · rw [Set.indicator_of_notMem ht]
        have : Prod.mk t ⁻¹' W = ∅ := by
          ext x
          simp only [hW, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => ht h.1
        rw [this, measure_empty]
    simp_rw [hsl]
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, mul_comm]
  have hright : ((volume : Measure ℝ).prod ν) W ≤ c * ν F := by
    rw [Measure.prod_apply_symm hWm]
    calc ∫⁻ x, volume ((fun t => (t, x)) ⁻¹' W) ∂ν
        ≤ ∫⁻ x, Set.indicator F (fun _ => c) x ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [hslice] with x hx
          by_cases hxF : x ∈ F
          · rw [Set.indicator_of_mem hxF]
            refine le_trans (measure_mono ?_) hx
            intro t ht; exact ⟨ht.1, ht.2.2⟩
          · rw [Set.indicator_of_notMem hxF]
            have : (fun t => (t, x)) ⁻¹' W = ∅ := by ext t; simp [hW, hxF]
            rw [this, measure_empty]
      _ = c * ν F := lintegral_indicator_const hFm c
  rw [← hleft]; exact hright

/-- `Φ⁻¹` as a continuous additive automorphism. -/
def phiSymmEquiv : T ≃ₜ+ T where
  toAddEquiv := S.Φ.symm
  continuous_toFun := S.Φ_cont'
  continuous_invFun := S.Φ_cont

/-- Preimages of Haar-null sets under `Φ⁻ᵏ` are null. -/
theorem measure_preimage_phiSymm_iter_null {N : Set T} (hN : μ N = 0) (k : ℕ) :
    μ ((⇑S.Φ.symm)^[k] ⁻¹' N) = 0 := by
  induction k generalizing N with
  | zero => simpa using hN
  | succ k ih =>
    rw [Function.iterate_succ, Set.preimage_comp]
    have h1 : μ ((⇑S.Φ.symm)^[k] ⁻¹' N) = 0 := ih hN
    have hmap : (μ.map (S.phiSymmEquiv)) ≪ μ :=
      Measure.absolutelyContinuous_isAddHaarMeasure _ _
    have h2 : (μ.map (S.phiSymmEquiv)) ((⇑S.Φ.symm)^[k] ⁻¹' N) = 0 := hmap h1
    refine nonpos_iff_eq_zero.mp (le_trans (Measure.le_map_apply ?_ _) h2.le)
    exact (S.phiSymmEquiv.continuous).measurable.aemeasurable

/-- Almost every point is regular after `k` deflations. -/
theorem ae_regular_deflateIter
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) (k : ℕ) :
    ∀ᵐ x ∂(μ.prod volume), S.AmbientRegular (S.deflateIter k x) := by
  have hT : ∀ᵐ z ∂μ, ∀ q : Q, z + S.γ q ∈ S.Off := S.ae_regular μ hinter
  have hTk : ∀ᵐ z ∂μ, ∀ q : Q, (⇑S.Φ.symm)^[k] z + S.γ q ∈ S.Off := by
    rw [ae_iff] at hT ⊢
    exact S.measure_preimage_phiSymm_iter_null μ hT k
  have := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae hTk
  filter_upwards [this] with x hx q
  rw [S.deflateIter_eq]
  exact hx q

/-- A positive lower bound for the window heights. -/
theorem exists_w_lower : ∃ δ : ℝ, 0 < δ ∧ ∀ b, δ ≤ S.w b := by
  classical
  by_cases hB : Nonempty B
  · obtain ⟨b0, -, hb0⟩ := Finset.exists_min_image Finset.univ S.w ⟨Classical.arbitrary B, Finset.mem_univ _⟩
    exact ⟨S.w b0, S.w_pos b0, fun b => hb0 b (Finset.mem_univ b)⟩
  · exact ⟨1, one_pos, fun b => absurd ⟨b⟩ hB⟩

/-- The deep-point estimate for one level. -/
theorem measure_inter_hitSet_le (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0)
    {F : Set (T × ℝ)} (hFm : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    (hFfin : (μ.prod volume) F ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hδw : ∀ b, δ ≤ S.w b)
    (k : ℕ) {L : ℝ} (hL : 0 < L) :
    (μ.prod volume) (F ∩ S.hitSet k L) ≤
      ENNReal.ofReal (2 * L / (S.lam ^ k * δ)) * (μ.prod volume) F := by
  set ν : Measure (T × ℝ) := μ.prod (volume : Measure ℝ) with hν
  have hk : 0 < S.lam ^ k * δ := mul_pos (pow_pos S.lam_pos k) hδ
  have hsat : ∀ x (q : Q), x + S.g q ∈ S.hitSet k L ↔ x ∈ S.hitSet k L := S.hitSet_saturated k L
  -- the bound for every window length `R`
  have hR : ∀ R : ℝ, 0 < R → ENNReal.ofReal R * ν (F ∩ S.hitSet k L) ≤
      ENNReal.ofReal (2 * L * ((R + 2 * L) / (S.lam ^ k * δ) + 1)) * ν F := by
    intro R hR
    refine S.measure_inter_le_of_slices μ hFm huniq (S.hitSet_measurable k L) hsat hR.le _ ?_
    filter_upwards [S.ae_regular_deflateIter μ hinter k] with x hx
    have hsep := S.boundaries_separated hdeg k hx hδw
    have hset : {t ∈ Set.Icc 0 R | x + (0, t) ∈ S.hitSet k L} =
        {t ∈ Set.Icc 0 R | ∃ β ∈ S.boundaries k x, β + t ∈ Set.Ioc (-L) L} := by
      ext t; simp only [Set.mem_setOf_eq, S.mem_hitSet_add_time]
    rw [hset]
    exact hitTimes_volume_le hk hL hR.le hsep
  -- pass to the limit `R → ∞` in real numbers
  have hle : ν (F ∩ S.hitSet k L) ≤ ν F := measure_mono Set.inter_subset_left
  have hafin : ν (F ∩ S.hitSet k L) ≠ ⊤ := ne_top_of_le_ne_top hFfin hle
  set a := (ν (F ∩ S.hitSet k L)).toReal
  set bF := (ν F).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ bF := ENNReal.toReal_nonneg
  have hreal : ∀ R : ℝ, 0 < R → R * a ≤ (2 * L * ((R + 2 * L) / (S.lam ^ k * δ) + 1)) * bF := by
    intro R hRpos
    have h := hR R hRpos
    have hpos : 0 ≤ 2 * L * ((R + 2 * L) / (S.lam ^ k * δ) + 1) := by positivity
    rw [← ENNReal.ofReal_toReal hafin, ← ENNReal.ofReal_toReal hFfin,
      ← ENNReal.ofReal_mul hRpos.le, ← ENNReal.ofReal_mul hpos,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  have hlim : a ≤ 2 * L / (S.lam ^ k * δ) * bF := by
    by_contra hc
    push Not at hc
    set c1 := 2 * L / (S.lam ^ k * δ)
    set c2 := 2 * L * (2 * L / (S.lam ^ k * δ) + 1)
    have hgap : 0 < a - c1 * bF := by linarith
    obtain ⟨R, hRgt⟩ := exists_gt (c2 * bF / (a - c1 * bF))
    have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by positivity) hgap.le) hRgt
    have h := hreal R hRpos
    have hexp : 2 * L * ((R + 2 * L) / (S.lam ^ k * δ) + 1) = c1 * R + c2 := by
      simp only [c1, c2]; field_simp; ring
    rw [hexp] at h
    have : c2 * bF < R * (a - c1 * bF) := by
      rw [div_lt_iff₀ hgap] at hRgt; linarith
    nlinarith
  calc ν (F ∩ S.hitSet k L) = ENNReal.ofReal a := (ENNReal.ofReal_toReal hafin).symm
    _ ≤ ENNReal.ofReal (2 * L / (S.lam ^ k * δ) * bF) := ENNReal.ofReal_le_ofReal hlim
    _ = ENNReal.ofReal (2 * L / (S.lam ^ k * δ)) * ν F := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hFfin]

/-- Deepness is invariant under return-lattice translation. -/
theorem isDeep_add_lattice (y : T × ℝ) (q : Q) : S.IsDeep (y + S.g q) ↔ S.IsDeep y := by
  have h : ∀ k, S.ambientTileSet (S.deflateIter k (y + S.g q)) =
      S.ambientTileSet (S.deflateIter k y) := by
    intro k
    obtain ⟨q', hq'⟩ := S.deflateIter_add_lattice k y q
    rw [hq', S.ambientTileSet_add_lattice]
  simp only [IsDeep, h]

/-- A point that is not deep lies, for some integer `L`, in every level-`k` hitting set. -/
theorem not_deep_subset :
    {y : T × ℝ | ¬ S.IsDeep y} ⊆ ⋃ L : ℕ, ⋂ k : ℕ, S.hitSet k ((L : ℝ) + 1) := by
  intro y hy
  simp only [IsDeep, not_forall, not_exists, not_and, Set.mem_setOf_eq] at hy
  obtain ⟨L0, hL0⟩ := hy
  set L : ℝ := (⌈L0⌉₊ : ℝ) + 1 with hLdef
  have hL0L : L0 < L := by
    have := Nat.le_ceil L0
    linarith
  have hLpos : 0 < L := by positivity
  refine Set.mem_iUnion.2 ⟨⌈L0⌉₊, Set.mem_iInter.2 fun k => ?_⟩
  have hk : 0 < S.lam ^ k := pow_pos S.lam_pos k
  obtain ⟨r, hr, h1, h2⟩ := S.ambient_cover (S.deflateIter k y) (-L / S.lam ^ k)
  refine ⟨r, hr, ?_, ?_⟩
  · -- right end beyond `-L`
    have : -L < S.lam ^ k * (r.1 + S.w r.2) := by
      rw [div_lt_iff₀ hk] at h2; linarith
    exact this
  · -- otherwise `r` would contain `[-L0, L0]`
    by_contra hc
    push Not at hc
    have hleft : S.lam ^ k * r.1 ≤ -L0 := by
      rw [le_div_iff₀ hk] at h1; linarith
    exact absurd (hL0 k r hr hleft) (by push Not; linarith)

/-- **Almost every ambient point is deep.** -/
theorem ae_isDeep (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) :
    ∀ᵐ y ∂(μ.prod volume), S.IsDeep y := by
  set ν : Measure (T × ℝ) := μ.prod (volume : Measure ℝ) with hν
  obtain ⟨F, hFm, huniq, K, hK, hFK⟩ := S.exists_fundamentalDomain_returnLattice
  have hFfin : ν F ≠ ⊤ := ne_top_of_le_ne_top (hK.measure_lt_top).ne (measure_mono hFK)
  obtain ⟨δ, hδ, hδw⟩ := S.exists_w_lower
  -- the fundamental-domain part of each `⋂ₖ hitSet` is null
  have hnull : ∀ L : ℕ, ν (F ∩ ⋂ k : ℕ, S.hitSet k ((L : ℝ) + 1)) = 0 := by
    intro L
    have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    refine le_antisymm ?_ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    -- choose `k` with `2(L+1)/(λ^k δ) · ν F < ε`
    have hlim : Filter.Tendsto (fun k : ℕ => 2 * ((L : ℝ) + 1) / (S.lam ^ k * δ) * (ν F).toReal)
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun k : ℕ => (S.lam ^ k)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt S.lam_gt)
      have := hpow.const_mul (2 * ((L : ℝ) + 1) / δ * (ν F).toReal)
      simp only [mul_zero] at this
      refine this.congr fun k => ?_
      field_simp
    obtain ⟨k, hkε⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε by exact_mod_cast hε))).exists
    calc ν (F ∩ ⋂ k : ℕ, S.hitSet k ((L : ℝ) + 1))
        ≤ ν (F ∩ S.hitSet k ((L : ℝ) + 1)) :=
          measure_mono (Set.inter_subset_inter_right _ (Set.iInter_subset _ k))
      _ ≤ ENNReal.ofReal (2 * ((L : ℝ) + 1) / (S.lam ^ k * δ)) * ν F :=
          S.measure_inter_hitSet_le μ hdeg hinter hFm huniq hFfin hδ hδw k hL
      _ = ENNReal.ofReal (2 * ((L : ℝ) + 1) / (S.lam ^ k * δ) * (ν F).toReal) := by
          rw [ENNReal.ofReal_mul (div_nonneg (by positivity)
            (mul_pos (pow_pos S.lam_pos k) hδ).le), ENNReal.ofReal_toReal hFfin]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hkε.le
      _ = (ε : ENNReal) := ENNReal.ofReal_coe_nnreal
      _ ≤ 0 + (ε : ENNReal) := by rw [zero_add]
  -- hence the non-deep part of the fundamental domain is null
  have hFnd : ν (F ∩ {y | ¬ S.IsDeep y}) = 0 := by
    refine measure_mono_null (Set.inter_subset_inter_right F S.not_deep_subset) ?_
    rw [Set.inter_iUnion]
    exact measure_iUnion_null hnull
  -- and the non-deep set is covered by lattice translates of that part
  rw [ae_iff]
  have hcov : {y | ¬ S.IsDeep y} ⊆
      ⋃ g : S.returnLattice, (fun x => x + -(g : T × ℝ)) '' (F ∩ {y | ¬ S.IsDeep y}) := by
    intro y hy
    obtain ⟨g, hg, -⟩ := huniq y
    refine Set.mem_iUnion.2 ⟨g, (g : T × ℝ) + y, ⟨hg, ?_⟩, by abel⟩
    obtain ⟨q, hq⟩ := g.property
    have : (g : T × ℝ) + y = y + S.g q := by rw [← hq]; abel
    simp only [Set.mem_setOf_eq, this, S.isDeep_add_lattice]
    exact hy
  refine measure_mono_null hcov (measure_iUnion_null fun g => ?_)
  rw [Set.image_add_right, measure_preimage_add_right]
  exact hFnd

/-- **Legality almost everywhere.**  For almost every ambient point, its tiles partition the line
and every finite run of consecutive tiles spells a word of the presented substitution's language. -/
theorem ae_tiling_and_legal (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) :
    ∀ᵐ y ∂(μ.prod volume),
      (∀ h : ℝ, ∃ r ∈ S.ambientTileSet y, h ∈ S.tileInterval r) ∧
      (∀ r ∈ S.ambientTileSet y, ∀ r' ∈ S.ambientTileSet y, r ≠ r' →
        Disjoint (S.tileInterval r) (S.tileInterval r')) ∧
      ∀ (I : S.IndexedRun (S.ambientTileSet y)) (i : ℤ) (n : ℕ),
        P.Legal ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) := by
  filter_upwards [S.ae_regular_deflateIter μ hinter 0, S.ae_isDeep μ hdeg hinter] with y hreg hdeep
  have hreg' : S.AmbientRegular y := hreg
  obtain ⟨hcov, hdisj⟩ := S.ambientTiling hdeg hreg'
  exact ⟨hcov, hdisj, fun I i n => P.legal_of_deep hdisj hdeep I i n⟩

/-- **The exact good set**: regular (every lattice translate off every tile frontier) and deep
(every window inside a supertile at some level).  Defined pointwise; no measure is involved. -/
def Good (y : T × ℝ) : Prop := S.AmbientRegular y ∧ S.IsDeep y

/-- **Pointwise**: at every good point the tiles partition the line exactly and every finite run of
tiles is a legal word.  No measure enters this statement or its proof. -/
theorem good_tiling_and_legal (P : S.Presentation) (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    {y : T × ℝ} (hy : S.Good y) :
    (∀ h : ℝ, ∃ r ∈ S.ambientTileSet y, h ∈ S.tileInterval r) ∧
    (∀ r ∈ S.ambientTileSet y, ∀ r' ∈ S.ambientTileSet y, r ≠ r' →
      Disjoint (S.tileInterval r) (S.tileInterval r')) ∧
    ∀ (I : S.IndexedRun (S.ambientTileSet y)) (i : ℤ) (n : ℕ),
      P.Legal ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) := by
  obtain ⟨hcov, hdisj⟩ := S.ambientTiling hdeg hy.1
  exact ⟨hcov, hdisj, fun I i n => P.legal_of_deep hdisj hy.2 I i n⟩

/-- **The exceptional set is null**: the complement of the good set has measure zero. -/
theorem good_compl_null (hdeg : ∀ y ∈ S.Off, S.degree y = 1)
    (hinter : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' → μ (S.gamTile p ∩ S.gamTile p') = 0) :
    (μ.prod volume) {y | ¬ S.Good y} = 0 := by
  have h : ∀ᵐ y ∂(μ.prod volume), S.Good y := by
    filter_upwards [S.ae_regular_deflateIter μ hinter 0, S.ae_isDeep μ hdeg hinter] with y h1 h2
    exact ⟨h1, h2⟩
  rwa [ae_iff] at h

theorem good_add_lattice (y : T × ℝ) (q : Q) : S.Good (y + S.g q) ↔ S.Good y := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (S.isDeep_add_lattice y q).1 h2⟩
    have := S.ambientRegular_add_lattice h1 (-q)
    simpa [add_assoc] using this
  · rintro ⟨h1, h2⟩
    exact ⟨S.ambientRegular_add_lattice h1 q, (S.isDeep_add_lattice y q).2 h2⟩

theorem good_add_time (y : T × ℝ) (t : ℝ) : S.Good ((0, t) + y) ↔ S.Good y := by
  have hdeep : ∀ (y : T × ℝ) (t : ℝ), S.IsDeep y → S.IsDeep ((0, t) + y) := by
    intro y t hy L
    obtain ⟨k, r, hr, h1, h2⟩ := hy (L + |t|)
    refine ⟨k, (r.1 + t / S.lam ^ k, r.2), ?_, ?_, ?_⟩
    · rw [S.deflateIter_add_time, S.ambientTileSet_add_time]
      exact ⟨r, hr, rfl⟩
    · have hk : 0 < S.lam ^ k := pow_pos S.lam_pos k
      have : S.lam ^ k * (r.1 + t / S.lam ^ k) = S.lam ^ k * r.1 + t := by field_simp
      rw [this]; linarith [neg_abs_le t, le_abs_self t]
    · have hk : 0 < S.lam ^ k := pow_pos S.lam_pos k
      have : S.lam ^ k * (r.1 + t / S.lam ^ k + S.w r.2) = S.lam ^ k * (r.1 + S.w r.2) + t := by
        field_simp; ring
      rw [this]; linarith [neg_abs_le t, le_abs_self t]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q => by simpa using h1 q, ?_⟩
    have := hdeep _ (-t) h2
    rw [← add_assoc, show ((0, -t) : T × ℝ) + (0, t) = 0 by ext <;> simp, zero_add] at this
    exact this
  · rintro ⟨h1, h2⟩
    exact ⟨S.ambientRegular_add_time h1 t, hdeep y t h2⟩

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
