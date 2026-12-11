import Foundations.Substitutions.Geometry.MultipleTiling
import Foundations.Substitutions.Geometry.SheetCovering

/-! # The degree formula: multiplicity × covolume = Σ_b w_b · μ(R_b)

Stepanov's count (points × multiplicity = degree) for the covering multiplicity of a self-replicating
tiling. The ambient count `cC x = #{(q, b) : x − g q ∈ R_b × [−w_b, 0]}` is the generic degree almost
everywhere on `T × ℝ` (`cC_ae_eq_generic`: the closed superlevel sets `{cX ≥ j}` of the compact-model count
are almost invariant under inflation, hence null or conull; `{cX ≥ d + 1}` misses an open set and
`{cX ≥ d}` contains a positive-measure prism near a frontier-free point). Unfolding `cC` over a fundamental
domain `F` of the return lattice (`lintegral_cC_eq`) gives

  `degree_formula`: genericDegree · (μ × Leb)(F) = Σ_b μ(R_b) · w_b.

The tile measures solve the Perron equations, so they are determined up to one scalar; the multiplicity is
that scalar measured against the covolume.
-/

namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations.FiniteAdelicCarrier.Executable Filter Topology
open scoped ENNReal NNReal

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

omit [DecidableEq E] in
theorem g_injective : Function.Injective S.g := by
  refine (injective_iff_map_eq_zero S.g).2 fun q h => S.inj0 q ?_ ?_
  · simpa [g] using congrArg Prod.fst h
  · simpa [g] using congrArg Prod.snd h

omit [DecidableEq E] in
theorem mem_prism_iff (x : T × ℝ) (q : Q) (b : B) :
    x - S.g q ∈ S.tile b ×ˢ Set.Icc (-S.w b) 0 ↔ (q, b) ∈ S.prismC x := by
  simp only [g, AddMonoidHom.prod_apply, Prod.fst_sub, Prod.snd_sub, Set.mem_prod, Set.mem_Icc, prismC,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]

/-- **The ambient count is the generic degree almost everywhere.** -/
theorem cC_ae_eq_generic (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (μ1 : Measure T) [μ1.IsAddHaarMeasure] :
    ∀ᵐ x ∂(μ1.prod (volume : Measure ℝ)), S.cC x = S.genericDegree := by
  obtain ⟨μ, hμ, κ, hκ0, hκ, -, hbr⟩ := S.exists_haar_branch_null
  have hbad : μ (⋃ i, S.badSet i) = 0 :=
    measure_iUnion_null fun i => S.measure_badSet_null μ κ hκ0 hκ hbr i
  obtain ⟨ν, hνH, hν1, hν2⟩ := S.exists_haarModel μ
  set d := S.genericDegree with hd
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
  -- every superlevel set of the compact-model count is null or conull
  have htriv : ∀ j : ℕ, ν {ω | j ≤ S.cX ω} = 0 ∨ ν {ω | j ≤ S.cX ω}ᶜ = 0 := by
    intro j
    have hMc : IsClosed {ω : S.CompactModel | j ≤ S.cX ω} := S.isClosed_cX_ge j
    have hsub0 : ν ({ω | j ≤ S.cX ω} \ S.modelInflate ⁻¹' {ω | j ≤ S.cX ω}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) hae
      obtain ⟨h1, h2⟩ := hω
      simp only [Set.mem_setOf_eq, Set.mem_preimage, not_le] at h1 h2 ⊢
      omega
    have hinv := symmDiff_null_of_sub_null ν S.modelInflate hmp _ hMc.measurableSet hsub0
    exact closed_inv_trivial S.flowHom S.modelInflate S.flowHom_continuous
      (S.flowHom_denseRange hdense) hmp S.lam S.lam_gt S.modelInflate_flowHom _ hMc hinv
  have hz0 := S.exists_off.choose_spec
  obtain ⟨ε, hε, hεeq⟩ := S.exists_prismC_eq_cov S.exists_off.choose
  -- upper: `{cX ≥ d + 1}` is null
  have hup : ν {ω | d + 1 ≤ S.cX ω} = 0 := by
    rcases htriv (d + 1) with h0 | h0
    · exact h0
    · exfalso
      have hc : S.cC (S.exists_off.choose, -ε) = d := by
        unfold cC; rw [hεeq]; rfl
      have hev := S.cC_usc (S.exists_off.choose, -ε)
      rw [hc] at hev
      obtain ⟨U, hUsub, hUopen, hxU⟩ := eventually_nhds_iff.1 hev
      have hW : IsOpen ((QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' U) :=
        QuotientAddGroup.isOpenMap_coe _ hUopen
      have hWpos : 0 < ν ((QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' U) :=
        hW.measure_pos ν ⟨_, ⟨_, hxU, rfl⟩⟩
      have hWsub : (QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' U ⊆ {ω | d + 1 ≤ S.cX ω}ᶜ := by
        rintro _ ⟨y, hy, rfl⟩ h
        have h1 := hUsub y hy
        simp only [Set.mem_setOf_eq, cX_mk] at h
        omega
      exact hWpos.ne' (measure_mono_null hWsub h0)
  -- lower: `{cX ≥ d}` is conull, since it contains a positive-measure prism
  have hlow : ν {ω | d ≤ S.cX ω}ᶜ = 0 := by
    rcases htriv d with h0 | h0
    · exfalso
      obtain ⟨V, hVsub, hVopen, hzV⟩ := eventually_nhds_iff.1 (S.cov_eventually_eq_of_off hz0)
      have hprism : V ×ˢ Set.Icc (-ε) 0 ⊆
          (QuotientAddGroup.mk ⁻¹' {ω : S.CompactModel | d ≤ S.cX ω} : Set (T × ℝ)) := by
        rintro ⟨z', s⟩ ⟨hz', hs⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, cX_mk]
        have hcov : S.cov S.exists_off.choose ⊆ S.prismC (z', s) := by
          intro p hp
          have hp' : p ∈ S.prismC (S.exists_off.choose, -ε) := by rw [hεeq]; exact hp
          have hpz : p ∈ S.cov z' := by rw [hVsub z' hz']; exact hp
          obtain ⟨hpt, hlo, hhi⟩ := hp'
          obtain ⟨⟨hv0, -⟩, hpt'⟩ := hpz
          exact ⟨hpt', by linarith [hs.2], by linarith [hs.1]⟩
        have hle := Set.ncard_le_ncard hcov (S.prismC_finite _)
        have hdeg : S.degree S.exists_off.choose = d := S.degree_eq_generic hz0
        unfold cC
        unfold degree at hdeg
        omega
      have hpos : 0 < (μ.prod (volume : Measure ℝ)) (V ×ˢ Set.Icc (-ε) 0) := by
        rw [Measure.prod_prod, Real.volume_Icc]
        refine ENNReal.mul_pos (hVopen.measure_pos μ ⟨_, hzV⟩).ne' ?_
        simp [hε]
      have hnull := hν2 _ (S.isClosed_cX_ge d).measurableSet h0
      exact hpos.ne' (measure_mono_null hprism hnull)
    · exact h0
  have hnull_up : (μ.prod (volume : Measure ℝ)) {x : T × ℝ | d + 1 ≤ S.cC x} = 0 :=
    hν2 _ (S.isClosed_cX_ge (d + 1)).measurableSet hup
  have hnull_low : (μ.prod (volume : Measure ℝ)) {x : T × ℝ | ¬ d ≤ S.cC x} = 0 :=
    hν2 _ (S.isClosed_cX_ge d).measurableSet.compl hlow
  have hae0 : ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)), S.cC x = d := by
    have h1 : ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)), ¬ d + 1 ≤ S.cC x := measure_eq_zero_iff_ae_notMem.1 hnull_up
    have h2 : ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)), ¬ ¬ d ≤ S.cC x := measure_eq_zero_iff_ae_notMem.1 hnull_low
    filter_upwards [h1, h2] with x hx1 hx2
    omega
  have hac : μ1.prod (volume : Measure ℝ) ≪ μ.prod (volume : Measure ℝ) :=
    (Measure.absolutelyContinuous_isAddHaarMeasure μ1 μ).prod Measure.AbsolutelyContinuous.rfl
  exact hac.ae_le hae0

variable (μ : Measure T) [μ.IsAddHaarMeasure]

/-- The tile prisms. -/
def prism (b : B) : Set (T × ℝ) := S.tile b ×ˢ Set.Icc (-S.w b) 0

omit [DecidableEq E] [Countable Q] [ProperSpace T] in
theorem prism_measurableSet (b : B) : MeasurableSet (S.prism b) :=
  (S.tile_compact b).isClosed.measurableSet.prod measurableSet_Icc

/-- Weighted count: tiles of letter `b` counted with weight `a b`. -/
noncomputable def cCw (a : B → ℕ) (x : T × ℝ) : ℕ := ∑ p ∈ (S.prismC_finite x).toFinset, a p.2

omit [DecidableEq E] [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] in
theorem cCw_one (x : T × ℝ) : S.cCw (fun _ => 1) x = S.cC x := by
  simp [cCw, cC, Set.ncard_eq_toFinset_card _ (S.prismC_finite x)]

omit [DecidableEq E] [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] in
/-- The weighted count as a lattice sum of prism indicators. -/
theorem tsum_prism_eq_cCw (a : B → ℕ) (x : T × ℝ) :
    ∑' q : Q, ∑ b, (a b : ℝ≥0∞) * (S.prism b).indicator (1 : T × ℝ → ℝ≥0∞) (x - S.g q) =
      (S.cCw a x : ℝ≥0∞) := by
  set wt : Q × B → ℝ≥0∞ := fun p => (a p.2 : ℝ≥0∞) with hwt
  have hterm : ∀ q b, (a b : ℝ≥0∞) * (S.prism b).indicator (1 : T × ℝ → ℝ≥0∞) (x - S.g q) =
      (S.prismC x).indicator wt (q, b) := by
    intro q b
    by_cases h : (q, b) ∈ S.prismC x
    · rw [Set.indicator_of_mem (show x - S.g q ∈ S.prism b from (S.mem_prism_iff x q b).2 h),
        Set.indicator_of_mem h]
      simp [hwt]
    · rw [Set.indicator_of_notMem (show x - S.g q ∉ S.prism b from fun h' => h ((S.mem_prism_iff x q b).1 h')),
        Set.indicator_of_notMem h, mul_zero]
  calc ∑' q : Q, ∑ b, (a b : ℝ≥0∞) * (S.prism b).indicator (1 : T × ℝ → ℝ≥0∞) (x - S.g q)
      = ∑' q : Q, ∑' b : B, (S.prismC x).indicator wt (q, b) :=
        tsum_congr fun q => by rw [tsum_fintype]; exact Finset.sum_congr rfl fun b _ => hterm q b
    _ = ∑' p : Q × B, (S.prismC x).indicator wt p :=
        (ENNReal.tsum_prod (f := fun q b => (S.prismC x).indicator wt (q, b))).symm
    _ = ∑ p ∈ (S.prismC_finite x).toFinset, (S.prismC x).indicator wt p :=
        tsum_eq_sum fun p hp => Set.indicator_of_notMem (fun h => hp ((S.prismC_finite x).mem_toFinset.2 h)) _
    _ = ∑ p ∈ (S.prismC_finite x).toFinset, wt p :=
        Finset.sum_congr rfl fun p hp => Set.indicator_of_mem ((S.prismC_finite x).mem_toFinset.1 hp) _
    _ = (S.cCw a x : ℝ≥0∞) := by simp [hwt, cCw]

omit [DecidableEq E] in
/-- **Unfolding** (weighted). -/
theorem lintegral_cCw_eq (a : B → ℕ) (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    ∫⁻ x in F, (S.cCw a x : ℝ≥0∞) ∂(μ.prod volume) =
      ∑ b, (a b : ℝ≥0∞) * (μ (S.tile b) * ENNReal.ofReal (S.w b)) := by
  have hfd := S.isAddFundamentalDomain_op μ F hF huniq
  set f : T × ℝ → ℝ≥0∞ := fun y => ∑ b, (a b : ℝ≥0∞) * (S.prism b).indicator 1 y with hf
  have hfm : Measurable f :=
    Finset.measurable_sum _ fun b _ => (measurable_one.indicator (S.prism_measurableSet b)).const_mul _
  have h1 : ∫⁻ y, f y ∂(μ.prod volume) = ∑ b, (a b : ℝ≥0∞) * (μ (S.tile b) * ENNReal.ofReal (S.w b)) := by
    simp only [hf]
    rw [lintegral_finsetSum (f := fun b => fun y => (a b : ℝ≥0∞) * (S.prism b).indicator (1 : T × ℝ → ℝ≥0∞) y) _
      fun b _ => (measurable_one.indicator (S.prism_measurableSet b)).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (S.prism_measurableSet b)),
      lintegral_indicator_one (S.prism_measurableSet b), prism, Measure.prod_prod, Real.volume_Icc]
    simp
  have h2 := hfd.lintegral_eq_tsum'' f
  rw [← lintegral_tsum (μ := (μ.prod volume).restrict F) (f := fun g x => f (g +ᵥ x))
    fun g => (hfm.comp (measurable_const_vadd g)).aemeasurable] at h2
  rw [← h1, h2]
  refine setLIntegral_congr_fun hF fun x _ => ?_
  -- reindex the lattice by `Q`
  let e : Q ≃ S.returnLattice.op :=
    Equiv.ofBijective (fun q => ⟨AddOpposite.op (S.g (-q)), AddSubgroup.mem_op.2 ⟨-q, rfl⟩⟩) (by
      constructor
      · intro q q' h
        have := congrArg (fun g : S.returnLattice.op => AddOpposite.unop (g : (T × ℝ)ᵃᵒᵖ)) h
        simpa using S.g_injective this
      · rintro ⟨g, hg⟩
        obtain ⟨q, hq⟩ := AddSubgroup.mem_op.1 hg
        refine ⟨-q, Subtype.ext ?_⟩
        simp [hq])
  rw [← e.tsum_eq, ← S.tsum_prism_eq_cCw a x]
  refine tsum_congr fun q => ?_
  show _ = f (e q +ᵥ x)
  have hv : (e q +ᵥ x) = x - S.g q := by
    show x + AddOpposite.unop (AddOpposite.op (S.g (-q))) = x - S.g q
    simp [sub_eq_add_neg]
  rw [hv]

omit [DecidableEq E] in
/-- **Unfolding.** -/
theorem lintegral_cC_eq (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    ∫⁻ x in F, (S.cC x : ℝ≥0∞) ∂(μ.prod volume) = ∑ b, μ (S.tile b) * ENNReal.ofReal (S.w b) := by
  have h := S.lintegral_cCw_eq μ (fun _ => 1) F hF huniq
  simp only [cCw_one, Nat.cast_one, one_mul] at h
  exact h

/-- **The degree formula.** -/
theorem degree_formula (P : S.Presentation) (hdense : Dense (Set.range S.γ)) (F : Set (T × ℝ))
    (hF : MeasurableSet F) (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    (S.genericDegree : ℝ≥0∞) * (μ.prod volume) F = ∑ b, μ (S.tile b) * ENNReal.ofReal (S.w b) := by
  rw [← S.lintegral_cC_eq μ F hF huniq]
  have hae : ∀ᵐ x ∂((μ.prod volume).restrict F), (S.genericDegree : ℝ≥0∞) = (S.cC x : ℝ≥0∞) := by
    filter_upwards [ae_restrict_of_ae (S.cC_ae_eq_generic P hdense μ)] with x hx
    rw [hx]
  rw [← setLIntegral_const, lintegral_congr_ae hae]

omit [DecidableEq E] in
/-- **Sub-covering multiplicity** (model step 7). If the tiles counted with weights `a` cover almost every
point exactly `N` times, their prisms carry `N` covolumes. -/
theorem subcover_formula (a : B → ℕ) (N : ℕ) (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    (hN : ∀ᵐ x ∂(μ.prod volume), S.cCw a x = N) :
    (N : ℝ≥0∞) * (μ.prod volume) F = ∑ b, (a b : ℝ≥0∞) * (μ (S.tile b) * ENNReal.ofReal (S.w b)) := by
  rw [← S.lintegral_cCw_eq μ a F hF huniq]
  have hae : ∀ᵐ x ∂((μ.prod volume).restrict F), (N : ℝ≥0∞) = (S.cCw a x : ℝ≥0∞) := by
    filter_upwards [ae_restrict_of_ae hN] with x hx
    rw [hx]
  rw [← setLIntegral_const, lintegral_congr_ae hae]

/-- **The multiplicity ratio.** A weighted sub-covering of constant multiplicity `N` satisfies
`N · Σ_b w_b μ(R_b) = d · Σ_b a_b w_b μ(R_b)`, `d` the covering multiplicity: the unknown normalisation of the
tile measures cancels. -/
theorem multiplicity_ratio (P : S.Presentation) (hdense : Dense (Set.range S.γ)) (a : B → ℕ) (N : ℕ)
    (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    (hN : ∀ᵐ x ∂(μ.prod volume), S.cCw a x = N) :
    (N : ℝ≥0∞) * ∑ b, μ (S.tile b) * ENNReal.ofReal (S.w b) =
      (S.genericDegree : ℝ≥0∞) * ∑ b, (a b : ℝ≥0∞) * (μ (S.tile b) * ENNReal.ofReal (S.w b)) := by
  rw [← S.degree_formula μ P hdense F hF huniq, ← S.subcover_formula μ a N F hF huniq hN]
  ring

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
