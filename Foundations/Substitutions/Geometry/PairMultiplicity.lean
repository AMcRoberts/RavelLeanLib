import Foundations.Substitutions.Geometry.DegreeFormula
import Foundations.Substitutions.Geometry.ExactHaarBalance

/-! # The second lift: pair multiplicities

The fibre product of the covering with itself: ordered pairs of translated tiles over one point. A pair
`((q₁, b₁), (q₂, b₂))` has overlap state `(b₁, b₂, q₂ − q₁)`. For a family `Fam` of states closed under the
children chosen by inflation (a trap of the overlap graph is such a family), the pair count
`pC Fam x = #{pairs over x with state in Fam}` does not decrease under inflation; its superlevel sets are closed
and almost invariant, so it is almost everywhere an integer `N` (`pC_ae_const`). Unfolding over a fundamental
domain (`lintegral_pC_eq`) gives the degree formula of the lift (`pair_formula`):

  N · (μ × Leb)(F) = Σ_{s ∈ Fam} (μ × Leb)(R_{b₁} × [−w_{b₁}, 0] ∩ (g q + R_{b₂} × [−w_{b₂}, 0])),

the contact measure of the state times the overlap length of its two height windows.
-/

namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations.FiniteAdelicCarrier.Executable Filter Topology
open scoped ENNReal NNReal

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- The overlap state of an ordered pair of translated tiles. -/
def pairState (p₁ p₂ : Q × B) : B × B × Q := (p₁.2, p₂.2, p₂.1 - p₁.1)

/-- Ordered pairs of prisms over `x` whose state lies in `Fam`. -/
def pairC (Fam : Set (B × B × Q)) (x : T × ℝ) : Set ((Q × B) × (Q × B)) :=
  {pp | pp.1 ∈ S.prismC x ∧ pp.2 ∈ S.prismC x ∧ pairState pp.1 pp.2 ∈ Fam}

theorem pairC_finite (Fam : Set (B × B × Q)) (x : T × ℝ) : (S.pairC Fam x).Finite :=
  ((S.prismC_finite x).prod (S.prismC_finite x)).subset fun _ h => ⟨h.1, h.2.1⟩

/-- The pair count. -/
noncomputable def pC (Fam : Set (B × B × Q)) (x : T × ℝ) : ℕ := (S.pairC Fam x).ncard

theorem pC_le_sq (Fam : Set (B × B × Q)) (x : T × ℝ) : S.pC Fam x ≤ S.cC x * S.cC x := by
  unfold pC cC
  rw [← Set.ncard_prod]
  exact Set.ncard_le_ncard (fun _ h => ⟨h.1, h.2.1⟩) ((S.prismC_finite x).prod (S.prismC_finite x))

theorem pairC_add_lattice (Fam : Set (B × B × Q)) (x : T × ℝ) (q₀ : Q) :
    S.pairC Fam (x + S.g q₀) =
      (fun pp : (Q × B) × (Q × B) => ((pp.1.1 + q₀, pp.1.2), (pp.2.1 + q₀, pp.2.2))) '' S.pairC Fam x := by
  ext ⟨pp1, pp2⟩
  constructor
  · rintro ⟨h1, h2, hs⟩
    rw [S.prismC_add_lattice] at h1 h2
    obtain ⟨u1, hu1, rfl⟩ := h1
    obtain ⟨u2, hu2, rfl⟩ := h2
    refine ⟨(u1, u2), ⟨hu1, hu2, ?_⟩, rfl⟩
    simpa [pairState] using hs
  · rintro ⟨⟨u1, u2⟩, ⟨hu1, hu2, hs⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [S.prismC_add_lattice]; exact ⟨u1, hu1, rfl⟩
    · rw [S.prismC_add_lattice]; exact ⟨u2, hu2, rfl⟩
    · simpa [pairState] using hs

theorem pC_add_lattice (Fam : Set (B × B × Q)) (x : T × ℝ) (q₀ : Q) :
    S.pC Fam (x + S.g q₀) = S.pC Fam x := by
  unfold pC
  rw [S.pairC_add_lattice, Set.ncard_image_of_injective]
  rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ h
  simp only [Prod.mk.injEq, add_left_inj] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

theorem pC_eq_of_sub_mem (Fam : Set (B × B × Q)) (x y : T × ℝ) (h : y - x ∈ S.returnLattice) :
    S.pC Fam y = S.pC Fam x := by
  obtain ⟨q, hq⟩ := h
  have : y = x + S.g q := by rw [hq]; abel
  rw [this, S.pC_add_lattice]

/-- **Upper semicontinuity** of the pair count. -/
theorem pC_usc (Fam : Set (B × B × Q)) (x₀ : T × ℝ) : ∀ᶠ y in 𝓝 x₀, S.pC Fam y ≤ S.pC Fam x₀ := by
  obtain ⟨F, hF, hsub⟩ := S.prismC_uniform_finite (max ‖x₀.1‖ |x₀.2| + 1)
  have hball : ∀ᶠ y in 𝓝 x₀, ‖y.1‖ ≤ max ‖x₀.1‖ |x₀.2| + 1 ∧ |y.2| ≤ max ‖x₀.1‖ |x₀.2| + 1 := by
    have h1 : ∀ᶠ y : T × ℝ in 𝓝 x₀, ‖y.1‖ < ‖x₀.1‖ + 1 :=
      (continuous_fst.norm.continuousAt (x := x₀)).eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ y : T × ℝ in 𝓝 x₀, |y.2| < |x₀.2| + 1 :=
      ((continuous_snd.abs).continuousAt (x := x₀)).eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨by have := le_max_left ‖x₀.1‖ |x₀.2|; linarith,
      by have := le_max_right ‖x₀.1‖ |x₀.2|; linarith⟩
  have hclosed : ∀ p : Q × B, IsClosed {y : T × ℝ | p ∈ S.prismC y} := by
    intro p
    have e : {y : T × ℝ | p ∈ S.prismC y} =
        {y | y.1 - S.γ p.1 ∈ S.tile p.2} ∩ {y | y.2 ≤ S.v p.1} ∩ {y | S.v p.1 ≤ y.2 + S.w p.2} := by
      ext y; simp [prismC, and_assoc]
    rw [e]
    refine (((S.tile_compact p.2).isClosed.preimage
      (continuous_fst.sub continuous_const)).inter ?_).inter ?_
    · exact isClosed_le continuous_snd continuous_const
    · exact isClosed_le continuous_const (continuous_snd.add continuous_const)
  have hall : ∀ᶠ y in 𝓝 x₀, ∀ p ∈ F, p ∈ S.prismC y → p ∈ S.prismC x₀ := by
    rw [Filter.eventually_all_finite hF]
    intro p _
    by_cases hp : p ∈ S.prismC x₀
    · exact Filter.Eventually.of_forall fun _ _ => hp
    · filter_upwards [(hclosed p).isOpen_compl.mem_nhds hp] with y hy hpy
      exact absurd hpy hy
  filter_upwards [hball, hall] with y hy hy2
  unfold pC
  refine Set.ncard_le_ncard (fun pp hpp => ⟨hy2 _ (hsub y hy.1 hy.2 hpp.1) hpp.1,
    hy2 _ (hsub y hy.1 hy.2 hpp.2.1) hpp.2.1, hpp.2.2⟩) (S.pairC_finite Fam x₀)

theorem isClosed_pC_ge (Fam : Set (B × B × Q)) (j : ℕ) : IsClosed {x : T × ℝ | j ≤ S.pC Fam x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : S.pC Fam x < j := by simpa using hx
  filter_upwards [S.pC_usc Fam x] with y hy
  simpa using lt_of_le_of_lt hy hx'

/-- The pair count on the compact model. -/
noncomputable def pX (Fam : Set (B × B × Q)) : S.CompactModel → ℕ :=
  Quotient.lift (S.pC Fam) (by
    intro x y hxy
    have h : -x + y ∈ S.returnLattice := QuotientAddGroup.leftRel_apply.mp hxy
    exact (S.pC_eq_of_sub_mem Fam x y (by simpa [sub_eq_add_neg, add_comm] using h)).symm)

theorem pX_mk (Fam : Set (B × B × Q)) (x : T × ℝ) : S.pX Fam (QuotientAddGroup.mk x) = S.pC Fam x := rfl

theorem isClosed_pX_ge (Fam : Set (B × B × Q)) (j : ℕ) :
    IsClosed {ω : S.CompactModel | j ≤ S.pX Fam ω} := by
  rw [← isOpen_compl_iff]
  have : {ω : S.CompactModel | j ≤ S.pX Fam ω}ᶜ =
      (QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' {x | ¬ j ≤ S.pC Fam x} := by
    ext ω
    induction ω using QuotientAddGroup.induction_on with
    | H x =>
      constructor
      · intro h; exact ⟨x, h, rfl⟩
      · rintro ⟨y, hy, hyx⟩ h
        have : S.pC Fam y = S.pC Fam x := by
          have h1 := (QuotientAddGroup.eq.1 hyx)
          have h2 : x - y ∈ S.returnLattice := by simpa [sub_eq_add_neg, add_comm] using h1
          exact (S.pC_eq_of_sub_mem Fam y x h2).symm
        exact hy (by simpa [this, pX_mk] using h)
  rw [this]
  exact QuotientAddGroup.isOpenMap_coe _ (S.isClosed_pC_ge Fam j).isOpen_compl

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]

/-- The prism of a pair state: points over which both tiles of the state lie. -/
def pairPrism (s : B × B × Q) : Set (T × ℝ) := S.prism s.1 ∩ (fun y => y - S.g s.2.2) ⁻¹' S.prism s.2.1

omit [Countable Q] [ProperSpace T] in
theorem pairPrism_measurableSet (s : B × B × Q) : MeasurableSet (S.pairPrism s) :=
  (S.prism_measurableSet s.1).inter ((S.prism_measurableSet s.2.1).preimage (measurable_sub_const _))

omit [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] in
/-- The pair count as a lattice sum of pair-prism indicators. -/
theorem tsum_pairPrism_eq_pC (Fam : Set (B × B × Q)) (x : T × ℝ) :
    ∑' q : Q, ∑' s : B × B × Q, Fam.indicator (fun s => (S.pairPrism s).indicator (1 : T × ℝ → ℝ≥0∞)
      (x - S.g q)) s = (S.pC Fam x : ℝ≥0∞) := by
  set Pset : Set (Q × (B × B × Q)) := {t | t.2 ∈ Fam ∧ x - S.g t.1 ∈ S.pairPrism t.2} with hPset
  have hterm : ∀ q s, Fam.indicator (fun s => (S.pairPrism s).indicator (1 : T × ℝ → ℝ≥0∞) (x - S.g q)) s =
      Pset.indicator (1 : Q × (B × B × Q) → ℝ≥0∞) (q, s) := by
    intro q s
    by_cases hs : s ∈ Fam
    · rw [Set.indicator_of_mem hs]
      by_cases hp : x - S.g q ∈ S.pairPrism s
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show (q, s) ∈ Pset from ⟨hs, hp⟩)]
        rfl
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show (q, s) ∉ Pset from fun h => hp h.2)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (q, s) ∉ Pset from fun h => hs h.1)]
  -- `Pset` is in bijection with the pairs over `x`
  set φ : Q × (B × B × Q) → (Q × B) × (Q × B) := fun t => ((t.1, t.2.1), (t.1 + t.2.2.2, t.2.2.1)) with hφ
  have hφinj : Function.Injective φ := by
    rintro ⟨q, b1, b2, r⟩ ⟨q', b1', b2', r'⟩ h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    subst h1 h2 h4
    simp only [add_right_inj] at h3
    subst h3; rfl
  have himg : φ '' Pset = S.pairC Fam x := by
    ext pp
    constructor
    · rintro ⟨⟨q, b1, b2, r⟩, ⟨hs, hp1, hp2⟩, rfl⟩
      refine ⟨(S.mem_prism_iff x q b1).1 hp1, (S.mem_prism_iff x (q + r) b2).1 ?_, ?_⟩
      · have : x - S.g (q + r) = x - S.g q - S.g r := by rw [map_add]; abel
        rw [this]; exact hp2
      · simpa [pairState, hφ] using hs
    · rintro ⟨hp1, hp2, hs⟩
      refine ⟨(pp.1.1, pp.1.2, pp.2.2, pp.2.1 - pp.1.1), ⟨?_, (S.mem_prism_iff x _ _).2 hp1, ?_⟩, ?_⟩
      · simpa [pairState] using hs
      · show x - S.g pp.1.1 - S.g (pp.2.1 - pp.1.1) ∈ S.prism pp.2.2
        have : x - S.g pp.1.1 - S.g (pp.2.1 - pp.1.1) = x - S.g pp.2.1 := by rw [map_sub]; abel
        rw [this]; exact (S.mem_prism_iff x _ _).2 hp2
      · simp [hφ]
  have hPfin : Pset.Finite := by
    have : Pset ⊆ φ ⁻¹' S.pairC Fam x := fun t ht => by rw [← himg]; exact ⟨t, ht, rfl⟩
    exact ((S.pairC_finite Fam x).preimage hφinj.injOn).subset this
  calc ∑' q : Q, ∑' s : B × B × Q, Fam.indicator (fun s => (S.pairPrism s).indicator (1 : T × ℝ → ℝ≥0∞)
        (x - S.g q)) s
      = ∑' q : Q, ∑' s : B × B × Q, Pset.indicator (1 : Q × (B × B × Q) → ℝ≥0∞) (q, s) :=
        tsum_congr fun q => tsum_congr fun s => hterm q s
    _ = ∑' t : Q × (B × B × Q), Pset.indicator (1 : Q × (B × B × Q) → ℝ≥0∞) t :=
        (ENNReal.tsum_prod (f := fun q s => Pset.indicator (1 : Q × (B × B × Q) → ℝ≥0∞) (q, s))).symm
    _ = ∑' _ : Pset, (1 : ℝ≥0∞) := (tsum_subtype Pset (1 : Q × (B × B × Q) → ℝ≥0∞)).symm
    _ = (S.pC Fam x : ℝ≥0∞) := by
        rw [ENNReal.tsum_set_one, ← Set.InjOn.encard_image (f := φ) (s := Pset) hφinj.injOn, himg,
          ← (S.pairC_finite Fam x).cast_ncard_eq, ENat.toENNReal_coe]
        rfl

variable (μ : Measure T) [μ.IsAddHaarMeasure]

theorem ae_fst_not_badSet : ∀ᵐ z ∂(μ.prod (volume : Measure ℝ)), z.1 ∉ ⋃ i, S.badSet i := by
  classical
  obtain ⟨μ₀, hμ₀, κ, hκ0, hκ, -, hbr⟩ := S.exists_haar_branch_null
  have hbad₀ : μ₀ (⋃ i, S.badSet i) = 0 :=
    measure_iUnion_null fun i => S.measure_badSet_null μ₀ κ hκ0 hκ hbr i
  have hbad : μ (⋃ i, S.badSet i) = 0 :=
    (Measure.absolutelyContinuous_isAddHaarMeasure μ μ₀) hbad₀
  exact (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae
    (measure_eq_zero_iff_ae_notMem.mp hbad)

/-- **Unfolding** for the second lift. -/
theorem lintegral_pC_eq (Fam : Set (B × B × Q)) (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    ∫⁻ x in F, (S.pC Fam x : ℝ≥0∞) ∂(μ.prod volume) =
      ∑' s : B × B × Q, Fam.indicator (fun s => (μ.prod volume) (S.pairPrism s)) s := by
  have hfd := S.isAddFundamentalDomain_op μ F hF huniq
  set f : T × ℝ → ℝ≥0∞ := fun y => ∑' s : B × B × Q,
    Fam.indicator (fun s => (S.pairPrism s).indicator (1 : T × ℝ → ℝ≥0∞) y) s with hf
  have hterm_m : ∀ s : B × B × Q, Measurable fun y : T × ℝ =>
      Fam.indicator (fun s => (S.pairPrism s).indicator (1 : T × ℝ → ℝ≥0∞) y) s := by
    intro s
    by_cases hs : s ∈ Fam
    · simp only [Set.indicator_of_mem hs]
      exact measurable_one.indicator (S.pairPrism_measurableSet s)
    · simp only [Set.indicator_of_notMem hs]
      exact measurable_const
  have hfm : Measurable f := Measurable.ennreal_tsum hterm_m
  have h1 : ∫⁻ y, f y ∂(μ.prod volume) =
      ∑' s : B × B × Q, Fam.indicator (fun s => (μ.prod volume) (S.pairPrism s)) s := by
    simp only [hf]
    rw [lintegral_tsum fun s => (hterm_m s).aemeasurable]
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ Fam
    · simp only [Set.indicator_of_mem hs]
      exact lintegral_indicator_one (S.pairPrism_measurableSet s)
    · simp only [Set.indicator_of_notMem hs, lintegral_const, zero_mul]
  have h2 := hfd.lintegral_eq_tsum'' f
  rw [← lintegral_tsum (μ := (μ.prod volume).restrict F) (f := fun g x => f (g +ᵥ x))
    fun g => (hfm.comp (measurable_const_vadd g)).aemeasurable] at h2
  rw [← h1, h2]
  refine setLIntegral_congr_fun hF fun x _ => ?_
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
  rw [← e.tsum_eq, ← S.tsum_pairPrism_eq_pC Fam x]
  refine tsum_congr fun q => ?_
  show _ = f (e q +ᵥ x)
  have hv : (e q +ᵥ x) = x - S.g q := by
    show x + AddOpposite.unop (AddOpposite.op (S.g (-q))) = x - S.g q
    simp [sub_eq_add_neg]
  rw [hv]

end measure

variable [DecidableEq E]

namespace Presentation

variable {S} (P : S.Presentation)

/-- **The pair count does not decrease under inflation** for a family closed under the chosen children. -/
theorem pC_le_inflate (Fam : Set (B × B × Q))
    (hclosed : ∀ x, ∀ p₁ ∈ S.prismC x, ∀ p₂ ∈ S.prismC x, pairState p₁ p₂ ∈ Fam →
      pairState (P.childPrism x p₁) (P.childPrism x p₂) ∈ Fam)
    (x : T × ℝ) (hx : x.1 ∉ ⋃ i, S.badSet i) : S.pC Fam x ≤ S.pC Fam (S.inflate x) := by
  unfold pC
  refine Set.ncard_le_ncard_of_injOn (fun pp => (P.childPrism x pp.1, P.childPrism x pp.2))
    (fun pp hpp => ⟨P.childPrism_mem x _ hpp.1, P.childPrism_mem x _ hpp.2.1,
      hclosed x _ hpp.1 _ hpp.2.1 hpp.2.2⟩) ?_ (S.pairC_finite Fam _)
  intro pp hpp pp' hpp' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (P.childPrism_injOn x hx hpp.1 hpp'.1 h.1) (P.childPrism_injOn x hx hpp.2.1 hpp'.2.1 h.2)

/-- Away from branch ambiguities, equality of the two pair counts makes
inflation a bijection of the actual ordered-pair fibres. -/
theorem pairC_childPrism_bijOn (Fam : Set (B × B × Q))
    (hclosed : ∀ x, ∀ p₁ ∈ S.prismC x, ∀ p₂ ∈ S.prismC x, pairState p₁ p₂ ∈ Fam →
      pairState (P.childPrism x p₁) (P.childPrism x p₂) ∈ Fam)
    (x : T × ℝ) (hx : x.1 ∉ ⋃ i, S.badSet i) (hcard : S.pC Fam x = S.pC Fam (S.inflate x)) :
    Set.BijOn (fun pp => (P.childPrism x pp.1, P.childPrism x pp.2))
      (S.pairC Fam x) (S.pairC Fam (S.inflate x)) := by
  let child := fun pp : (Q × B) × (Q × B) => (P.childPrism x pp.1, P.childPrism x pp.2)
  have hmap : Set.MapsTo child (S.pairC Fam x) (S.pairC Fam (S.inflate x)) := by
    intro pp hp
    exact ⟨P.childPrism_mem x _ hp.1, P.childPrism_mem x _ hp.2.1,
      hclosed x _ hp.1 _ hp.2.1 hp.2.2⟩
  have hinj : Set.InjOn child (S.pairC Fam x) := by
    intro p hp q hq he
    exact Prod.ext (P.childPrism_injOn x hx hp.1 hq.1 (congrArg Prod.fst he))
      (P.childPrism_injOn x hx hp.2.1 hq.2.1 (congrArg Prod.snd he))
  have himage : child '' S.pairC Fam x = S.pairC Fam (S.inflate x) := by
    apply Set.eq_of_subset_of_ncard_le hmap.image_subset _ (S.pairC_finite Fam _)
    rw [hinj.ncard_image]
    exact hcard.ge
  exact ⟨hmap, hinj, himage.ge⟩

end Presentation

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]

/-- **The pair multiplicity is almost everywhere constant.** -/
theorem pC_ae_const (P : S.Presentation) (hdense : Dense (Set.range S.γ)) (Fam : Set (B × B × Q))
    (hclosed : ∀ x, ∀ p₁ ∈ S.prismC x, ∀ p₂ ∈ S.prismC x, pairState p₁ p₂ ∈ Fam →
      pairState (P.childPrism x p₁) (P.childPrism x p₂) ∈ Fam)
    (μ1 : Measure T) [μ1.IsAddHaarMeasure] :
    ∃ N : ℕ, ∀ᵐ x ∂(μ1.prod (volume : Measure ℝ)), S.pC Fam x = N := by
  obtain ⟨μ, hμ, κ, hκ0, hκ, -, hbr⟩ := S.exists_haar_branch_null
  have hbad : μ (⋃ i, S.badSet i) = 0 :=
    measure_iUnion_null fun i => S.measure_badSet_null μ κ hκ0 hκ hbr i
  obtain ⟨ν, hνH, hν1, hν2⟩ := S.exists_haarModel μ
  have hae : ν {ω | ¬ S.pX Fam ω ≤ S.pX Fam (S.modelInflate ω)} = 0 := by
    apply hν1
    have hsub : (QuotientAddGroup.mk ⁻¹' {ω | ¬ S.pX Fam ω ≤ S.pX Fam (S.modelInflate ω)} : Set (T × ℝ)) ⊆
        (⋃ i, S.badSet i) ×ˢ (Set.univ : Set ℝ) := by
      intro x hx
      refine ⟨?_, trivial⟩
      by_contra hxb
      apply hx
      show S.pX Fam (QuotientAddGroup.mk x) ≤ S.pX Fam (S.modelInflate (QuotientAddGroup.mk x))
      rw [S.modelInflate_mk, S.pX_mk, S.pX_mk]
      exact P.pC_le_inflate Fam hclosed x hxb
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, hbad, zero_mul]
  have hmp : MeasurePreserving S.modelInflate ν ν :=
    AddMonoidHom.measurePreserving (f := S.modelInflate.toAddMonoidHom)
      S.modelInflate_continuous S.modelInflate.surjective rfl
  have htriv : ∀ j : ℕ, ν {ω | j ≤ S.pX Fam ω} = 0 ∨ ν {ω | j ≤ S.pX Fam ω}ᶜ = 0 := by
    intro j
    have hMc := S.isClosed_pX_ge Fam j
    have hsub0 : ν ({ω | j ≤ S.pX Fam ω} \ S.modelInflate ⁻¹' {ω | j ≤ S.pX Fam ω}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) hae
      obtain ⟨h1, h2⟩ := hω
      simp only [Set.mem_setOf_eq, Set.mem_preimage, not_le] at h1 h2 ⊢
      omega
    have hinv := symmDiff_null_of_sub_null ν S.modelInflate hmp _ hMc.measurableSet hsub0
    exact closed_inv_trivial S.flowHom S.modelInflate S.flowHom_continuous
      (S.flowHom_denseRange hdense) hmp S.lam S.lam_gt S.modelInflate_flowHom _ hMc hinv
  -- the largest conull superlevel
  obtain ⟨K, hK⟩ := S.cC_bounded
  have hex : ∃ j : ℕ, ¬ ν {ω | j + 1 ≤ S.pX Fam ω}ᶜ = 0 := by
    refine ⟨K * K, fun h => ?_⟩
    have hempty : {ω : S.CompactModel | K * K + 1 ≤ S.pX Fam ω} = ∅ := by
      ext ω
      induction ω using QuotientAddGroup.induction_on with
      | H x =>
        simp only [Set.mem_setOf_eq, pX_mk, Set.mem_empty_iff_false, iff_false, not_le]
        exact Nat.lt_succ_of_le ((S.pC_le_sq Fam x).trans (Nat.mul_le_mul (hK x) (hK x)))
    rw [hempty, Set.compl_empty] at h
    exact (Measure.measure_univ_pos.2 (NeZero.ne ν)).ne' h
  classical
  set N := Nat.find hex with hNdef
  have hN1 : ν {ω | N + 1 ≤ S.pX Fam ω} = 0 := by
    rcases htriv (N + 1) with h | h
    · exact h
    · exact absurd h (Nat.find_spec hex)
  have hN0 : ν {ω | N ≤ S.pX Fam ω}ᶜ = 0 := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      have := Nat.find_min hex (show k < N by omega)
      rw [hk]; push_neg at this; exact this
  refine ⟨N, ?_⟩
  have hnull_up : (μ.prod (volume : Measure ℝ)) {x : T × ℝ | N + 1 ≤ S.pC Fam x} = 0 :=
    hν2 _ (S.isClosed_pX_ge Fam (N + 1)).measurableSet hN1
  have hnull_low : (μ.prod (volume : Measure ℝ)) {x : T × ℝ | ¬ N ≤ S.pC Fam x} = 0 :=
    hν2 _ (S.isClosed_pX_ge Fam N).measurableSet.compl hN0
  have hae0 : ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)), S.pC Fam x = N := by
    have h1 : ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)), ¬ N + 1 ≤ S.pC Fam x :=
      measure_eq_zero_iff_ae_notMem.1 hnull_up
    have h2 : ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)), ¬ ¬ N ≤ S.pC Fam x :=
      measure_eq_zero_iff_ae_notMem.1 hnull_low
    filter_upwards [h1, h2] with x hx1 hx2
    omega
  have hac : μ1.prod (volume : Measure ℝ) ≪ μ.prod (volume : Measure ℝ) :=
    (Measure.absolutelyContinuous_isAddHaarMeasure μ1 μ).prod Measure.AbsolutelyContinuous.rfl
  exact hac.ae_le hae0

variable (μ : Measure T) [μ.IsAddHaarMeasure]

/-- The same pair family, with its occurrence choices still attached,
is transported bijectively almost everywhere by one inflation step. -/
theorem pairC_childPrism_ae_bijOn (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (Fam : Set (B × B × Q))
    (hclosed : ∀ x, ∀ p₁ ∈ S.prismC x, ∀ p₂ ∈ S.prismC x, pairState p₁ p₂ ∈ Fam →
      pairState (P.childPrism x p₁) (P.childPrism x p₂) ∈ Fam) :
    ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)),
      Set.BijOn (fun pp => (P.childPrism x pp.1, P.childPrism x pp.2))
        (S.pairC Fam x) (S.pairC Fam (S.inflate x)) := by
  obtain ⟨N, hN⟩ := S.pC_ae_const P hdense Fam hclosed μ
  have hinflate : MeasurePreserving S.inflate (μ.prod (volume : Measure ℝ)) (μ.prod (volume : Measure ℝ)) :=
    S.joint_inflate_measurePreserving μ
  have hNext : ∀ᵐ z ∂(μ.prod (volume : Measure ℝ)), S.pC Fam (S.inflate z) = N :=
    hinflate.quasiMeasurePreserving.ae hN
  filter_upwards [S.ae_fst_not_badSet μ, hN, hNext] with x hx hHere hThere
  exact P.pairC_childPrism_bijOn Fam hclosed x hx (hHere.trans hThere.symm)

/-- Transport an arbitrary weight of the actual ordered pair state. This
keeps the state data that an unweighted cardinality identity forgets. -/
theorem pairC_childPrism_ae_sum {K : Type*} [AddCommMonoid K]
    (P : S.Presentation) (hdense : Dense (Set.range S.γ)) (Fam : Set (B × B × Q))
    (hclosed : ∀ x, ∀ p₁ ∈ S.prismC x, ∀ p₂ ∈ S.prismC x, pairState p₁ p₂ ∈ Fam →
      pairState (P.childPrism x p₁) (P.childPrism x p₂) ∈ Fam)
    (weight : B × B × Q → K) :
    ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)),
      ∑ pp ∈ (S.pairC_finite Fam x).toFinset,
        weight (pairState (P.childPrism x pp.1) (P.childPrism x pp.2)) =
      ∑ pp ∈ (S.pairC_finite Fam (S.inflate x)).toFinset, weight (pairState pp.1 pp.2) := by
  classical
  filter_upwards [S.pairC_childPrism_ae_bijOn μ P hdense Fam hclosed] with x hbij
  let source := S.pairC_finite Fam x
  let target := S.pairC_finite Fam (S.inflate x)
  refine Finset.sum_bij (fun pp _ => (P.childPrism x pp.1, P.childPrism x pp.2)) ?_ ?_ ?_ ?_
  · intro p hp
    exact (target.mem_toFinset).2 (hbij.1 ((source.mem_toFinset).1 hp))
  · intro p hp q hq he
    exact hbij.2.1 ((source.mem_toFinset).1 hp) ((source.mem_toFinset).1 hq) he
  · intro q hq
    obtain ⟨p, hp, he⟩ := hbij.2.2 ((target.mem_toFinset).1 hq)
    exact ⟨p, (source.mem_toFinset).2 hp, he⟩
  · intro p hp
    rfl

/-- The internal window of a pair with a specified relative return. -/
def pairContact (s : B × B × Q) : Set T :=
  S.tile s.1 ∩ (fun y => y - S.γ s.2.2) ⁻¹' S.tile s.2.1

/-- Inverting the original occurrence edges recovers the parent return. -/
def pairParentState (s : B × B × Q) (e : E × E) : B × B × Q :=
  (S.parent e.1, S.parent e.2, S.A.symm (s.2.2 + S.dq e.2 - S.dq e.1))

/-- The exact contact restricted to a particular pair of child occurrences. -/
def pairBranch (s : B × B × Q) (e : E × E) : Set T :=
  S.branch e.1 ∩ (fun y => y - S.γ s.2.2) ⁻¹' S.branch e.2

omit [DecidableEq E] [Countable Q] [ProperSpace T] in
theorem pairContact_measurableSet (s : B × B × Q) : MeasurableSet (S.pairContact s) :=
  (S.tile_compact s.1).isClosed.measurableSet.inter
    ((S.tile_compact s.2.1).isClosed.measurableSet.preimage (measurable_sub_const _))

omit [DecidableEq E] in
theorem pairBranch_measurableSet (s : B × B × Q) (e : E × E) : MeasurableSet (S.pairBranch s e) :=
  (S.branch_compact e.1).isClosed.measurableSet.inter
    ((S.branch_compact e.2).isClosed.measurableSet.preimage (measurable_sub_const _))

omit [DecidableEq E] [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] in
/-- A paired branch is the entire affine image of its parent contact. -/
theorem pairBranch_eq_image (s : B × B × Q) (e : E × E) :
    S.pairBranch s e = (fun x => S.γ (S.dq e.1) + S.Φ x) '' S.pairContact (S.pairParentState s e) := by
  have hq : S.Φ (S.γ (S.pairParentState s e).2.2) =
      S.γ s.2.2 + S.γ (S.dq e.2) - S.γ (S.dq e.1) := by
    rw [← S.A_γ]
    simp [pairParentState, map_add, map_sub]
  have shift (x : T) : S.γ (S.dq e.2) + S.Φ (x - S.γ (S.pairParentState s e).2.2) =
      (S.γ (S.dq e.1) + S.Φ x) - S.γ s.2.2 := by
    rw [map_sub, hq]
    abel
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, ⟨x', hx', hx'y⟩⟩
    change S.γ (S.dq e.1) + S.Φ x = y at hxy
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    have he : x' = x - S.γ (S.pairParentState s e).2.2 := by
      apply S.Φ.injective
      apply add_left_cancel (a := S.γ (S.dq e.2))
      change S.γ (S.dq e.2) + S.Φ x' = y - S.γ s.2.2 at hx'y
      rw [shift, hxy, hx'y]
    change x - S.γ (S.pairParentState s e).2.2 ∈ S.tile (S.parent e.2)
    rwa [← he]
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨_, hx', shift x⟩⟩

/-- Exact incoming contact equation, with one term for every indexed pair
of occurrences. The same internal Haar modulus handles all finite places. -/
theorem pairContact_measure_eq (s : B × B × Q) :
    μ (S.pairContact s) =
      ∑ e ∈ Finset.univ.filter (fun e : E × E => S.letter e.1 = s.1 ∧ S.letter e.2 = s.2.1),
        ENNReal.ofReal S.lam⁻¹ * μ (S.pairContact (S.pairParentState s e)) := by
  classical
  have := S.nhdsNe_neBot
  obtain ⟨μ₀, hμ₀, κ, -, -, -, hbr⟩ := S.exists_haar_branch_null
  have hac : μ ≪ μ₀ := Measure.absolutelyContinuous_isAddHaarMeasure μ μ₀
  let In := Finset.univ.filter (fun e : E × E => S.letter e.1 = s.1 ∧ S.letter e.2 = s.2.1)
  let U := ⋃ e ∈ In, S.pairBranch s e
  have hmem (e : E × E) (he : e ∈ In) : S.letter e.1 = s.1 ∧ S.letter e.2 = s.2.1 :=
    (Finset.mem_filter.mp he).2
  have hU : U ⊆ S.pairContact s := by
    refine Set.iUnion₂_subset fun e he y hy => ?_
    exact ⟨(hmem e he).1 ▸ S.branch_sub e.1 hy.1, (hmem e he).2 ▸ S.branch_sub e.2 hy.2⟩
  have hsum : μ U = ∑ e ∈ In, μ (S.pairBranch s e) := by
    refine measure_biUnion_finset₀ ?_ fun e _ => (S.pairBranch_measurableSet s e).nullMeasurableSet
    intro e he e' he' hne
    by_cases hl : e.1 = e'.1
    · have hr : e.2 ≠ e'.2 := fun h => hne (Prod.ext hl h)
      have hsub : S.pairBranch s e ∩ S.pairBranch s e' ⊆
          (fun y => y - S.γ s.2.2) ⁻¹' (S.branch e.2 ∩ S.branch e'.2) :=
        fun _ h => ⟨h.1.2, h.2.2⟩
      apply measure_mono_null hsub
      simp only [sub_eq_add_neg, measure_preimage_add_right]
      exact hac (hbr _ _ hr ((hmem e he).2.trans (hmem e' he').2.symm))
    · have hsub : S.pairBranch s e ∩ S.pairBranch s e' ⊆ S.branch e.1 ∩ S.branch e'.1 :=
        fun _ h => ⟨h.1.1, h.2.1⟩
      exact measure_mono_null hsub (hac (hbr _ _ hl ((hmem e he).1.trans (hmem e' he').1.symm)))
  obtain ⟨z₁, hz₁⟩ := S.tile_sub s.1
  obtain ⟨z₂, hz₂⟩ := S.tile_sub s.2.1
  have hcover : S.pairContact s ⊆ U ∪ ({z₁} ∪ {z₂ + S.γ s.2.2}) := by
    intro y hy
    rcases hz₁ hy.1 with h₁ | h₁
    · exact Or.inr (Or.inl h₁)
    · rcases hz₂ hy.2 with h₂ | h₂
      · exact Or.inr (Or.inr (sub_eq_iff_eq_add.mp h₂))
      · obtain ⟨a, ha, ha'⟩ := Set.mem_iUnion₂.mp h₁
        obtain ⟨b, hb, hb'⟩ := Set.mem_iUnion₂.mp h₂
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨(a,b), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩, ha', hb'⟩)
  have hEq : μ (S.pairContact s) = μ U := by
    refine le_antisymm ?_ (measure_mono hU)
    calc μ (S.pairContact s) ≤ μ (U ∪ ({z₁} ∪ {z₂ + S.γ s.2.2})) := measure_mono hcover
      _ ≤ μ U + μ ({z₁} ∪ {z₂ + S.γ s.2.2}) := measure_union_le _ _
      _ ≤ μ U + (μ {z₁} + μ {z₂ + S.γ s.2.2}) := by gcongr; exact measure_union_le _ _
      _ = μ U := by simp
  rw [hEq, hsum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [S.pairBranch_eq_image, ← Set.image_image (fun x => S.γ (S.dq e.1) + x) S.Φ,
    Set.image_add_left, measure_preimage_add]
  exact S.haar_image_exact μ _ (S.pairContact_measurableSet _)

/-- The height interval occupied by the two prisms of a normalized pair. -/
def pairHeight (s : B × B × Q) : Set ℝ :=
  Set.Icc (-S.w s.1) 0 ∩ (fun h => h - S.v s.2.2) ⁻¹' Set.Icc (-S.w s.2.1) 0

omit [DecidableEq E] [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] in
theorem pairPrism_eq_contact_prod (s : B × B × Q) :
    S.pairPrism s = S.pairContact s ×ˢ S.pairHeight s := by
  ext x
  simp [pairPrism, pairContact, pairHeight, prism, g, and_assoc, and_left_comm,
    add_comm x.2 (S.w s.2.1)]

omit [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] in
private theorem parent_eq_of_child_branch (P : S.Presentation) (x : T × ℝ)
    (hx : x.1 ∉ ⋃ i, S.badSet i) (p : Q × B) (hp : p ∈ S.prismC x) (e : E)
    (he : S.letter e = (P.childPrism x p).2)
    (hbranch : S.Φ x.1 - S.γ (P.childPrism x p).1 ∈ S.branch e) :
    p = (S.A.symm ((P.childPrism x p).1 + S.dq e), S.parent e) := by
  classical
  let a := (P.exists_edge x p hp).choose
  have ha : S.parent a = p.2 := (P.exists_edge x p hp).choose_spec.1
  have hc : P.childPrism x p = (S.A p.1 - S.dq a, S.letter a) := by
    simp only [Presentation.childPrism, dif_pos hp]
    rfl
  have hbranch' : S.Φ x.1 - S.γ (P.childPrism x p).1 ∈ S.branch a := by
    refine ⟨x.1 - S.γ p.1, ?_, ?_⟩
    · rw [ha]
      exact hp.1
    · rw [hc]
      simp only [map_sub, S.A_γ]
      abel
  have hae : a = e := by
    by_contra hne
    apply hx
    refine Set.mem_iUnion.2 ⟨((P.childPrism x p).1, a, e), ?_⟩
    have hletters : S.letter a = S.letter e := by rw [he, hc]
    have hcond : a ≠ e ∧ S.letter a = S.letter e := ⟨hne, hletters⟩
    simp only [badSet, if_pos hcond]
    exact ⟨hbranch', hbranch⟩
  rw [hc, hae, sub_add_cancel, AddEquiv.symm_apply_apply, ← hae, ha]

/-- For a closed family, an incoming branch from outside it has zero
contact mass whenever the target pair has positive physical overlap. -/
theorem pairParent_contact_null (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (Fam : Set (B × B × Q))
    (hclosed : ∀ x, ∀ p₁ ∈ S.prismC x, ∀ p₂ ∈ S.prismC x, pairState p₁ p₂ ∈ Fam →
      pairState (P.childPrism x p₁) (P.childPrism x p₂) ∈ Fam)
    (s : B × B × Q) (hs : s ∈ Fam) (hh : (volume : Measure ℝ) (S.pairHeight s) ≠ 0)
    (e : E × E) (he : S.letter e.1 = s.1 ∧ S.letter e.2 = s.2.1)
    (hout : S.pairParentState s e ∉ Fam) : μ (S.pairContact (S.pairParentState s e)) = 0 := by
  let region := S.pairBranch s e ×ˢ S.pairHeight s
  have hn : ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)), S.inflate x ∉ region := by
    filter_upwards [S.ae_fst_not_badSet μ, S.pairC_childPrism_ae_bijOn μ P hdense Fam hclosed]
      with x hgood hbij
    intro h
    let l : Q × B := (0, s.1)
    let r : Q × B := (s.2.2, s.2.1)
    have heL : l ∈ S.prismC (S.inflate x) := by
      apply (S.mem_prism_iff _ _ _).1
      have hhL : (S.inflate x).2 ∈ Set.Icc (-S.w s.1) 0 := h.2.1
      have hiL : (S.inflate x).1 ∈ S.tile s.1 := he.1 ▸ S.branch_sub e.1 h.1.1
      simpa [g] using (show (S.inflate x) ∈ S.tile s.1 ×ˢ Set.Icc (-S.w s.1) 0 from ⟨hiL, hhL⟩)
    have heR : r ∈ S.prismC (S.inflate x) := by
      apply (S.mem_prism_iff _ _ _).1
      exact ⟨he.2 ▸ S.branch_sub e.2 h.1.2, h.2.2⟩
    have ht : pairState l r = s := by
      rcases s with ⟨b, c, q⟩
      simp [pairState, l, r]
    obtain ⟨p, hp, hchildren⟩ := hbij.2.2 (show (l,r) ∈ S.pairC Fam (S.inflate x) from
      ⟨heL, heR, ht.symm ▸ hs⟩)
    have hcL : P.childPrism x p.1 = l := congrArg Prod.fst hchildren
    have hcR : P.childPrism x p.2 = r := congrArg Prod.snd hchildren
    have eqL := S.parent_eq_of_child_branch P x hgood p.1 hp.1 e.1
      (by rw [hcL]; exact he.1) (by rw [hcL]; simpa [l, inflate] using h.1.1)
    have eqR := S.parent_eq_of_child_branch P x hgood p.2 hp.2.1 e.2
      (by rw [hcR]; exact he.2) (by rw [hcR]; exact h.1.2)
    rw [hcL] at eqL
    rw [hcR] at eqR
    have hParent : pairState p.1 p.2 = S.pairParentState s e := by
      rw [eqL, eqR]
      simp [pairState, pairParentState, l, r, map_add, map_sub]
    exact hout (hParent ▸ hp.2.2)
  have hRegion : MeasurableSet region := (S.pairBranch_measurableSet s e).prod
    (measurableSet_Icc.inter (measurableSet_Icc.preimage (measurable_sub_const _)))
  have hinflate : MeasurePreserving S.inflate (μ.prod (volume : Measure ℝ)) (μ.prod (volume : Measure ℝ)) :=
    S.joint_inflate_measurePreserving μ
  have hz : (μ.prod (volume : Measure ℝ)) region = 0 := by
    rw [← hinflate.map_eq, Measure.map_apply hinflate.measurable hRegion]
    exact measure_eq_zero_iff_ae_notMem.mpr hn
  simp only [region, Measure.prod_prod] at hz
  have hBranchZero : μ (S.pairBranch s e) = 0 := (mul_eq_zero.mp hz).resolve_right hh
  rw [S.pairBranch_eq_image, ← Set.image_image (fun x => S.γ (S.dq e.1) + x) S.Φ,
    Set.image_add_left, measure_preimage_add, S.haar_image_exact μ _ (S.pairContact_measurableSet _)] at hBranchZero
  exact (mul_eq_zero.mp hBranchZero).resolve_left (by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    exact inv_pos.mpr (by linarith [S.lam_gt]))

open Classical in
/-- The incoming contact equation restricted to the given closed family.
It is the left incidence equation when each physical-overlap state has
positive height and the indexed edges are grouped by their parents. -/
theorem pairContact_measure_eq_in_closed (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (Fam : Set (B × B × Q))
    (hclosed : ∀ x, ∀ p₁ ∈ S.prismC x, ∀ p₂ ∈ S.prismC x, pairState p₁ p₂ ∈ Fam →
      pairState (P.childPrism x p₁) (P.childPrism x p₂) ∈ Fam)
    (s : B × B × Q) (hs : s ∈ Fam) (hh : (volume : Measure ℝ) (S.pairHeight s) ≠ 0) :
    μ (S.pairContact s) =
      ∑ e ∈ Finset.univ.filter (fun e : E × E =>
        (S.letter e.1 = s.1 ∧ S.letter e.2 = s.2.1) ∧ S.pairParentState s e ∈ Fam),
        ENNReal.ofReal S.lam⁻¹ * μ (S.pairContact (S.pairParentState s e)) := by
  classical
  rw [S.pairContact_measure_eq μ]
  symm
  apply Finset.sum_subset (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
  intro e he hnot
  have hlabels := (Finset.mem_filter.mp he).2
  have hout : S.pairParentState s e ∉ Fam := by
    intro hin
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlabels, hin⟩)
  rw [S.pairParent_contact_null μ P hdense Fam hclosed s hs hh e hlabels hout, mul_zero]

/-- **The degree formula of the second lift.** -/
theorem pair_formula (P : S.Presentation) (hdense : Dense (Set.range S.γ)) (Fam : Set (B × B × Q))
    (hclosed : ∀ x, ∀ p₁ ∈ S.prismC x, ∀ p₂ ∈ S.prismC x, pairState p₁ p₂ ∈ Fam →
      pairState (P.childPrism x p₁) (P.childPrism x p₂) ∈ Fam)
    (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    ∃ N : ℕ, (∀ᵐ x ∂(μ.prod volume), S.pC Fam x = N) ∧
      (N : ℝ≥0∞) * (μ.prod volume) F =
        ∑' s : B × B × Q, Fam.indicator (fun s => (μ.prod volume) (S.pairPrism s)) s := by
  obtain ⟨N, hN⟩ := S.pC_ae_const P hdense Fam hclosed μ
  refine ⟨N, hN, ?_⟩
  rw [← S.lintegral_pC_eq μ Fam F hF huniq]
  have hae : ∀ᵐ x ∂((μ.prod volume).restrict F), (N : ℝ≥0∞) = (S.pC Fam x : ℝ≥0∞) := by
    filter_upwards [ae_restrict_of_ae hN] with x hx
    rw [hx]
  rw [← setLIntegral_const, lintegral_congr_ae hae]

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
