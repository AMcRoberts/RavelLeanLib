import Foundations.Substitutions.Geometry.DegreeFormula

/-! # The adelic section: an interlacing family exists in internal coordinates

Order the translated tiles lexicographically by a translation-invariant linear order on `Q` and then by letter.
The selected part of the prism of `(0, b)` is the set of points where `(0, b)` is the least covering tile:
`S_b = {y ∈ prism_b : ∀ (q', b'), y − g q' ∈ prism_{b'} → (0, b) ≤ (q', b')}`. By translation invariance,
`x − g q ∈ S_b` iff `(q, b)` is the least tile over `x`; so exactly one tile is selected over every covered point
(`selected_count`), the selected parts tile the compact model once, and unfolding (`lintegral_lattice_sum`) gives

  `section_formula`: Σ_b (μ × Leb)(S_b) = (μ × Leb)(F),
  `adelic_interlacing`: d · Σ_b (μ × Leb)(S_b) = Σ_b μ(R_b) · w_b.

This is the model's interlacing weight (values 0/1), available unconditionally in the internal (adelic)
coordinate — the multiplicity-one Stepanov input of Update 69 without the BBJS clopen-set hypothesis. What the
trace argument still needs is the integral structure of the selected-part measures (Boolean combinations of
translated Rauzy prisms).
-/

namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations.FiniteAdelicCarrier.Executable Filter Topology
open scoped ENNReal NNReal

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  (μ : Measure T) [μ.IsAddHaarMeasure]

omit [DecidableEq E] in
/-- **Unfolding a lattice sum over a fundamental domain.** -/
theorem lintegral_lattice_sum (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    (f : T × ℝ → ℝ≥0∞) (hfm : Measurable f) :
    ∫⁻ x in F, ∑' q : Q, f (x - S.g q) ∂(μ.prod volume) = ∫⁻ y, f y ∂(μ.prod volume) := by
  have hfd := S.isAddFundamentalDomain_op μ F hF huniq
  have h2 := hfd.lintegral_eq_tsum'' f
  rw [← lintegral_tsum (μ := (μ.prod volume).restrict F) (f := fun g x => f (g +ᵥ x))
    fun g => (hfm.comp (measurable_const_vadd g)).aemeasurable] at h2
  rw [h2]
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
  rw [← e.tsum_eq]
  refine tsum_congr fun q => ?_
  have hv : (e q +ᵥ x) = x - S.g q := by
    show x + AddOpposite.unop (AddOpposite.op (S.g (-q))) = x - S.g q
    simp [sub_eq_add_neg]
  show f (x - S.g q) = f (e q +ᵥ x)
  rw [hv]

variable [LinearOrder Q] [IsOrderedAddMonoid Q] [LinearOrder B]

/-- The selected part of the prism of `(0, b)`: where `(0, b)` is the least covering tile. -/
def selPart (b : B) : Set (T × ℝ) :=
  {y | y ∈ S.prism b ∧ ∀ (q' : Q) (b' : B), y - S.g q' ∈ S.prism b' → toLex ((0 : Q), b) ≤ toLex (q', b')}

omit [DecidableEq E] [Countable Q] [ProperSpace T] [IsOrderedAddMonoid Q] in
theorem selPart_eq (b : B) : S.selPart b =
    S.prism b ∩ ⋂ (p : Q × B) (_ : ¬ toLex ((0 : Q), b) ≤ toLex p), {y | y - S.g p.1 ∉ S.prism p.2} := by
  ext y
  simp only [selPart, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hmem => hp (h2 p.1 p.2 hmem)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun q' b' hmem => by_contra fun hn => h2 (q', b') hn hmem⟩

omit [DecidableEq E] [ProperSpace T] [IsOrderedAddMonoid Q] in
theorem selPart_measurableSet (b : B) : MeasurableSet (S.selPart b) := by
  rw [selPart_eq]
  refine (S.prism_measurableSet b).inter (MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ => ?_)
  exact ((S.prism_measurableSet p.2).preimage (measurable_sub_const _)).compl

omit [DecidableEq E] [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] in
/-- `x − g q ∈ S_b` iff `(q, b)` is the least tile over `x`. -/
theorem mem_selPart_iff (x : T × ℝ) (q : Q) (b : B) :
    x - S.g q ∈ S.selPart b ↔ (q, b) ∈ S.prismC x ∧ ∀ p ∈ S.prismC x, toLex (q, b) ≤ toLex p := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(S.mem_prism_iff x q b).1 h1, fun p hp => ?_⟩
    have hp' : x - S.g q - S.g (p.1 - q) ∈ S.prism p.2 := by
      have : x - S.g q - S.g (p.1 - q) = x - S.g p.1 := by rw [map_sub]; abel
      rw [this]; exact (S.mem_prism_iff x p.1 p.2).2 hp
    have := h2 (p.1 - q) p.2 hp'
    rcases (Prod.Lex.le_iff).1 this with h | ⟨h0, hb⟩
    · exact (Prod.Lex.le_iff).2 (Or.inl (by simpa using (sub_pos.1 h)))
    · exact (Prod.Lex.le_iff).2 (Or.inr ⟨by simpa [sub_eq_zero, eq_comm] using h0, hb⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨(S.mem_prism_iff x q b).2 h1, fun q' b' hmem => ?_⟩
    have hp : (q + q', b') ∈ S.prismC x := by
      have : x - S.g q - S.g q' = x - S.g (q + q') := by rw [map_add]; abel
      rw [← S.mem_prism_iff, ← this]; exact hmem
    have := h2 _ hp
    rcases (Prod.Lex.le_iff).1 this with h | ⟨h0, hb⟩
    · exact (Prod.Lex.le_iff).2 (Or.inl (by simpa using h))
    · exact (Prod.Lex.le_iff).2 (Or.inr ⟨(by simpa using h0 : q' = 0).symm, hb⟩)

omit [DecidableEq E] [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] in
/-- **Exactly one tile is selected over a covered point.** -/
theorem selected_count (x : T × ℝ) (hx : (S.prismC x).Nonempty) :
    ∑' q : Q, ∑ b, (S.selPart b).indicator (1 : T × ℝ → ℝ≥0∞) (x - S.g q) = 1 := by
  classical
  obtain ⟨p0, hp0, hmin⟩ := (S.prismC_finite x).toFinset.exists_min_image (fun p => toLex p)
    ((Set.Finite.toFinset_nonempty _).2 hx)
  rw [Set.Finite.mem_toFinset] at hp0
  have hsel : ∀ q b, (S.selPart b).indicator (1 : T × ℝ → ℝ≥0∞) (x - S.g q) =
      if (q, b) = p0 then 1 else 0 := by
    intro q b
    by_cases hq : (q, b) = p0
    · rw [if_pos hq, Set.indicator_of_mem]
      · rfl
      · rw [S.mem_selPart_iff, hq]
        exact ⟨hp0, fun p hp => hmin p ((S.prismC_finite x).mem_toFinset.2 hp)⟩
    · rw [if_neg hq, Set.indicator_of_notMem]
      rw [S.mem_selPart_iff]
      rintro ⟨hmem, hle⟩
      apply hq
      have h1 := hle p0 hp0
      have h2 := hmin (q, b) ((S.prismC_finite x).mem_toFinset.2 hmem)
      exact toLex.injective (le_antisymm h1 h2)
  simp_rw [hsel]
  have hinner : ∀ q : Q, ∑ b, (if (q, b) = p0 then (1 : ℝ≥0∞) else 0) = if q = p0.1 then 1 else 0 := by
    intro q
    by_cases hq : q = p0.1
    · subst hq
      rw [if_pos rfl, Finset.sum_eq_single p0.2]
      · simp
      · intro b _ hb; rw [if_neg]; intro h; exact hb (congrArg Prod.snd h)
      · simp
    · rw [if_neg hq]
      exact Finset.sum_eq_zero fun b _ => if_neg fun h => hq (congrArg Prod.fst h)
  simp_rw [hinner]
  exact tsum_ite_eq p0.1 1

/-- **The section formula.** -/
theorem section_formula (P : S.Presentation) (hdense : Dense (Set.range S.γ)) (F : Set (T × ℝ))
    (hF : MeasurableSet F) (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    ∑ b, (μ.prod volume) (S.selPart b) = (μ.prod volume) F := by
  have hfm : Measurable fun y : T × ℝ => ∑ b, (S.selPart b).indicator (1 : T × ℝ → ℝ≥0∞) y :=
    Finset.measurable_sum _ fun b _ => measurable_one.indicator (S.selPart_measurableSet b)
  have hunf := S.lintegral_lattice_sum μ F hF huniq _ hfm
  rw [lintegral_finsetSum _ fun b _ => measurable_one.indicator (S.selPart_measurableSet b)] at hunf
  simp_rw [lintegral_indicator_one (S.selPart_measurableSet _)] at hunf
  rw [← hunf]
  have hae : ∀ᵐ x ∂((μ.prod volume).restrict F),
      ∑' q : Q, ∑ b, (S.selPart b).indicator (1 : T × ℝ → ℝ≥0∞) (x - S.g q) = 1 := by
    filter_upwards [ae_restrict_of_ae (S.cC_ae_eq_generic P hdense μ)] with x hx
    apply S.selected_count x
    have hpos : 0 < S.cC x := by
      rw [hx]; unfold genericDegree; exact S.one_le_degree _
    unfold cC at hpos
    exact Set.nonempty_of_ncard_ne_zero hpos.ne'
  rw [lintegral_congr_ae hae, setLIntegral_one]

/-- **Adelic interlacing.** The selected parts carry exactly `1/d` of the prism measure. -/
theorem adelic_interlacing (P : S.Presentation) (hdense : Dense (Set.range S.γ)) (F : Set (T × ℝ))
    (hF : MeasurableSet F) (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F) :
    (S.genericDegree : ℝ≥0∞) * ∑ b, (μ.prod volume) (S.selPart b) =
      ∑ b, μ (S.tile b) * ENNReal.ofReal (S.w b) := by
  rw [S.section_formula μ P hdense F hF huniq, S.degree_formula μ P hdense F hF huniq]

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
