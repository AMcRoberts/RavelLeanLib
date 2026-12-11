import Foundations.Substitutions.Geometry.InflationCount
import Foundations.Substitutions.Geometry.CompactModelBridge

/-! # Inflation as an automorphism of the compact model, and the descended count

The ambient inflation `(z, s) ↦ (Φ z, λ s)` is an additive automorphism of `T × ℝ` carrying the
return lattice onto itself (`g (A q) = inflate (g q)` and `A` is bijective), hence an additive
automorphism `modelInflate` of the compact model.  It is a homeomorphism, expands the flow
direction (`modelInflate (τ s) = τ (λ s)`), and the covering count `cC` descends to the model as
`cX`, with closed superlevel sets. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable Filter Topology

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

/-- Inflation as an additive equivalence of the ambient group. -/
noncomputable def inflateEquiv : T × ℝ ≃+ T × ℝ where
  toFun := S.inflate
  invFun := S.deflate
  left_inv x := by
    have := S.lam_pos
    refine Prod.ext ?_ ?_
    · simp [inflate, deflate]
    · simp only [inflate, deflate]; field_simp
  right_inv := S.inflate_deflate
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · simp [inflate]
    · simp [inflate, mul_add]

theorem inflateEquiv_apply (x : T × ℝ) : S.inflateEquiv x = S.inflate x := rfl

theorem inflateEquiv_g (q : Q) : S.inflateEquiv (S.g q) = S.g (S.A q) := by
  rw [S.g_A]; rfl

theorem map_inflateEquiv_returnLattice :
    S.returnLattice.map S.inflateEquiv.toAddMonoidHom = S.returnLattice := by
  ext y
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨x, ⟨q, rfl⟩, rfl⟩
    exact ⟨S.A q, (S.inflateEquiv_g q).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨S.g (S.A.symm q), ⟨S.A.symm q, rfl⟩, by
      simpa using S.inflateEquiv_g (S.A.symm q)⟩

/-- **Inflation on the compact model.** -/
noncomputable def modelInflate : S.CompactModel ≃+ S.CompactModel :=
  QuotientAddGroup.congr S.returnLattice S.returnLattice S.inflateEquiv
    S.map_inflateEquiv_returnLattice

theorem modelInflate_mk (x : T × ℝ) :
    S.modelInflate (QuotientAddGroup.mk x) = QuotientAddGroup.mk (S.inflate x) := rfl

/-- An indexed return word acts on the joint compact base by inflation
to the word's depth. All joint prefix translations are lattice vectors.
The conclusion concerns the base point, so it does not identify the
marked prism lifts over that point. -/
theorem modelInflate_return_word (edges : List E) (x : T × ℝ) :
    (QuotientAddGroup.mk (edges.foldl (fun z e => S.g (S.dq e) + S.inflate z) x) :
      S.CompactModel) = (S.modelInflate^[edges.length]) (QuotientAddGroup.mk x) := by
  induction edges generalizing x with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]
    have hz : (QuotientAddGroup.mk (S.g (S.dq e)) : S.CompactModel) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨S.dq e, rfl⟩
    change (S.modelInflate^[es.length])
      ((QuotientAddGroup.mk' S.returnLattice) (S.g (S.dq e) + S.inflate x)) = _
    rw [map_add, show (QuotientAddGroup.mk' S.returnLattice) (S.g (S.dq e)) = 0 from hz,
      zero_add, S.modelInflate_mk]
    rfl

theorem modelInflate_symm_mk (x : T × ℝ) :
    S.modelInflate.symm (QuotientAddGroup.mk x) = QuotientAddGroup.mk (S.deflate x) := rfl

theorem inflate_continuous : Continuous S.inflate :=
  (S.Φ_cont.comp continuous_fst).prodMk (continuous_const.mul continuous_snd)

theorem deflate_continuous : Continuous S.deflate :=
  (S.Φ_cont'.comp continuous_fst).prodMk (continuous_snd.div_const _)

theorem modelInflate_continuous : Continuous S.modelInflate := by
  have h : Continuous (S.modelInflate ∘ (QuotientAddGroup.mk : T × ℝ → S.CompactModel)) := by
    have : S.modelInflate ∘ (QuotientAddGroup.mk : T × ℝ → S.CompactModel) =
        QuotientAddGroup.mk ∘ S.inflate := by funext x; rfl
    rw [this]; exact continuous_quotient_mk'.comp S.inflate_continuous
  exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 h

theorem modelInflate_symm_continuous : Continuous S.modelInflate.symm := by
  have h : Continuous (S.modelInflate.symm ∘ (QuotientAddGroup.mk : T × ℝ → S.CompactModel)) := by
    have : S.modelInflate.symm ∘ (QuotientAddGroup.mk : T × ℝ → S.CompactModel) =
        QuotientAddGroup.mk ∘ S.deflate := by funext x; rfl
    rw [this]; exact continuous_quotient_mk'.comp S.deflate_continuous
  exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 h

/-- The flow of the compact model as an additive homomorphism. -/
noncomputable def flowHom : ℝ →+ S.CompactModel :=
  (QuotientAddGroup.mk' S.returnLattice).comp (AddMonoidHom.inr T ℝ)

theorem flowHom_apply (s : ℝ) : S.flowHom s = QuotientAddGroup.mk ((0, s) : T × ℝ) := rfl

theorem flowHom_continuous : Continuous S.flowHom :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem modelInflate_flowHom (s : ℝ) : S.modelInflate (S.flowHom s) = S.flowHom (S.lam * s) := by
  rw [flowHom_apply, flowHom_apply, modelInflate_mk]
  simp [inflate]

/-- If `γ(Q)` is dense in `T` the flow is dense in the compact model. -/
theorem flowHom_denseRange (hdense : Dense (Set.range S.γ)) : DenseRange S.flowHom := by
  have h1 : Dense ((QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' (Set.range S.γ ×ˢ Set.univ)) :=
    (QuotientAddGroup.mk_surjective (s := S.returnLattice)).denseRange.dense_image
      continuous_quotient_mk' (hdense.prod dense_univ)
  refine h1.mono ?_
  rintro _ ⟨⟨z, s⟩, ⟨⟨q, rfl⟩, -⟩, rfl⟩
  refine ⟨s - S.v q, ?_⟩
  rw [flowHom_apply]
  apply QuotientAddGroup.eq.2
  refine ⟨q, ?_⟩
  simp only [g, AddMonoidHom.prod_apply]
  ext <;> simp

/-- The covering count on the compact model. -/
noncomputable def cX : S.CompactModel → ℕ :=
  Quotient.lift S.cC (by
    intro x y hxy
    have h : -x + y ∈ S.returnLattice := QuotientAddGroup.leftRel_apply.mp hxy
    exact (S.cC_eq_of_sub_mem x y (by simpa [sub_eq_add_neg, add_comm] using h)).symm)

theorem cX_mk (x : T × ℝ) : S.cX (QuotientAddGroup.mk x) = S.cC x := rfl

theorem isClosed_cX_ge (j : ℕ) : IsClosed {ω : S.CompactModel | j ≤ S.cX ω} := by
  rw [← isOpen_compl_iff]
  have : {ω : S.CompactModel | j ≤ S.cX ω}ᶜ =
      (QuotientAddGroup.mk : T × ℝ → S.CompactModel) '' {x | ¬ j ≤ S.cC x} := by
    ext ω
    induction ω using QuotientAddGroup.induction_on with
    | H x =>
      constructor
      · intro h; exact ⟨x, h, rfl⟩
      · rintro ⟨y, hy, hyx⟩ h
        have : S.cC y = S.cC x := by
          have h1 := (QuotientAddGroup.eq.1 hyx)
          have h2 : x - y ∈ S.returnLattice := by simpa [sub_eq_add_neg, add_comm] using h1
          exact (S.cC_eq_of_sub_mem y x h2).symm
        exact hy (by simpa [this, cX_mk] using h)
  rw [this]
  exact QuotientAddGroup.isOpenMap_coe _ (S.isClosed_cC_ge j).isOpen_compl

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
