/- Ravel Project, various models
**Norms for cyclic translation groups** of an integral formal group law (step (b)2).

* `coeffIdeal I`: the ideal `I·A⟦U⟧` of series with coefficients in `I`; closed when `I` is.
* `IntFGL.transSeries_sub_X_mem`, `IntFGL.trans_sub_mem`: translation by an `I`-point is the
  identity modulo `I·A⟦U⟧`.
* `IntFGL.norm`, `IntFGL.norm_invariant`: for a point `h` with `[q+1] h = 0`, the norm
  `N(φ) = ∏_{k ≤ q} T_{[k]h} φ` is `T_h`-invariant.
* `IntFGL.norm_sub_pow_mem`: `N(φ) ≡ φ^(q+1)` modulo `I·A⟦U⟧`.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralTranslation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology Filter Topology

section CoeffIdeal
variable {A : Type*} [CommRing A] {σ : Type*}

/-- Power series with all coefficients in `I`. -/
def coeffIdeal (I : Ideal A) : Ideal (MvPowerSeries σ A) where
  carrier := {f | ∀ d, coeff d f ∈ I}
  add_mem' ha hb d := by rw [map_add]; exact I.add_mem (ha d) (hb d)
  zero_mem' d := by rw [map_zero]; exact I.zero_mem
  smul_mem' c f hf d := by
    classical
    rw [smul_eq_mul, coeff_mul]; exact I.sum_mem fun x _ => I.mul_mem_left _ (hf _)

theorem mem_coeffIdeal {I : Ideal A} {f : MvPowerSeries σ A} :
    f ∈ coeffIdeal I ↔ ∀ d, coeff d f ∈ I := Iff.rfl

theorem C_mem_coeffIdeal {I : Ideal A} {a : A} (ha : a ∈ I) :
    (C a : MvPowerSeries σ A) ∈ coeffIdeal I := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact ha
  · exact I.zero_mem

theorem isClosed_coeffIdeal [UniformSpace A] {I : Ideal A} (hI : IsClosed (I : Set A)) :
    IsClosed ((coeffIdeal (σ := σ) I : Ideal (MvPowerSeries σ A)) : Set (MvPowerSeries σ A)) := by
  have h : ((coeffIdeal (σ := σ) I : Ideal (MvPowerSeries σ A)) : Set (MvPowerSeries σ A)) =
      ⋂ d, (fun f : MvPowerSeries σ A => coeff d f) ⁻¹' (I : Set A) := by
    ext f; simp [mem_coeffIdeal]
  rw [h]
  exact isClosed_iInter fun d => hI.preimage (uniformContinuous_coeff A d).continuous

end CoeffIdeal

section Norm
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

namespace IntFGL
variable {σ : Type*} [Fintype σ] (G : IntFGL A σ) (J : TopNilIdeal A)

/-- `F(U, t) ≡ U` modulo `I·A⟦U⟧`. -/
theorem transSeries_sub_X_mem {t : σ → A} (ht : ∀ i, t i ∈ J.I) (i : σ) :
    G.transSeries J ht i - X i ∈ coeffIdeal (σ := σ) J.I := by
  classical
  set R := G.F i - X (Sum.inl i) with hRdef
  have hR : ∀ d : σ ⊕ σ →₀ ℕ, coeff d R ≠ 0 → ∃ k, d (Sum.inr k) ≠ 0 := by
    intro d hd
    by_contra h
    simp only [not_exists, not_not] at h
    let d' : σ →₀ ℕ := Finsupp.comapDomain Sum.inl d Sum.inl_injective.injOn
    have hdd : Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) d' = d := by
      ext x
      rcases x with a | b
      · change Finsupp.embDomain _ d' ((Function.Embedding.inl : σ ↪ σ ⊕ σ) a) = _
        rw [Finsupp.embDomain_apply_self]
        rfl
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
        exact (h b).symm
    apply hd
    rw [← hdd, ← coeff_killCompl, hRdef, map_sub, G.unitL,
      show killCompl (Function.Embedding.inl : σ ↪ σ ⊕ σ) (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) A) =
        X i from killCompl_X (e := Function.Embedding.inl) i, sub_self, map_zero]
  have hsum := hasSum_aeval (hasEval_transPt J ht) R
  have hterm : ∀ d : σ ⊕ σ →₀ ℕ, coeff d R • (d.prod fun s e => transPt t s ^ e) ∈
      coeffIdeal (σ := σ) J.I := by
    intro d
    by_cases hd : coeff d R = 0
    · rw [hd, zero_smul]; exact Submodule.zero_mem _
    · obtain ⟨k, hk⟩ := hR d hd
      have hks : Sum.inr k ∈ d.support := Finsupp.mem_support_iff.mpr hk
      rw [MvPowerSeries.smul_eq_C_mul, Finsupp.prod, ← Finset.mul_prod_erase _ _ hks]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ?_ _
        (Nat.pos_of_ne_zero hk)))
      exact C_mem_coeffIdeal (ht k)
  have hmem : aeval (hasEval_transPt J ht) R ∈ coeffIdeal (σ := σ) J.I :=
    (isClosed_coeffIdeal J.closed).mem_of_tendsto hsum
      (Eventually.of_forall fun s => Ideal.sum_mem _ fun d _ => hterm d)
  rw [hRdef, map_sub, aeval_X'] at hmem
  exact hmem

/-- **Translation by an `I`-point is the identity modulo `I·A⟦U⟧`.** -/
theorem trans_sub_mem {t : σ → A} (ht : ∀ i, t i ∈ J.I) (φ : MvPowerSeries σ A) :
    G.trans J ht φ - φ ∈ coeffIdeal (σ := σ) J.I := by
  refine denseRange_toMvPowerSeries.induction_on (p := fun φ =>
    G.trans J ht φ - φ ∈ coeffIdeal (σ := σ) J.I) φ ?_ ?_
  · exact (isClosed_coeffIdeal J.closed).preimage
      ((G.continuous_trans J ht).sub continuous_id)
  · intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      change G.trans J ht ((MvPolynomial.C a : MvPolynomial σ A) : MvPowerSeries σ A) - _ ∈ _
      rw [MvPolynomial.coe_C, G.trans_C, sub_self]; exact Submodule.zero_mem _
    | add p q hp hq =>
      change G.trans J ht ((p + q : MvPolynomial σ A) : MvPowerSeries σ A) - _ ∈ _
      rw [MvPolynomial.coe_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      change G.trans J ht ((p * MvPolynomial.X i : MvPolynomial σ A) : MvPowerSeries σ A) - _ ∈ _
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, G.trans_X]
      have : G.trans J ht (p : MvPowerSeries σ A) * G.transSeries J ht i - (p : MvPowerSeries σ A) * X i =
          (G.trans J ht (p : MvPowerSeries σ A) - (p : MvPowerSeries σ A)) * G.transSeries J ht i +
            (p : MvPowerSeries σ A) * (G.transSeries J ht i - X i) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
        (Ideal.mul_mem_left _ _ (G.transSeries_sub_X_mem J ht i))

/-- **Norm** of `φ` along the cyclic group generated by `h`: `∏_{k ≤ q} T_{[k]h} φ`. -/
def norm (h : σ → A) (hh : ∀ i, h i ∈ J.I) (q : ℕ) (φ : MvPowerSeries σ A) :
    MvPowerSeries σ A :=
  ∏ k ∈ Finset.range (q + 1), G.trans J (G.nsmulPt J h hh k).2 φ

/-- **The norm is invariant** under `T_h` when `[q+1] h = 0`. -/
theorem norm_invariant (h : σ → A) (hh : ∀ i, h i ∈ J.I) (q : ℕ)
    (hord : (G.nsmulPt J h hh (q + 1)).1 = 0) (φ : MvPowerSeries σ A) :
    G.trans J hh (G.norm J h hh q φ) = G.norm J h hh q φ := by
  have hstep : ∀ k, G.trans J hh (G.trans J (G.nsmulPt J h hh k).2 φ) =
      G.trans J (G.nsmulPt J h hh (k + 1)).2 φ := fun k => by
    rw [← G.trans_nsmulPt_succ J h hh k]; rfl
  have hlast : G.trans J (G.nsmulPt J h hh (q + 1)).2 φ = G.trans J (G.nsmulPt J h hh 0).2 φ := by
    rw [G.trans_congr J _ (fun _ => J.I.zero_mem) hord, G.trans_zero]
    change φ = G.trans J (fun _ => J.I.zero_mem) φ
    rw [G.trans_zero]; rfl
  unfold norm
  rw [map_prod]
  simp only [hstep]
  conv_lhs => rw [Finset.prod_range_succ, hlast]
  conv_rhs => rw [Finset.prod_range_succ']

/-- **The norm reduces to the `(q+1)`-st power** modulo `I·A⟦U⟧`. -/
theorem norm_sub_pow_mem (h : σ → A) (hh : ∀ i, h i ∈ J.I) (q : ℕ) (φ : MvPowerSeries σ A) :
    G.norm J h hh q φ - φ ^ (q + 1) ∈ coeffIdeal (σ := σ) J.I := by
  rw [← Ideal.Quotient.eq]
  unfold norm
  rw [map_prod, map_pow]
  have : ∀ k ∈ Finset.range (q + 1),
      Ideal.Quotient.mk (coeffIdeal (σ := σ) J.I) (G.trans J (G.nsmulPt J h hh k).2 φ) =
        Ideal.Quotient.mk (coeffIdeal (σ := σ) J.I) φ := fun k _ =>
    Ideal.Quotient.eq.mpr (G.trans_sub_mem J _ φ)
  rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]

end IntFGL

end Norm

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
