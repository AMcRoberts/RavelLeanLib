/- Ravel Project, various models
**Step cotangents and step kernels** (step (c)).

* `linPart`: `f ↦ (coeff e_i f)_i`; on `I_X = ordIdeal 1` it is onto with kernel `ordIdeal 2`.
* `jacMap ψ`: `e_j ↦ linPart (ψ j)`; `linPart_mem_range_of_mem_span`: `linPart (I_ψ) ⊆ range dψ`.
* `cotangentEquiv`: `I_X ⧸ (I_ψ ⊔ ordIdeal 2) ≃ₗ[A] (σ → A) ⧸ range dψ`.
* `jacMap_comp` (chain rule): `d(ψ ∘ Γ) = dΓ ∘ dψ`, and `latticeEquiv`:
  `dΓ(A^g) ⧸ d(ψ∘Γ)(A^g) ≃ₗ[A] (σ → A) ⧸ range dψ` when `dΓ` is injective.
* `stepKernelEquiv`: if `A⟦X⟧` is free over `A⟦ψ⟧` on `b : Fin N → A⟦X⟧`, then
  `B = A⟦X⟧ ⧸ I_ψ ≃ₗ[A] (Fin N → A)`.
* `evalB_injective`: evaluation at `N` distinct zeros of `ψ` embeds `B ↪ (P → A)`
  (interpolating products `∏_{q ≠ p} (X_{i_q} - x_q)` give `M · Q = diag(d)`, `d_p ≠ 0`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientSubgroup
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology


section StepKernel
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem subst_sub_C_mem_span {ψ : σ → MvPowerSeries σ A} (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
    (r : MvPowerSeries σ A) :
    MvPowerSeries.subst ψ r - C (constantCoeff r) ∈ Ideal.span (Set.range ψ) := by
  have hψ := hasSubst_of_constantCoeff_zero hψ0
  obtain ⟨g, -, hg⟩ := exists_eq_sum_X_mul (r := 0)
    (mem_ordIdeal_one.mpr (by simp) : r - C (constantCoeff r) ∈ ordIdeal 1)
  have e : MvPowerSeries.subst ψ r - C (constantCoeff r) =
      MvPowerSeries.subst ψ (r - C (constantCoeff r)) := by
    rw [← coe_substAlgHom hψ, map_sub, coe_substAlgHom, subst_C]
  rw [e, hg, ← coe_substAlgHom hψ, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul, coe_substAlgHom, subst_X hψ]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable {ψ : σ → MvPowerSeries σ A} (hψ0 : ∀ i, constantCoeff (ψ i) = 0) {N : ℕ}
  {b : Fin N → MvPowerSeries σ A}
  (hb : Function.Bijective
    (fun r : Fin N → MvPowerSeries σ A => ∑ k, MvPowerSeries.subst ψ (r k) * b k))

/-- `a ↦ [∑ a_k b_k] ∈ B = A⟦X⟧ ⧸ I_ψ`. -/
def stepQuotMap (ψ : σ → MvPowerSeries σ A) (b : Fin N → MvPowerSeries σ A) :
    (Fin N → A) →ₗ[A] (MvPowerSeries σ A ⧸ Ideal.span (Set.range ψ)) :=
  (Ideal.Quotient.mkₐ A (Ideal.span (Set.range ψ))).toLinearMap ∘ₗ
    { toFun := fun a => ∑ k, a k • b k
      map_add' := fun a a' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum, smul_smul] }

theorem stepQuotMap_apply (a : Fin N → A) :
    stepQuotMap ψ b a = Ideal.Quotient.mk _ (∑ k, C (a k) * b k) := by
  change Ideal.Quotient.mk _ (∑ k, a k • b k) = _
  simp only [smul_eq_C_mul]

include hψ0 hb in
theorem stepQuotMap_bijective : Function.Bijective (stepQuotMap ψ b) := by
  have hψ := hasSubst_of_constantCoeff_zero hψ0
  constructor
  · intro a a' haa
    rw [← sub_eq_zero, ← map_sub] at haa
    rw [← sub_eq_zero]
    set a₀ := a - a'
    rw [stepQuotMap_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_range_iff_exists_fun] at haa
    obtain ⟨h, hh⟩ := haa
    choose r hr using fun i => hb.2 (h i)
    have key : (fun k => (C (a₀ k) : MvPowerSeries σ A)) = fun k => ∑ i, r i k * X i := by
      apply hb.1
      change ∑ k, MvPowerSeries.subst ψ (C (a₀ k)) * b k =
        ∑ k, MvPowerSeries.subst ψ (∑ i, r i k * X i) * b k
      have hs : ∀ k, MvPowerSeries.subst ψ (∑ i, r i k * X i) =
          ∑ i, MvPowerSeries.subst ψ (r i k) * ψ i := fun k => by
        rw [← coe_substAlgHom hψ, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, coe_substAlgHom, subst_X hψ]
      simp only [subst_C, hs, Finset.sum_mul]
      rw [← hh, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hr i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    funext k
    have := congrArg constantCoeff (congrFun key k)
    rw [constantCoeff_C, map_sum] at this
    simpa using this
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := hb.2 f
    refine ⟨fun k => constantCoeff (r k), ?_⟩
    rw [stepQuotMap_apply, Ideal.Quotient.eq, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [← sub_mul, ← neg_sub, neg_mul]
    exact neg_mem_iff.mpr (Ideal.mul_mem_right _ _ (subst_sub_C_mem_span hψ0 (r k)))

/-- **The step kernel ring is free over `A`**: `B = A⟦X⟧ ⧸ I_ψ ≃ₗ[A] (Fin N → A)`. -/
def stepKernelEquiv : (MvPowerSeries σ A ⧸ Ideal.span (Set.range ψ)) ≃ₗ[A] (Fin N → A) :=
  (LinearEquiv.ofBijective _ (stepQuotMap_bijective hψ0 hb)).symm

theorem stepKernelEquiv_symm_apply (a : Fin N → A) :
    (stepKernelEquiv hψ0 hb).symm a = Ideal.Quotient.mk _ (∑ k, C (a k) * b k) :=
  stepQuotMap_apply a

end StepKernel

/-- **Interpolation matrices**: `M · Q = diag(d)` with all `d_p ≠ 0` and `|P| = N` force
`M *ᵥ a = 0 → a = 0`. -/
theorem eq_zero_of_mul_eq_diagonal {A : Type*} [CommRing A] [IsDomain A] {P : Type*} [Fintype P]
    [DecidableEq P] {N : ℕ} (e : P ≃ Fin N) (M : Matrix P (Fin N) A) (Q : Matrix (Fin N) P A)
    (d : P → A) (hd : ∀ p, d p ≠ 0) (hMQ : M * Q = Matrix.diagonal d) {a : Fin N → A}
    (ha : M.mulVec a = 0) : a = 0 := by
  set M' : Matrix P P A := M.submatrix id e
  have h1 : M' * Q.submatrix e id = Matrix.diagonal d := by
    rw [Matrix.submatrix_mul_equiv M Q id e id, hMQ, Matrix.submatrix_id_id]
  have hdet : M'.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_diagonal] at this
    exact Finset.prod_ne_zero_iff.mpr (fun p _ => hd p) this.symm
  have hv : M'.mulVec (a ∘ e) = 0 := by
    funext z
    exact (Equiv.sum_comp e (fun k => M z k * a k)).trans (congrFun ha z)
  have h2 : M'.det • (a ∘ e) = 0 := by
    rw [← Matrix.one_mulVec (a ∘ e), ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  funext k
  have := congrFun h2 (e.symm k)
  simpa [hdet] using this

section Eval
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]
  (J : TopNilIdeal A) {ψ : σ → MvPowerSeries σ A} (hψ0 : ∀ i, constantCoeff (ψ i) = 0)
  {P : Type*} [Fintype P] (x : P → σ → A) (hx : ∀ p i, x p i ∈ J.I)
  (hvan : ∀ p i, aeval (IntFGL.hasEval_pt J (hx p)) (ψ i) = 0)

namespace IntFGL

include hψ0 hvan in
theorem aeval_subst_of_vanish (p : P) (r : MvPowerSeries σ A) :
    aeval (hasEval_pt J (hx p)) (MvPowerSeries.subst ψ r) = constantCoeff r := by
  rw [aeval_subst' (hasSubst_of_constantCoeff_zero hψ0) (hasEval_pt J (hx p))
    (hasEval_pt J (t := 0) fun _ => J.I.zero_mem) (funext fun i => hvan p i) r]
  exact aeval_pt_zero J (fun _ => J.I.zero_mem) r

include hvan in
theorem aeval_eq_zero_of_mem_span {f : MvPowerSeries σ A} (hf : f ∈ Ideal.span (Set.range ψ))
    (p : P) : aeval (hasEval_pt J (hx p)) f = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  simp [map_sum, map_mul, hvan]

/-- **Evaluation on the step kernel** `ev : B →ₐ[A] (P → A)`. -/
def evalB : (MvPowerSeries σ A ⧸ Ideal.span (Set.range ψ)) →ₐ[A] (P → A) :=
  Ideal.Quotient.liftₐ _ (AlgHom.pi fun p => aeval (hasEval_pt J (hx p)))
    fun _ hf => funext fun p => aeval_eq_zero_of_mem_span J x hx hvan hf p

theorem evalB_mk (f : MvPowerSeries σ A) (p : P) :
    evalB J x hx hvan (Ideal.Quotient.mk _ f) p = aeval (hasEval_pt J (hx p)) f := rfl

include hψ0 hvan in
/-- **`I_ψ` is the vanishing ideal of `N` distinct zeros of `ψ`** (`A` a domain, `A⟦X⟧` free of
rank `N` over `A⟦ψ⟧`). -/
theorem mem_span_iff_eval [IsDomain A] {N : ℕ} {b : Fin N → MvPowerSeries σ A}
    (hb : Function.Bijective
      (fun r : Fin N → MvPowerSeries σ A => ∑ k, MvPowerSeries.subst ψ (r k) * b k))
    (hP : Fintype.card P = N) (hxinj : Function.Injective x) (f : MvPowerSeries σ A) :
    f ∈ Ideal.span (Set.range ψ) ↔ ∀ p, aeval (hasEval_pt J (hx p)) f = 0 := by
  classical
  refine ⟨fun hf p => aeval_eq_zero_of_mem_span J x hx hvan hf p, fun hf => ?_⟩
  have hev := aeval_subst_of_vanish J hψ0 x hx hvan
  let M : Matrix P (Fin N) A := fun p k => aeval (hasEval_pt J (hx p)) (b k)
  have hMv : ∀ (r : Fin N → MvPowerSeries σ A) (p : P),
      aeval (hasEval_pt J (hx p)) (∑ k, MvPowerSeries.subst ψ (r k) * b k) =
        M.mulVec (fun k => constantCoeff (r k)) p := by
    intro r p
    simp only [map_sum, map_mul, hev, Matrix.mulVec, dotProduct, M]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- interpolating series
  have hsep : ∀ p q, p ≠ q → ∃ i, x p i ≠ x q i := fun p q h => by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h (hxinj (funext hc))
  choose ii hii using hsep
  let fac : P → P → MvPowerSeries σ A := fun p q =>
    if h : p = q then 1 else X (ii p q h) - C (x q (ii p q h))
  let d : P → A := fun p => ∏ q, aeval (hasEval_pt J (hx p)) (fac p q)
  have hfac : ∀ z p q (h : p ≠ q), aeval (hasEval_pt J (hx z)) (fac p q) =
      x z (ii p q h) - x q (ii p q h) := by
    intro z p q h
    simp only [fac, dif_neg h, map_sub, aeval_X']
    rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hd : ∀ p, d p ≠ 0 := fun p => Finset.prod_ne_zero_iff.mpr fun q _ => by
    by_cases h : p = q
    · simp [fac, h]
    · rw [hfac p p q h]; exact sub_ne_zero.mpr (hii p q h)
  have hint : ∀ z p, aeval (hasEval_pt J (hx z)) (∏ q, fac p q) = if z = p then d p else 0 := by
    intro z p
    rw [map_prod]
    split_ifs with hzp
    · subst hzp; rfl
    · refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
      rw [hfac z p z (Ne.symm hzp), sub_self]
  choose r hr using fun p => hb.2 (∏ q, fac p q)
  let Q : Matrix (Fin N) P A := fun k p => constantCoeff (r p k)
  have hMQ : M * Q = Matrix.diagonal d := by
    ext z p
    have := (hMv (r p) z).symm
    rw [show (∑ k, MvPowerSeries.subst ψ (r p k) * b k) = ∏ q, fac p q from hr p, hint] at this
    have h' : (if z = p then d z else 0) = if z = p then d p else 0 := by
      split_ifs with h
      · rw [h]
      · rfl
    rw [Matrix.diagonal_apply, h', ← this]
    rfl
  obtain ⟨s, rfl⟩ := hb.2 f
  have ha : M.mulVec (fun k => constantCoeff (s k)) = 0 := funext fun p => by
    rw [← hMv]; exact hf p
  have h0 := eq_zero_of_mul_eq_diagonal (Fintype.equivFinOfCardEq hP) M Q d hd hMQ ha
  have e : ∑ k, MvPowerSeries.subst ψ (s k) * b k =
      ∑ k, (MvPowerSeries.subst ψ (s k) - C (constantCoeff (s k))) * b k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show constantCoeff (s k) = 0 from congrFun h0 k, map_zero, sub_zero]
  beta_reduce
  rw [e]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (subst_sub_C_mem_span hψ0 (s k))

include hψ0 in
theorem evalB_injective [IsDomain A] {N : ℕ} {b : Fin N → MvPowerSeries σ A}
    (hb : Function.Bijective
      (fun r : Fin N → MvPowerSeries σ A => ∑ k, MvPowerSeries.subst ψ (r k) * b k))
    (hP : Fintype.card P = N) (hxinj : Function.Injective x) :
    Function.Injective (evalB J x hx hvan) := by
  rw [injective_iff_map_eq_zero]
  intro β hβ
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective β
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((mem_span_iff_eval J hψ0 x hx hvan hb hP hxinj f).mpr fun p => congrFun hβ p)

end IntFGL

end Eval

section Tower
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem constantCoeff_subst_comp {Γ ψ : σ → MvPowerSeries σ A}
    (hΓ0 : ∀ i, constantCoeff (Γ i) = 0) (hψ0 : ∀ i, constantCoeff (ψ i) = 0) (i : σ) :
    constantCoeff (MvPowerSeries.subst Γ (ψ i)) = 0 := by
  rw [constantCoeff_subst_cc0 (hasSubst_of_constantCoeff_zero hΓ0) hΓ0, hψ0]

namespace IntFGL
variable (J : TopNilIdeal A)

/-- **One step of the tower** `H_n ≤ H_{n+1}`: from `Γ_n : G → G_n` with kernel `H_n`, the
quotient of `G_n` by `H' = Γ_n(H_{n+1})` gives `ψ : G_n → G_{n+1}` with kernel `H'`,
`Γ_{n+1} = ψ ∘ Γ_n` with kernel `H_{n+1}` and invariants `A⟦Γ_{n+1}⟧`, `A⟦Γ_n⟧`-coordinates free
of rank `|H_{n+1} / H_n| = p^m` over `A⟦ψ⟧`, `B = A⟦X⟧ ⧸ I_ψ ≃ₗ[A] A^{p^m}`, and `I_ψ` the
vanishing ideal of `H'`. -/
theorem quotient_step [IsDomain A] [ValuationRing A] [CharZero A]
    (hJc : ∀ c ∈ J.I, c ≠ 0 → ∃ J' : TopNilIdeal A, J'.I = Ideal.span {c})
    (hsep : ∀ c ∈ J.I, c ≠ 0 → CSep c A ∧ CPrec c A) {p : ℕ} (hp : p.Prime) {G : IntFGL A σ}
    {Hn Hn1 : AddSubgroup (G.Pt J)} (hle : Hn ≤ Hn1) {e m : ℕ} (hcn : Nat.card Hn = p ^ e)
    (hcn1 : Nat.card Hn1 = p ^ (e + m)) {Γ : σ → MvPowerSeries σ A}
    {hΓ0 : ∀ i, constantCoeff (Γ i) = 0} {Gn : IntFGL A σ}
    {hstar : ∀ i, MvPowerSeries.subst (twoPt Γ) (Gn.F i) = MvPowerSeries.subst G.F (Γ i)}
    (hker : (G.ptHom J hΓ0 Gn hstar).ker = Hn)
    (hinj : Function.Injective (MvPowerSeries.subst Γ : MvPowerSeries σ A → MvPowerSeries σ A))
    (hinv : ∀ f : MvPowerSeries σ A, (∀ s ∈ Hn, G.trans J s.2 f = f) ↔
      ∃ r : MvPowerSeries σ A, f = MvPowerSeries.subst Γ r)
    (hjac : Function.Injective (jacMap Γ)) :
    ∃ (ψ : σ → MvPowerSeries σ A) (hψ0 : ∀ i, constantCoeff (ψ i) = 0) (Gn1 : IntFGL A σ)
      (hstarψ : ∀ i, MvPowerSeries.subst (twoPt ψ) (Gn1.F i) = MvPowerSeries.subst Gn.F (ψ i))
      (b : Fin (p ^ m) → MvPowerSeries σ A),
      (Gn.ptHom J hψ0 Gn1 hstarψ).ker = Hn1.map (G.ptHom J hΓ0 Gn hstar) ∧
      Function.Bijective
        (fun r : Fin (p ^ m) → MvPowerSeries σ A => ∑ k, MvPowerSeries.subst ψ (r k) * b k) ∧
      (G.ptHom J (constantCoeff_subst_comp hΓ0 hψ0) Gn1
        (hstar_comp hΓ0 hψ0 hstar hstarψ)).ker = Hn1 ∧
      Function.Injective (MvPowerSeries.subst (fun i => MvPowerSeries.subst Γ (ψ i)) :
        MvPowerSeries σ A → MvPowerSeries σ A) ∧
      (∀ f : MvPowerSeries σ A, (∀ s ∈ Hn1, G.trans J s.2 f = f) ↔
        ∃ r : MvPowerSeries σ A, f = MvPowerSeries.subst (fun i => MvPowerSeries.subst Γ (ψ i)) r) ∧
      Nonempty ((MvPowerSeries σ A ⧸ Ideal.span (Set.range ψ)) ≃ₗ[A] (Fin (p ^ m) → A)) ∧
      (∀ f : MvPowerSeries σ A, f ∈ Ideal.span (Set.range ψ) ↔
        ∀ s ∈ Hn1.map (G.ptHom J hΓ0 Gn hstar), aeval (hasEval_pt J s.2) f = 0) ∧
      Function.Injective (jacMap fun i => MvPowerSeries.subst Γ (ψ i)) ∧
      Nonempty ((((ordIdeal 1 : Ideal (MvPowerSeries σ A)).restrictScalars A) ⧸
        Submodule.comap (Submodule.subtype _)
          ((Ideal.span (Set.range ψ) ⊔ ordIdeal 2 : Ideal (MvPowerSeries σ A)).restrictScalars A))
        ≃ₗ[A] (LinearMap.range (jacMap Γ) ⧸ Submodule.comap (LinearMap.range (jacMap Γ)).subtype
          (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ (ψ i))))) := by
  classical
  set φ := G.ptHom J hΓ0 Gn hstar with hφ
  have hkerH : φ.ker ≤ Hn1 := hker ▸ hle
  have hcard : Nat.card (Hn1.map φ) = p ^ m := by
    have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (φ.ker.addSubgroupOf Hn1)
    have e2 : Nat.card (Hn1 ⧸ φ.ker.addSubgroupOf Hn1) = Nat.card (Hn1.map φ) := by
      rw [← AddMonoidHom.ker_domRestrict]
      have := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (φ.domRestrict Hn1)).toEquiv
      rwa [AddMonoidHom.domRestrict_range] at this
    have e3 : Nat.card (φ.ker.addSubgroupOf Hn1) = p ^ e := by
      rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hkerH).toEquiv, hker, hcn]
    rw [hcn1, e2, e3, pow_add] at e1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e) (e1.symm.trans (mul_comm _ _))
  obtain ⟨ψ, hψ0, Gn1, hstarψ, hkerψ, hinjψ, hinvψ, hjacψ, b, hb⟩ :=
    quotient_subgroup J hJc hsep hp m Gn (Hn1.map φ) hcard
  have hΓ := hasSubst_of_constantCoeff_zero hΓ0
  have hψ := hasSubst_of_constantCoeff_zero hψ0
  refine ⟨ψ, hψ0, Gn1, hstarψ, b, hkerψ, hb, ?_, ?_, ?_, ⟨stepKernelEquiv hψ0 hb⟩, ?_,
    by rw [jacMap_comp hΓ0]; exact hjac.comp hjacψ,
    ⟨(cotangentEquiv hψ0).trans (latticeEquiv hΓ0 ψ hjac)⟩⟩
  · rw [ptHom_comp J hΓ0 hψ0 hstar hstarψ, ← AddMonoidHom.comap_ker, hkerψ,
      AddSubgroup.comap_map_eq, sup_of_le_left hkerH]
  · intro r r' hrr
    apply hinjψ
    apply hinj
    rwa [subst_comp_subst_apply hψ hΓ, subst_comp_subst_apply hψ hΓ]
  · intro f
    constructor
    · intro hf
      obtain ⟨r, rfl⟩ := (hinv f).mp fun s hs => hf s (hle hs)
      have hr : ∀ s₁ ∈ Hn1.map φ, Gn.trans J s₁.2 r = r := by
        rintro s₁ ⟨s, hs, rfl⟩
        apply hinj
        rw [← G.trans_subst_ptHom J hΓ0 Gn hstar s]
        exact hf s hs
      obtain ⟨r', rfl⟩ := (hinvψ r).mp hr
      exact ⟨r', by rw [subst_comp_subst_apply hψ hΓ]⟩
    · rintro ⟨r', rfl⟩ s hs
      rw [← subst_comp_subst_apply hψ hΓ, G.trans_subst_ptHom J hΓ0 Gn hstar s]
      congr 1
      exact (hinvψ _).mpr ⟨r', rfl⟩ (φ s) ⟨s, hs, rfl⟩
  · have : Finite (Hn1.map φ) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
    let _ : Fintype (Hn1.map φ) := Fintype.ofFinite _
    have hvan : ∀ (s : Hn1.map φ) i,
        aeval (hasEval_pt J (fun i => (s.1.2 i : (s.1.1 i) ∈ J.I))) (ψ i) = 0 := by
      intro s i
      have hs : Gn.ptHom J hψ0 Gn1 hstarψ s.1 = 0 := by
        rw [← AddMonoidHom.mem_ker, hkerψ]; exact s.2
      have := congrArg (fun z : Gn1.Pt J => z.1 i) hs
      exact this
    have hxinj : Function.Injective fun s : Hn1.map φ => s.1.1 := fun s t h =>
      Subtype.ext (Pt.ext Gn J h)
    intro f
    rw [mem_span_iff_eval J hψ0 (fun s : Hn1.map φ => s.1.1) (fun s => s.1.2) hvan hb
      (by rw [← Nat.card_eq_fintype_card, hcard]) hxinj f]
    exact ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s.1 s.2⟩

end IntFGL

end Tower

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
