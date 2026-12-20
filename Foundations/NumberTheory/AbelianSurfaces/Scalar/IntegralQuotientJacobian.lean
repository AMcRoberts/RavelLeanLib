/- Ravel Project, various models
**Linear parts, Jacobians, and the cyclic Jacobian determinant** (step (c)).

* `linPart`, `jacMap`, `cotangentEquiv`: `I_X ⧸ (I_ψ ⊔ ordIdeal 2) ≃ₗ[A] (σ → A) ⧸ range dψ`.
* `jacMap_comp` (chain rule) and `latticeEquiv`.
* `IntFGL.nsmulPt_sub_mem`: `([k] h)_i ≡ k h_i mod (c²)` when all `h_i ∈ (c)`.
* `IntFGL.nsmulPt_coord_ne_zero`: `([k] h)_a ≠ 0` for `1 ≤ k < p` (`h_a = c`, `p ∈ (c)`).
* `IntFGL.linPart_norm`: `d(Nm X_a) = (∏_{k=1}^{q} ([k]h)_a) e_a`.
* `IntFGL.jacMap_injective_cyclic`: the Jacobian of the cyclic quotient map is injective
  (`det = ∏_{k=1}^q ([k]h)_a · (1 mod c)`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralQuotientGroup
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries MvPowerSeries.WithPiTopology

section LinPart
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The linear part of a power series. -/
def linPart : MvPowerSeries σ A →ₗ[A] (σ → A) where
  toFun f i := coeff (Finsupp.single i 1) f
  map_add' f g := funext fun _ => map_add _ f g
  map_smul' a f := funext fun i => (coeff (Finsupp.single i 1)).map_smul a f

theorem linPart_apply (f : MvPowerSeries σ A) (i : σ) :
    linPart f i = coeff (Finsupp.single i 1) f := rfl

theorem linPart_X (j : σ) : linPart (X j : MvPowerSeries σ A) = Pi.single j 1 := by
  funext i
  rw [linPart_apply, coeff_X, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro e
    exact h (Finsupp.single_left_injective one_ne_zero e)

theorem linPart_C (a : A) : linPart (C a : MvPowerSeries σ A) = 0 := by
  funext i
  rw [linPart_apply, coeff_C, if_neg]
  · rfl
  · intro e
    have := congrArg (fun d : σ →₀ ℕ => d i) e
    simp at this

theorem linPart_eq_zero_of_ord2 {f : MvPowerSeries σ A} (hf : f ∈ ordIdeal 2) : linPart f = 0 :=
  funext fun i => hf _ (by rw [Finsupp.degree_single]; omega)

theorem linPart_C_mul (a : A) (f : MvPowerSeries σ A) : linPart (C a * f) = a • linPart f := by
  rw [← smul_eq_C_mul, map_smul]

theorem linPart_mul (f g : MvPowerSeries σ A) :
    linPart (f * g) = constantCoeff f • linPart g + constantCoeff g • linPart f := by
  have hf : f - C (constantCoeff f) ∈ ordIdeal 1 := mem_ordIdeal_one.mpr (by simp)
  have hg : g - C (constantCoeff g) ∈ ordIdeal 1 := mem_ordIdeal_one.mpr (by simp)
  have e : f * g = C (constantCoeff f) * g + C (constantCoeff g) * f -
      C (constantCoeff f * constantCoeff g) +
      (f - C (constantCoeff f)) * (g - C (constantCoeff g)) := by
    rw [map_mul]; ring
  rw [e, map_add, map_sub, map_add, linPart_C, linPart_C_mul, linPart_C_mul,
    linPart_eq_zero_of_ord2 (mul_mem_ordIdeal hf hg), sub_zero, add_zero]

/-- `∑ v_i X_i`. -/
def linSeries (v : σ → A) : MvPowerSeries σ A := ∑ i, C (v i) * X i

theorem linPart_linSeries (v : σ → A) : linPart (linSeries v) = v := by
  rw [linSeries, map_sum]
  simp only [linPart_C_mul, linPart_X]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem linSeries_mem_ord1 (v : σ → A) : linSeries v ∈ ordIdeal 1 :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (X_mem_ordIdeal_one i)

/-- **Kernel of `linPart` on `I_X`** is `ordIdeal 2`. -/
theorem mem_ord2_of_linPart {f : MvPowerSeries σ A} (hf : f ∈ ordIdeal 1) (hl : linPart f = 0) :
    f ∈ ordIdeal 2 := by
  obtain ⟨g, -, rfl⟩ := exists_eq_sum_X_mul (r := 0) hf
  have hg : ∀ i, g i - C (constantCoeff (g i)) ∈ ordIdeal 1 := fun i =>
    mem_ordIdeal_one.mpr (by simp)
  have e : ∑ i, X i * g i = linSeries (fun i => constantCoeff (g i)) +
      ∑ i, X i * (g i - C (constantCoeff (g i))) := by
    rw [linSeries, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hv : (fun i => constantCoeff (g i)) = 0 := by
    rw [← hl, e, map_add, linPart_linSeries, map_sum]
    simp only [mul_comm (X _), linPart_mul, map_sub, constantCoeff_X, constantCoeff_C,
      sub_self, zero_smul, linPart_X, add_zero]
    simp
  rw [e, hv]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun i _ => ?_)
  · rw [linSeries]; simp
  · simpa using mul_mem_ordIdeal (X_mem_ordIdeal_one i) (hg i)

theorem sub_linSeries_mem_ord2 {f : MvPowerSeries σ A} (hf : f ∈ ordIdeal 1) :
    f - linSeries (linPart f) ∈ ordIdeal 2 :=
  mem_ord2_of_linPart (Ideal.sub_mem _ hf (linSeries_mem_ord1 _))
    (by rw [map_sub, linPart_linSeries, sub_self])

/-- **The Jacobian** `dψ : e_j ↦ linPart (ψ j)`. -/
def jacMap (ψ : σ → MvPowerSeries σ A) : (σ → A) →ₗ[A] (σ → A) where
  toFun v := ∑ j, v j • linPart (ψ j)
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, smul_smul]

theorem jacMap_apply (ψ : σ → MvPowerSeries σ A) (v : σ → A) :
    jacMap ψ v = ∑ j, v j • linPart (ψ j) := rfl

theorem jacMap_single (ψ : σ → MvPowerSeries σ A) (j : σ) :
    jacMap ψ (Pi.single j 1) = linPart (ψ j) := by
  rw [jacMap_apply, Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_smul])
    (by simp), Pi.single_eq_same, one_smul]

theorem linPart_mem_range_of_mem_span {ψ : σ → MvPowerSeries σ A}
    (hψ0 : ∀ j, constantCoeff (ψ j) = 0) {f : MvPowerSeries σ A}
    (hf : f ∈ Ideal.span (Set.range ψ)) : linPart f ∈ LinearMap.range (jacMap ψ) := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [linPart_mul, hψ0, zero_smul, add_zero, ← jacMap_single]
  exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

theorem mem_sup_of_linPart_mem_range {ψ : σ → MvPowerSeries σ A}
    (hψ0 : ∀ j, constantCoeff (ψ j) = 0) {f : MvPowerSeries σ A} (hf : f ∈ ordIdeal 1)
    (hl : linPart f ∈ LinearMap.range (jacMap ψ)) :
    f ∈ Ideal.span (Set.range ψ) ⊔ ordIdeal 2 := by
  obtain ⟨w, hw⟩ := hl
  have hy : ∑ j, C (w j) * ψ j ∈ Ideal.span (Set.range ψ) :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hψ1 : ∀ j, ψ j ∈ ordIdeal 1 := fun j => mem_ordIdeal_one.mpr (hψ0 j)
  have hd : f - ∑ j, C (w j) * ψ j ∈ ordIdeal 2 := by
    refine mem_ord2_of_linPart (Ideal.sub_mem _ hf
      (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hψ1 j))) ?_
    rw [map_sub, map_sum, ← hw, jacMap_apply]
    simp only [linPart_C_mul]
    exact sub_self _
  exact Submodule.mem_sup.mpr ⟨_, hy, _, hd, by abel⟩

theorem span_le_ord1 {ψ : σ → MvPowerSeries σ A} (hψ0 : ∀ j, constantCoeff (ψ j) = 0) :
    Ideal.span (Set.range ψ) ≤ ordIdeal 1 :=
  Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact mem_ordIdeal_one.mpr (hψ0 j))

/-- `linPart` on `I_X`, into `(σ → A) ⧸ range dψ`. -/
def cotangentMap (ψ : σ → MvPowerSeries σ A) :
    ((ordIdeal 1 : Ideal (MvPowerSeries σ A)).restrictScalars A) →ₗ[A]
      (σ → A) ⧸ LinearMap.range (jacMap ψ) :=
  (LinearMap.range (jacMap ψ)).mkQ ∘ₗ linPart ∘ₗ Submodule.subtype _

theorem cotangentMap_surjective (ψ : σ → MvPowerSeries σ A) :
    Function.Surjective (cotangentMap ψ) := by
  intro y
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨⟨linSeries v, linSeries_mem_ord1 v⟩, by
    change Submodule.mkQ _ (linPart (linSeries v)) = _
    rw [linPart_linSeries]⟩

theorem cotangentMap_ker {ψ : σ → MvPowerSeries σ A} (hψ0 : ∀ j, constantCoeff (ψ j) = 0) :
    LinearMap.ker (cotangentMap ψ) = Submodule.comap (Submodule.subtype _)
      ((Ideal.span (Set.range ψ) ⊔ ordIdeal 2 : Ideal (MvPowerSeries σ A)).restrictScalars A) := by
  ext ⟨f, hf⟩
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.restrictScalars_mem]
  change Submodule.mkQ _ (linPart f) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · exact mem_sup_of_linPart_mem_range hψ0 hf
  · intro h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add, linPart_eq_zero_of_ord2 hz, add_zero]
    exact linPart_mem_range_of_mem_span hψ0 hy

/-- **Cotangent of the step kernel**: `I_X ⧸ (I_ψ ⊔ I_X²) ≃ₗ[A] (σ → A) ⧸ range dψ`. -/
def cotangentEquiv {ψ : σ → MvPowerSeries σ A} (hψ0 : ∀ j, constantCoeff (ψ j) = 0) :
    (((ordIdeal 1 : Ideal (MvPowerSeries σ A)).restrictScalars A) ⧸
      Submodule.comap (Submodule.subtype _)
        ((Ideal.span (Set.range ψ) ⊔ ordIdeal 2 : Ideal (MvPowerSeries σ A)).restrictScalars A)) ≃ₗ[A]
      (σ → A) ⧸ LinearMap.range (jacMap ψ) :=
  (Submodule.quotEquivOfEq _ _ (cotangentMap_ker hψ0).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (cotangentMap_surjective ψ))

theorem cotangentEquiv_mk {ψ : σ → MvPowerSeries σ A} (hψ0 : ∀ j, constantCoeff (ψ j) = 0)
    (f : (ordIdeal 1 : Ideal (MvPowerSeries σ A)).restrictScalars A) :
    cotangentEquiv hψ0 (Submodule.Quotient.mk f) = Submodule.Quotient.mk (linPart f.1) := rfl

end LinPart

section Chain
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem subst_mem_ord1 {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    {f : MvPowerSeries σ A} (hf : f ∈ ordIdeal 1) : MvPowerSeries.subst Γ f ∈ ordIdeal 1 :=
  mem_ordIdeal_one.mpr (by
    rw [constantCoeff_subst_cc0 (hasSubst_of_constantCoeff_zero hΓ0) hΓ0]
    exact mem_ordIdeal_one.mp hf)

theorem subst_mem_ord2 {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    {f : MvPowerSeries σ A} (hf : f ∈ ordIdeal 2) : MvPowerSeries.subst Γ f ∈ ordIdeal 2 := by
  have hΓ := hasSubst_of_constantCoeff_zero hΓ0
  obtain ⟨g, hg, rfl⟩ := exists_eq_sum_X_mul (r := 1) hf
  rw [← coe_substAlgHom hΓ, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul, coe_substAlgHom, subst_X hΓ]
  exact mul_mem_ordIdeal (mem_ordIdeal_one.mpr (hΓ0 i)) (subst_mem_ord1 hΓ0 (hg i))

/-- **Chain rule on linear parts.** -/
theorem linPart_subst {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (f : MvPowerSeries σ A) : linPart (MvPowerSeries.subst Γ f) = jacMap Γ (linPart f) := by
  have hΓ := hasSubst_of_constantCoeff_zero hΓ0
  have hf1 : f - C (constantCoeff f) ∈ ordIdeal 1 := mem_ordIdeal_one.mpr (by simp)
  have e : f = C (constantCoeff f) + linSeries (linPart f) +
      (f - C (constantCoeff f) - linSeries (linPart (f - C (constantCoeff f)))) := by
    rw [map_sub, linPart_C, sub_zero]; ring
  have h2 := subst_mem_ord2 hΓ0 (sub_linSeries_mem_ord2 hf1)
  have sadd : ∀ x y, MvPowerSeries.subst Γ (x + y) =
      MvPowerSeries.subst Γ x + MvPowerSeries.subst Γ y := fun x y => by
    rw [← coe_substAlgHom (R := A) hΓ, map_add]
  have hlin : ∀ v, MvPowerSeries.subst Γ (linSeries v) = ∑ j, C (v j) * Γ j := fun v => by
    rw [linSeries, ← coe_substAlgHom (R := A) hΓ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, coe_substAlgHom, subst_C (S := A), subst_X hΓ]
  conv_lhs => rw [e]
  rw [sadd, sadd, map_add, map_add, linPart_eq_zero_of_ord2 h2, add_zero, subst_C (S := A), linPart_C,
    zero_add, hlin, map_sum, jacMap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [linPart_C_mul]

/-- **Chain rule**: `d(ψ ∘ Γ) = dΓ ∘ dψ`. -/
theorem jacMap_comp {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (ψ : σ → MvPowerSeries σ A) :
    jacMap (fun i => MvPowerSeries.subst Γ (ψ i)) = jacMap Γ ∘ₗ jacMap ψ := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply]
  conv_rhs => rw [jacMap_apply ψ v, map_sum]
  rw [jacMap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [linPart_subst hΓ0, map_smul]

/-- **Lattice quotient = step cotangent**: `dΓ(A^g) ⧸ d(ψ∘Γ)(A^g) ≃ₗ[A] (σ → A) ⧸ range dψ`. -/
def latticeEquiv {Γ : σ → MvPowerSeries σ A} (hΓ0 : ∀ i, constantCoeff (Γ i) = 0)
    (ψ : σ → MvPowerSeries σ A) (hinj : Function.Injective (jacMap Γ)) :
    ((σ → A) ⧸ LinearMap.range (jacMap ψ)) ≃ₗ[A]
      (LinearMap.range (jacMap Γ) ⧸ Submodule.comap (LinearMap.range (jacMap Γ)).subtype
        (LinearMap.range (jacMap fun i => MvPowerSeries.subst Γ (ψ i)))) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofInjective _ hinj) (by
    ext ⟨y, hy⟩
    rw [jacMap_comp hΓ0, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.range_comp]
    constructor
    · rintro ⟨v, hv, e⟩
      rw [Subtype.ext_iff] at e
      exact ⟨v, hv, e⟩
    · rintro ⟨v, hv, e⟩
      exact ⟨v, hv, Subtype.ext e⟩)

end Chain

/-- Over a domain, `det M ≠ 0` makes `v ↦ v ᵥ* M` injective. -/
theorem eq_zero_of_vecMul_eq_zero {A : Type*} [CommRing A] [IsDomain A] {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n A} (hM : M.det ≠ 0) {v : n → A} (hv : Matrix.vecMul v M = 0) :
    v = 0 := by
  have h : M.det • v = 0 := calc
    M.det • v = M.det • Matrix.vecMul v 1 := by rw [Matrix.vecMul_one]
    _ = Matrix.vecMul v (M.det • 1) := (Matrix.vecMul_smul v _ 1).symm
    _ = Matrix.vecMul v (M * M.adjugate) := by rw [Matrix.mul_adjugate]
    _ = Matrix.vecMul (Matrix.vecMul v M) M.adjugate := (Matrix.vecMul_vecMul v M _).symm
    _ = 0 := by rw [hv, Matrix.zero_vecMul]
  funext i
  have := congrFun h i
  simpa [hM] using this

section Cyclic
set_option linter.unusedSectionVars false
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CompleteSpace A] [T2Space A] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem jacMap_eq_vecMul (Γ : σ → MvPowerSeries σ A) (v : σ → A) :
    jacMap Γ v = Matrix.vecMul v (fun j i => linPart (Γ j) i) := by
  funext i
  simp [jacMap_apply, Matrix.vecMul, dotProduct, Finset.sum_apply]

namespace IntFGL
variable (G : IntFGL A σ) (J' : TopNilIdeal A) {c : A} (hJ' : J'.I = Ideal.span {c}) {h : σ → A}
  (hh : ∀ i, h i ∈ J'.I)

include hJ' in
/-- `([k] h)_i ≡ k h_i mod (c²)`. -/
theorem nsmulPt_sub_mem (k : ℕ) (i : σ) :
    (G.nsmulPt J' h hh k).1 i - (k : A) * h i ∈ Ideal.span {c} ^ 2 := by
  have hd : ∀ {s : σ → A}, (∀ i, s i ∈ J'.I) → ∀ i, s i ∈ Ideal.span {c} := fun hs i =>
    hJ' ▸ hs i
  induction k with
  | zero =>
    change (0 : A) - ((0 : ℕ) : A) * h i ∈ _
    simp
  | succ k ih =>
    have hs := (G.nsmulPt J' h hh k).2
    change aeval (hasEval_pt J' (elim_mem J' hh hs)) (G.F i) - ((k + 1 : ℕ) : A) * h i ∈ _
    have e := aeval_mem_span_pow J' c (elim_mem J' hh hs)
      (by rintro (j | j); exacts [hd hh j, hd hs j]) (G.F_sub_mem_ord2 i)
    simp only [map_sub, aeval_X', Sum.elim_inl, Sum.elim_inr] at e
    have := Ideal.add_mem _ e ih
    convert this using 1
    push_cast
    ring

include hJ' in
theorem nsmulPt_coord_ne_zero [IsDomain A] (hc : c ≠ 0) {a : σ} (ha : h a = c) {p : ℕ}
    (hp : p.Prime) (hpc : (p : A) ∈ Ideal.span {c}) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (G.nsmulPt J' h hh k).1 a ≠ 0 := by
  intro h0
  have e := G.nsmulPt_sub_mem J' hJ' hh k a
  rw [h0, ha, zero_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at e
  obtain ⟨r, hr⟩ := e
  have h2 : c * (r * c + k) = 0 := by linear_combination hr
  have h3 := (mul_eq_zero.mp h2).resolve_left hc
  have hk : (k : A) ∈ Ideal.span {c} :=
    Ideal.mem_span_singleton'.mpr ⟨-r, by linear_combination -h3⟩
  have hcop : IsCoprime (k : A) (p : A) := by
    have h4 : Nat.Coprime k p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp))
    simpa using (Nat.isCoprime_iff_coprime.mpr h4).map (Int.castRingHom A)
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : (1 : A) ∈ Ideal.span {c} :=
    huv ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hk) (Ideal.mul_mem_left _ _ hpc)
  exact J'.not_isUnit (hJ' ▸ Ideal.mem_span_singleton_self c : c ∈ J'.I)
    (Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1))

/-- `d(Nm X_a) = (∏_{k=1}^{q} ([k]h)_a) e_a`. -/
theorem linPart_norm (q : ℕ) (a : σ) :
    linPart (G.norm J' h hh q (X a)) =
      (∏ k ∈ Finset.range q, (G.nsmulPt J' h hh (k + 1)).1 a) • Pi.single a 1 := by
  unfold norm
  rw [Finset.prod_range_succ', linPart_mul]
  have h0 : G.trans J' (G.nsmulPt J' h hh 0).2 (X a) = X a :=
    DFunLike.congr_fun (G.trans_zero J' (G.nsmulPt J' h hh 0).2) (X a)
  rw [h0, constantCoeff_X, zero_smul, add_zero, linPart_X, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [G.trans_X J', G.constantCoeff_transSeries_eq J']

include hJ' in
/-- **The cyclic Jacobian is injective.** -/
theorem jacMap_injective_cyclic [IsDomain A] [ValuationRing A] [CharZero A] (hc : c ≠ 0)
    {q : ℕ} (hp : (q + 1).Prime) (hord : (G.nsmulPt J' h hh (q + 1)).1 = 0) {a : σ}
    (ha : h a = c) {Γ : σ → MvPowerSeries σ A} (hΓn : Γ a = G.norm J' h hh q (X a))
    {t : σ → A} (hta : t a = 0)
    (hΓj : ∀ j, j ≠ a → Γ j - triPt a t j ∈ coeffIdeal (σ := σ) (Ideal.span {c}) ⊔ ordIdeal 2) :
    Function.Injective (jacMap Γ) := by
  classical
  have hq : q ≠ 0 := by have := hp.two_le; omega
  have hpc : ((q + 1 : ℕ) : A) ∈ Ideal.span {c} :=
    Ideal.mem_span_singleton.mpr
      (dvd_trans (dvd_pow_self c (by omega : q + 1 - 1 ≠ 0)) (G.pow_dvd_prime J' hJ' hh hc hp hord ha))
  set lam := ∏ k ∈ Finset.range q, (G.nsmulPt J' h hh (k + 1)).1 a with hlam
  have hlam0 : lam ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk =>
    G.nsmulPt_coord_ne_zero J' hJ' hh hc ha hp hpc (by omega)
      (by have := Finset.mem_range.mp hk; omega)
  set L : Matrix σ σ A := fun j i => linPart (Γ j) i with hL
  have hLa : L a = lam • Pi.single a 1 := by
    change linPart (Γ a) = _
    rw [hΓn, linPart_norm]
  set N := L.updateRow a (Pi.single a 1) with hN
  have hdetL : L.det = lam * N.det := by
    rw [← Matrix.det_updateRow_smul, ← hLa, Matrix.updateRow_eq_self]
  set U : Matrix σ σ A := 1 + Matrix.replicateCol Unit (-t) * Matrix.replicateRow Unit (Pi.single a (1 : A))
    with hU
  have hdetU : U.det = 1 := by
    rw [hU, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply, hta]
  have hUji : ∀ j i, U j i = (1 : Matrix σ σ A) j i - t j * (Pi.single a (1 : A) : σ → A) i := by
    intro j i
    simp [hU, Matrix.mul_apply, sub_eq_add_neg]
  have hcong : ∀ j i, N j i - U j i ∈ Ideal.span {c} := by
    intro j i
    by_cases hj : j = a
    · subst hj
      rw [hN, Matrix.updateRow_self, hUji, hta, zero_mul, sub_zero, Matrix.one_apply,
        Pi.single_apply]
      by_cases hi : i = j
      · subst hi; simp
      · rw [if_neg hi, if_neg (Ne.symm hi), sub_self]; exact Ideal.zero_mem _
    · rw [hN, Matrix.updateRow_ne hj, hUji]
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hΓj j hj)
      have e1 : linPart (Γ j) = linPart (triPt a t j) + linPart y := by
        rw [← map_add, show Γ j = triPt a t j + y + z by rw [add_assoc, hyz]; ring, map_add,
          linPart_eq_zero_of_ord2 hz, add_zero]
      have e2 : linPart (triPt a t j) i = (1 : Matrix σ σ A) j i - t j * (Pi.single a (1 : A) : σ → A) i := by
        simp only [triPt, map_sub, linPart_C_mul, linPart_X, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.one_apply, Pi.single_apply, eq_comm]
      change linPart (Γ j) i - _ ∈ _
      rw [e1, Pi.add_apply, e2, add_sub_cancel_left]
      exact (mem_coeffIdeal.mp hy) _
  have hNU : (Ideal.Quotient.mk (Ideal.span {c})).mapMatrix N =
      (Ideal.Quotient.mk (Ideal.span {c})).mapMatrix U := by
    ext j i
    exact Ideal.Quotient.eq.mpr (hcong j i)
  have hdetN : N.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hNU
    rw [← RingHom.map_det, ← RingHom.map_det, h0, hdetU, map_zero, map_one] at this
    have h1 : (1 : A) ∈ Ideal.span {c} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact this.symm
    exact J'.not_isUnit (hJ' ▸ Ideal.mem_span_singleton_self c : c ∈ J'.I)
      (Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1))
  have hdet : L.det ≠ 0 := by rw [hdetL]; exact mul_ne_zero hlam0 hdetN
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [jacMap_eq_vecMul] at hv
  exact eq_zero_of_vecMul_eq_zero hdet hv

end IntFGL

end Cyclic

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
