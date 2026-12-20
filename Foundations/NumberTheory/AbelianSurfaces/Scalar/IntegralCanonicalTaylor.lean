/- Ravel Project, various models
**Abstract Taylor expansion, standard étale uniqueness, line restriction, rescaling, and tangent converse.**

* `root_mvPowerSeries_unique`, `exists_root_mvPowerSeries`: existence and uniqueness of simple
  power-series roots (Newton iteration + order-by-order limit).
* `standardEtaleTaylor`, `standardEtaleTaylor_constantCoeff`, `standardEtaleTaylor_mem_geomSeries`,
  `standardEtaleTaylor_comp_unique`, `standardEtale_dualHom_eq_of_vars`: Taylor expansion out of a
  standard étale algebra over `K[X₁,…,Xₙ]`, landing in `geomSeries O`.
* `lineRestrict`, `lineRestrict_intSeries`: restriction to a coordinate line `K⟦X₁,…,Xₙ⟧ →+* K⟦t⟧`.
* `subst_mem_intSeries`, `exists_rescale_intSeries_and_subst`: simultaneous rescaling making
  finitely many geometric series and a substitution map with integral linear part all integral.
* `tangentOfRingHom`, `stalkDeriv_tangentOfRingHom`: converse constructing a tangent vector from an
  `L`-algebra map `Γ(G, U) →+* DualNumber L` agreeing with evaluation at the identity.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalGeometric
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.MvPowerSeries.Substitution
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section

open MvPowerSeries

section SimpleRoot
variable {σ K : Type*} [Field K]

theorem geom_sum₂_mul_eval_sub (F : Polynomial (MvPowerSeries σ K)) (y₁ y₂ : MvPowerSeries σ K) :
    ∃ Q : MvPowerSeries σ K, F.eval y₁ - F.eval y₂ = Q * (y₁ - y₂) ∧
      (constantCoeff y₁ = constantCoeff y₂ →
        constantCoeff Q = constantCoeff (F.derivative.eval y₁)) := by
  set m := F.natDegree + 1
  set Q : MvPowerSeries σ K :=
    ∑ k ∈ Finset.range (m + 1), F.coeff k * ∑ j ∈ Finset.range k, y₁ ^ j * y₂ ^ (k - 1 - j)
  refine ⟨Q, ?_, fun hcc => ?_⟩
  · rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by omega),
      Polynomial.eval_eq_sum_range' (n := m + 1) (by omega)]
    simp only [Q, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, geom_sum₂_mul, mul_sub]
  · simp only [Q, map_sum, map_mul]
    rw [Finset.sum_range_succ']
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    rw [Polynomial.eval_eq_sum_range' (n := m)
      (lt_of_le_of_lt (Polynomial.natDegree_derivative_le F) (by omega)), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.coeff_derivative, map_mul, map_add, map_natCast, map_one, map_pow]
    have hsum : ∑ j ∈ Finset.range (k + 1),
        constantCoeff (y₁ ^ j) * constantCoeff (y₂ ^ (k + 1 - 1 - j)) =
          ((k + 1 : ℕ) : K) * constantCoeff y₁ ^ k := by
      trans ∑ j ∈ Finset.range (k + 1), constantCoeff y₁ ^ k
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Nat.add_sub_cancel, map_pow, map_pow, ← hcc, ← pow_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum, Nat.cast_add, Nat.cast_one]; ring

/-- **Uniqueness of simple roots in `MvPowerSeries σ K`.** -/
theorem root_mvPowerSeries_unique {F : Polynomial (MvPowerSeries σ K)} {y₁ y₂ : MvPowerSeries σ K}
    (h₁ : F.eval y₁ = 0) (h₂ : F.eval y₂ = 0) (hcc : constantCoeff y₁ = constantCoeff y₂)
    (hd : constantCoeff (F.derivative.eval y₁) ≠ 0) : y₁ = y₂ := by
  obtain ⟨Q, hQ, hQcc⟩ := geom_sum₂_mul_eval_sub F y₁ y₂
  have hQu : IsUnit Q := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hQcc hcc]
    exact isUnit_iff_ne_zero.mpr hd
  have hmul : Q * (y₁ - y₂) = 0 := by rw [← hQ, h₁, h₂, sub_self]
  exact sub_eq_zero.mp (hQu.mul_right_eq_zero.mp hmul)

/-- **Existence of simple roots in `MvPowerSeries σ K`** via order-by-order Newton iteration. -/
theorem exists_root_mvPowerSeries [CharZero K] {F : Polynomial (MvPowerSeries σ K)} {y₀ : K}
    (h0 : constantCoeff (F.eval (C y₀)) = 0)
    (hd : constantCoeff (F.derivative.eval (C y₀)) ≠ 0) :
    ∃ y : MvPowerSeries σ K, F.eval y = 0 ∧ constantCoeff y = y₀ := by
  set δ := constantCoeff (F.derivative.eval (C y₀))
  set H : Polynomial (MvPowerSeries σ K) := Polynomial.C (C δ⁻¹) * Polynomial.taylor (C y₀) F
  have hH0 : constantCoeff (H.eval 0) = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval, zero_add, map_mul, h0,
      mul_zero]
  have hH1 : constantCoeff (H.derivative.eval 0) = 1 := by
    have hder : H.derivative = Polynomial.C (C δ⁻¹) * (Polynomial.taylor (C y₀) F).derivative := by
      simp [H]
    rw [hder, Polynomial.eval_mul, Polynomial.eval_C, map_mul, constantCoeff_C]
    have ht : (Polynomial.taylor (C y₀) F).derivative.eval 0 = F.derivative.eval (C y₀) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
        Nat.cast_zero, zero_add, mul_one, Polynomial.taylor_coeff_one]
    rw [ht]
    exact inv_mul_cancel₀ hd
  let u : ℕ → MvPowerSeries σ K := Nat.rec 0 fun _ prev => prev - H.eval prev
  have hu0 : ∀ m : ℕ, constantCoeff (u m) = 0 := by
    intro m
    induction m with
    | zero => exact map_zero _
    | succ m ih =>
      change constantCoeff (u m - H.eval (u m)) = 0
      have hHu : constantCoeff (H.eval (u m)) = 0 := by
        rw [constantCoeff_eval, ih, ← map_zero (f := constantCoeff), ← constantCoeff_eval]
        exact hH0
      rw [map_sub, ih, hHu, sub_self]
  have hstep : ∀ m : ℕ, (m : ℕ∞) ≤ (H.eval (u m)).order := by
    intro m
    induction m with
    | zero => exact bot_le
    | succ m ih =>
      change ((m + 1 : ℕ) : ℕ∞) ≤ (H.eval (u m - H.eval (u m))).order
      obtain ⟨Q, hQ, hQcc⟩ := geom_sum₂_mul_eval_sub H (u m - H.eval (u m)) (u m)
      have hcc_eq : constantCoeff (u m - H.eval (u m)) = constantCoeff (u m) :=
        (hu0 (m + 1)).trans (hu0 m).symm
      have heq : H.eval (u m - H.eval (u m)) = (1 - Q) * H.eval (u m) := by
        have h1 : H.eval (u m - H.eval (u m)) - H.eval (u m) = -(Q * H.eval (u m)) := by
          rw [hQ]; ring
        linear_combination h1
      rw [heq]
      have hQ1 : constantCoeff Q = 1 := by
        rw [hQcc hcc_eq, constantCoeff_eval, hu0 (m + 1), ← map_zero (f := constantCoeff),
          ← constantCoeff_eval]
        exact hH1
      have h1Q : 1 ≤ (1 - Q).order := by
        rw [one_le_order_iff_constCoeff_eq_zero, map_sub, map_one, hQ1, sub_self]
      calc ((m + 1 : ℕ) : ℕ∞) = 1 + (m : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
        _ ≤ (1 - Q).order + (H.eval (u m)).order := add_le_add h1Q ih
        _ ≤ _ := le_order_mul
  have hstab : ∀ m d : ℕ, (m : ℕ∞) ≤ (u (m + d) - u m).order := by
    intro m d
    induction d with
    | zero => rw [add_zero, sub_self, order_zero]; exact le_top
    | succ d ih =>
      have hdiff : u (m + (d + 1)) - u m = (u (m + d) - u m) - H.eval (u (m + d)) := by
        change (u (m + d) - H.eval (u (m + d))) - u m = _
        ring
      rw [hdiff]
      apply nat_le_order
      intro e he
      rw [map_sub, coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) ih),
        coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_lt_of_le he (Nat.le_add_right m d))
          (hstep (m + d))), sub_self]
  let w : MvPowerSeries σ K := fun d => coeff d (u (d.degree + 1))
  have hw_ord : ∀ m : ℕ, (m : ℕ∞) ≤ (w - u m).order := by
    intro m
    apply nat_le_order
    intro d hd
    rw [map_sub]
    change coeff d (u (d.degree + 1)) - coeff d (u m) = 0
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show d.degree + 1 ≤ m by omega)
    have hst := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d.degree)
      (hstab (d.degree + 1) k))
    rw [← hk, map_sub, sub_eq_zero] at hst
    rw [hst, sub_self]
  have hw0 : constantCoeff w = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (u ((0 : σ →₀ ℕ).degree + 1)) = 0
    rw [map_zero, zero_add, coeff_zero_eq_constantCoeff_apply, hu0 1]
  have hHw : H.eval w = 0 := by
    ext d
    rw [map_zero]
    obtain ⟨Q, hQ, -⟩ := geom_sum₂_mul_eval_sub H w (u (d.degree + 1))
    have hord1 : ((d.degree + 1 : ℕ) : ℕ∞) ≤ (H.eval w - H.eval (u (d.degree + 1))).order := by
      rw [hQ]
      calc ((d.degree + 1 : ℕ) : ℕ∞) = 0 + ((d.degree + 1 : ℕ) : ℕ∞) := (zero_add _).symm
        _ ≤ Q.order + (w - u (d.degree + 1)).order := add_le_add bot_le (hw_ord (d.degree + 1))
        _ ≤ _ := le_order_mul
    have h1 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d.degree) hord1)
    have h2 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d.degree)
      (hstep (d.degree + 1)))
    rw [map_sub, h2, sub_zero] at h1
    exact h1
  refine ⟨C y₀ + w, ?_, ?_⟩
  · have h1 : C δ⁻¹ * F.eval (C y₀ + w) = 0 := by
      have := hHw
      rwa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval, add_comm] at this
    have hδu : IsUnit (C δ⁻¹ : MvPowerSeries σ K) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_C]
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hd)
    exact hδu.mul_right_eq_zero.mp h1
  · rw [map_add, constantCoeff_C, hw0, add_zero]

end SimpleRoot

section StandardEtaleTaylor
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {B : Type*} [CommRing B] [Algebra K B]
  [Algebra (MvPolynomial (Fin n) K) B] [IsScalarTower K (MvPolynomial (Fin n) K) B]

/-- Base Taylor map `K[X₁,…,Xₙ] →ₐ[K] K⟦X₁,…,Xₙ⟧` centred at `ev`. -/
def standardEtaleBaseMap (ev : B →ₐ[K] K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPowerSeries (Fin n) K :=
  MvPolynomial.aeval fun i =>
    C (ev (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i))) + MvPowerSeries.X i

omit [CharZero K] [IsScalarTower K (MvPolynomial (Fin n) K) B] in
theorem standardEtaleBaseMap_X (ev : B →ₐ[K] K) (i : Fin n) :
    standardEtaleBaseMap ev (MvPolynomial.X i) =
      C (ev (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i))) + MvPowerSeries.X i :=
  MvPolynomial.aeval_X _ i

omit [CharZero K] in
theorem standardEtaleBaseMap_constantCoeff (ev : B →ₐ[K] K) (p : MvPolynomial (Fin n) K) :
    constantCoeff (standardEtaleBaseMap ev p) = ev (algebraMap (MvPolynomial (Fin n) K) B p) := by
  let ccAlg : MvPowerSeries (Fin n) K →ₐ[K] K :=
    { toRingHom := constantCoeff, commutes' := fun c => constantCoeff_C c }
  let lhs : MvPolynomial (Fin n) K →ₐ[K] K := ccAlg.comp (standardEtaleBaseMap ev)
  let rhs : MvPolynomial (Fin n) K →ₐ[K] K := ev.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B)
  have h : lhs = rhs := by
    apply MvPolynomial.algHom_ext; intro i
    change constantCoeff (standardEtaleBaseMap ev (MvPolynomial.X i)) = _
    rw [standardEtaleBaseMap_X, map_add, constantCoeff_C, constantCoeff_X, add_zero]
    rfl
  exact AlgHom.congr_fun h p

omit [CharZero K] [IsScalarTower K (MvPolynomial (Fin n) K) B] in
theorem standardEtaleBaseMap_mem_geomSeries (O : Subring K)
    (hden : ∀ x : K, ∃ N : ℕ, N ≠ 0 ∧ (N : K) * x ∈ O)
    (ev : B →ₐ[K] K) (p : MvPolynomial (Fin n) K) :
    standardEtaleBaseMap ev p ∈ geomSeries O := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [standardEtaleBaseMap, MvPolynomial.aeval_C]
    exact C_mem_geomSeries O hden c
  | add p q hp hq =>
    rw [map_add]; exact Subring.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, standardEtaleBaseMap_X]
    refine Subring.mul_mem _ hp (Subring.add_mem _ (C_mem_geomSeries O hden _) ?_)
    exact intSeries_le_geomSeries O (fun d => by
      classical
      rw [MvPowerSeries.coeff_X]
      split_ifs <;> [exact O.one_mem; exact O.zero_mem])

/-- **Taylor expansion on a standard étale algebra** `B` over `K[X₁,…,Xₙ]`, centred at `ev`,
bundled with its values on `K[X₁,…,Xₙ]` and the constant term at `P.x`. -/
def standardEtaleTaylorBundle (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B)
    (ev : B →ₐ[K] K) :
    { τ : B →ₐ[K] MvPowerSeries (Fin n) K //
      (∀ p : MvPolynomial (Fin n) K,
        τ (algebraMap (MvPolynomial (Fin n) K) B p) = standardEtaleBaseMap ev p) ∧
      constantCoeff (τ P.x) = ev P.x } := by
  let base := standardEtaleBaseMap (n := n) ev
  let F : Polynomial (MvPowerSeries (Fin n) K) := P.f.map base.toRingHom
  let y₀ : K := ev P.x
  have hcomp : constantCoeff.comp base.toRingHom =
      ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) :=
    RingHom.ext fun p => standardEtaleBaseMap_constantCoeff (n := n) ev p
  have h0 : constantCoeff (F.eval (C y₀)) = 0 := by
    rw [constantCoeff_eval, constantCoeff_C, Polynomial.map_map, Polynomial.eval_map, hcomp]
    change Polynomial.eval₂ (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
      (ev.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1
    rw [Polynomial.aeval_def] at hf
    rw [hf, map_zero]
  have hd : constantCoeff (F.derivative.eval (C y₀)) ≠ 0 := by
    rw [Polynomial.derivative_map, constantCoeff_eval, constantCoeff_C, Polynomial.map_map,
      Polynomial.eval_map, hcomp]
    change Polynomial.eval₂ (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
      (ev.toRingHom P.x) P.f.derivative ≠ 0
    rw [← Polynomial.hom_eval₂]
    have hu := P.hasMap.isUnit_derivative_f.map ev
    rw [Polynomial.aeval_def] at hu
    exact hu.ne_zero
  let y := (exists_root_mvPowerSeries h0 hd).choose
  have hy : F.eval y = 0 ∧ constantCoeff y = y₀ := (exists_root_mvPowerSeries h0 hd).choose_spec
  letI : Algebra (MvPolynomial (Fin n) K) (MvPowerSeries (Fin n) K) := base.toRingHom.toAlgebra
  have hhas : P.HasMap y := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hy.1
    · rw [MvPowerSeries.isUnit_iff_constantCoeff, Polynomial.aeval_def, ← Polynomial.eval_map,
        constantCoeff_eval, hy.2, Polynomial.map_map, Polynomial.eval_map]
      change IsUnit (Polynomial.eval₂ (constantCoeff.comp base.toRingHom) (ev.toRingHom P.x) P.g)
      rw [hcomp, ← Polynomial.hom_eval₂]
      have hu := P.hasMap.2.map ev
      rw [Polynomial.aeval_def] at hu
      exact hu
  let τR : B →ₐ[MvPolynomial (Fin n) K] MvPowerSeries (Fin n) K :=
    (P.lift y hhas).comp P.equivRing.toAlgHom
  refine ⟨
    { toRingHom := τR.toRingHom
      commutes' := fun c => by
        change τR (algebraMap K B c) = C c
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) B c, τR.commutes]
        exact MvPolynomial.aeval_C _ c },
    fun p => τR.commutes p, ?_⟩
  change constantCoeff ((P.lift y hhas) (P.equivRing P.x)) = y₀
  rw [P.equivRing_x, P.lift_X]
  exact hy.2

/-- **Taylor expansion on a standard étale algebra** `B` over `K[X₁,…,Xₙ]`, centred at `ev`. -/
def standardEtaleTaylor (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B)
    (ev : B →ₐ[K] K) : B →ₐ[K] MvPowerSeries (Fin n) K :=
  (standardEtaleTaylorBundle P ev).1

theorem standardEtaleTaylor_algebraMap (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B)
    (ev : B →ₐ[K] K) (p : MvPolynomial (Fin n) K) :
    standardEtaleTaylor P ev (algebraMap (MvPolynomial (Fin n) K) B p) =
      standardEtaleBaseMap ev p :=
  (standardEtaleTaylorBundle P ev).2.1 p

theorem standardEtaleTaylor_x_constantCoeff
    (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B) (ev : B →ₐ[K] K) :
    constantCoeff (standardEtaleTaylor P ev P.x) = ev P.x :=
  (standardEtaleTaylorBundle P ev).2.2

/-- **Constant term of `standardEtaleTaylor` is `ev`.** -/
theorem standardEtaleTaylor_constantCoeff
    (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B) (ev : B →ₐ[K] K) (b : B) :
    constantCoeff (standardEtaleTaylor P ev b) = ev b := by
  let _ : Algebra (MvPolynomial (Fin n) K) K :=
    (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)).toAlgebra
  let φ₁ : B →ₐ[MvPolynomial (Fin n) K] K :=
    { toRingHom := constantCoeff.comp (standardEtaleTaylor P ev).toRingHom
      commutes' := fun p => by
        change constantCoeff (standardEtaleTaylor P ev (algebraMap _ _ p)) = _
        rw [standardEtaleTaylor_algebraMap, standardEtaleBaseMap_constantCoeff]
        rfl }
  let φ₂ : B →ₐ[MvPolynomial (Fin n) K] K :=
    { toRingHom := ev.toRingHom
      commutes' := fun _ => rfl }
  have h : φ₁ = φ₂ := P.hom_ext (standardEtaleTaylor_x_constantCoeff P ev)
  exact AlgHom.congr_fun h b

omit [CharZero K] in
/-- **Uniqueness of standard étale maps into `MvPowerSeries`**: two `K`-algebra homs agreeing on
`K[X₁,…,Xₙ]` and on the constant term of `P.x` are equal. -/
theorem standardEtale_hom_unique (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B)
    (ev : B →ₐ[K] K) (φ₁ φ₂ : B →ₐ[K] MvPowerSeries (Fin n) K)
    (hvar : ∀ i : Fin n, φ₁ (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i)) =
      φ₂ (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i)))
    (hcc₁ : constantCoeff (φ₁ P.x) = ev P.x)
    (hcc₂ : constantCoeff (φ₂ P.x) = ev P.x)
    (hvar_cc : ∀ i : Fin n,
      constantCoeff (φ₁ (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i))) =
        ev (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i))) :
    φ₁ = φ₂ := by
  have hR : φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) =
      φ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) := by
    have : φ₁.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B) =
        φ₂.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B) := by
      apply MvPolynomial.algHom_ext; intro i; exact hvar i
    exact congrArg AlgHom.toRingHom this
  let _ : Algebra (MvPolynomial (Fin n) K) (MvPowerSeries (Fin n) K) :=
    (φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)).toAlgebra
  let ψ₁ : B →ₐ[MvPolynomial (Fin n) K] MvPowerSeries (Fin n) K :=
    { toRingHom := φ₁.toRingHom, commutes' := fun _ => rfl }
  let ψ₂ : B →ₐ[MvPolynomial (Fin n) K] MvPowerSeries (Fin n) K :=
    { toRingHom := φ₂.toRingHom, commutes' := fun p => (RingHom.congr_fun hR p).symm }
  set F : Polynomial (MvPowerSeries (Fin n) K) :=
    P.f.map (φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
  have h1 : F.eval (φ₁ P.x) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) (φ₁.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1; rw [Polynomial.aeval_def] at hf; rw [hf, map_zero]
  have h2 : F.eval (φ₂ P.x) = 0 := by
    have hF2 : F = P.f.map (φ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) := by
      simp only [F, hR]
    rw [hF2, Polynomial.eval_map]
    change Polynomial.eval₂ (φ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) (φ₂.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1; rw [Polynomial.aeval_def] at hf; rw [hf, map_zero]
  have hRcc : constantCoeff.comp (φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) =
      ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) := by
    let ccAlg : MvPowerSeries (Fin n) K →ₐ[K] K :=
      { toRingHom := constantCoeff, commutes' := fun c => constantCoeff_C c }
    have : ccAlg.comp (φ₁.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B)) =
        ev.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B) := by
      apply MvPolynomial.algHom_ext; intro i; exact hvar_cc i
    exact congrArg AlgHom.toRingHom this
  have hd : constantCoeff (F.derivative.eval (φ₁ P.x)) ≠ 0 := by
    rw [Polynomial.derivative_map, constantCoeff_eval, hcc₁, Polynomial.map_map, hRcc,
      Polynomial.eval_map]
    change Polynomial.eval₂ (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
      (ev.toRingHom P.x) P.f.derivative ≠ 0
    rw [← Polynomial.hom_eval₂]
    have hu := P.hasMap.isUnit_derivative_f.map ev
    rw [Polynomial.aeval_def] at hu
    exact hu.ne_zero
  have hx : ψ₁ P.x = ψ₂ P.x := root_mvPowerSeries_unique h1 h2 (hcc₁.trans hcc₂.symm) hd
  have hψ : ψ₁ = ψ₂ := P.hom_ext hx
  exact AlgHom.ext fun b => AlgHom.congr_fun hψ b

/-- **Every image of `standardEtaleTaylor` has geometric denominators.** -/
theorem standardEtaleTaylor_mem_geomSeries (O : Subring K)
    (hden : ∀ x : K, ∃ N : ℕ, N ≠ 0 ∧ (N : K) * x ∈ O)
    (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B) (ev : B →ₐ[K] K) (b : B) :
    standardEtaleTaylor P ev b ∈ geomSeries O := by
  set τ := standardEtaleTaylor P ev
  set F : Polynomial (MvPowerSeries (Fin n) K) := P.f.map (standardEtaleBaseMap ev).toRingHom
  have hF : ∀ k, F.coeff k ∈ geomSeries O := fun k => by
    rw [Polynomial.coeff_map]
    exact standardEtaleBaseMap_mem_geomSeries O hden ev _
  have hx_eval : F.eval (τ P.x) = 0 := by
    have hcomp : (standardEtaleBaseMap ev).toRingHom =
        τ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) :=
      RingHom.ext fun p => (standardEtaleTaylor_algebraMap P ev p).symm
    have hF' : F = P.f.map (τ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) := by
      simp only [F, hcomp]
    rw [hF', Polynomial.eval_map]
    change Polynomial.eval₂ (τ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) (τ.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1; rw [Polynomial.aeval_def] at hf; rw [hf, map_zero]
  have hx_der : constantCoeff (F.derivative.eval (τ P.x)) ≠ 0 := by
    rw [Polynomial.derivative_map, constantCoeff_eval, standardEtaleTaylor_constantCoeff,
      Polynomial.map_map, Polynomial.eval_map]
    have hcomp : constantCoeff.comp (standardEtaleBaseMap ev).toRingHom =
        ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) :=
      RingHom.ext fun p => standardEtaleBaseMap_constantCoeff ev p
    rw [hcomp]
    change Polynomial.eval₂ (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
      (ev.toRingHom P.x) P.f.derivative ≠ 0
    rw [← Polynomial.hom_eval₂]
    have hu := P.hasMap.isUnit_derivative_f.map ev
    rw [Polynomial.aeval_def] at hu
    exact hu.ne_zero
  have hx_mem : τ P.x ∈ geomSeries O := geom_of_root O hden hF hx_eval hx_der
  obtain ⟨q, k, hq⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x b
  have hτq : ∀ r : Polynomial (MvPolynomial (Fin n) K), τ (Polynomial.aeval P.x r) ∈ geomSeries O := by
    intro r
    rw [Polynomial.aeval_def]
    change τ.toRingHom (Polynomial.eval₂ (algebraMap (MvPolynomial (Fin n) K) B) P.x r) ∈ _
    rw [Polynomial.hom_eval₂]
    have hcomp : τ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) =
        (standardEtaleBaseMap ev).toRingHom :=
      RingHom.ext fun p => standardEtaleTaylor_algebraMap P ev p
    rw [hcomp, ← Polynomial.eval_map]
    exact eval_mem_of_coeff_mem (geomSeries O) (fun j => by
      rw [Polynomial.coeff_map]; exact standardEtaleBaseMap_mem_geomSeries O hden ev _) hx_mem
  have hg_mem : τ (P.g.aeval P.x) ∈ geomSeries O := hτq P.g
  have hg_cc : constantCoeff (τ (P.g.aeval P.x)) ≠ 0 := by
    rw [standardEtaleTaylor_constantCoeff]
    exact (P.hasMap.2.map ev).ne_zero
  have hginv : (τ (P.g.aeval P.x))⁻¹ ∈ geomSeries O := inv_mem_geomSeries O hden hg_mem hg_cc
  have hmul : τ b * (τ (P.g.aeval P.x)) ^ k = τ (q.aeval P.x) := by
    rw [← map_pow, ← map_mul, hq]
  have hb_eq : τ b = τ (q.aeval P.x) * ((τ (P.g.aeval P.x))⁻¹) ^ k := by
    rw [← hmul, mul_assoc, ← mul_pow, MvPowerSeries.mul_inv_cancel _ hg_cc, one_pow, mul_one]
  rw [hb_eq]
  exact Subring.mul_mem _ (hτq q) (Subring.pow_mem _ hginv k)

omit [CharZero K] in
/-- **Dual-number maps out of a standard étale algebra are determined on `K[X₁,…,Xₙ]`**
once they agree with `ev` on the constant part. -/
theorem standardEtale_dualHom_eq_of_vars (P : StandardEtalePresentation (MvPolynomial (Fin n) K) B)
    (ev : B →ₐ[K] K) (ψ₁ ψ₂ : B →ₐ[K] DualNumber K)
    (hvar : ∀ i : Fin n, ψ₁ (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i)) =
      ψ₂ (algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X i)))
    (hfst₁ : ∀ b, (ψ₁ b).fst = ev b) (hfst₂ : ∀ b, (ψ₂ b).fst = ev b) : ψ₁ = ψ₂ := by
  have hR : ψ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) =
      ψ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) := by
    have : ψ₁.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B) =
        ψ₂.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) B) := by
      apply MvPolynomial.algHom_ext; intro i; exact hvar i
    exact congrArg AlgHom.toRingHom this
  let _ : Algebra (MvPolynomial (Fin n) K) (DualNumber K) :=
    (ψ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)).toAlgebra
  let φ₁ : B →ₐ[MvPolynomial (Fin n) K] DualNumber K :=
    { toRingHom := ψ₁.toRingHom, commutes' := fun _ => rfl }
  let φ₂ : B →ₐ[MvPolynomial (Fin n) K] DualNumber K :=
    { toRingHom := ψ₂.toRingHom, commutes' := fun p => (RingHom.congr_fun hR p).symm }
  set F : Polynomial (DualNumber K) :=
    P.f.map (ψ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
  have h1 : F.eval (ψ₁ P.x) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (ψ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) (ψ₁.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1; rw [Polynomial.aeval_def] at hf; rw [hf, map_zero]
  have h2 : F.eval (ψ₂ P.x) = 0 := by
    have hF2 : F = P.f.map (ψ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) := by
      simp only [F, hR]
    rw [hF2, Polynomial.eval_map]
    change Polynomial.eval₂ (ψ₂.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) (ψ₂.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1; rw [Polynomial.aeval_def] at hf; rw [hf, map_zero]
  have hdiff_fst : (ψ₁ P.x - ψ₂ P.x).fst = 0 := by
    rw [TrivSqZeroExt.fst_sub, hfst₁, hfst₂, sub_self]
  set d : K := (ψ₁ P.x - ψ₂ P.x).snd
  have hsub_eq : ψ₁ P.x - ψ₂ P.x = TrivSqZeroExt.inr d :=
    TrivSqZeroExt.ext hdiff_fst rfl
  have hQ : ∃ Q : DualNumber K, F.eval (ψ₁ P.x) - F.eval (ψ₂ P.x) = Q * (ψ₁ P.x - ψ₂ P.x) ∧
      Q.fst = (F.derivative.eval (ψ₁ P.x)).fst := by
    set m := F.natDegree + 1
    set Q : DualNumber K :=
      ∑ k ∈ Finset.range (m + 1), F.coeff k * ∑ j ∈ Finset.range k, ψ₁ P.x ^ j * ψ₂ P.x ^ (k - 1 - j)
    refine ⟨Q, ?_, ?_⟩
    · rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by omega),
        Polynomial.eval_eq_sum_range' (n := m + 1) (by omega)]
      simp only [Q, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, geom_sum₂_mul, mul_sub]
    · set fstH := (TrivSqZeroExt.fstHom K K K).toRingHom
      change fstH Q = fstH (F.derivative.eval (ψ₁ P.x))
      simp only [Q, map_sum, map_mul]
      rw [Finset.sum_range_succ']
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      rw [Polynomial.eval_eq_sum_range' (n := m)
        (lt_of_le_of_lt (Polynomial.natDegree_derivative_le F) (by omega)), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Polynomial.coeff_derivative, map_mul, map_add, map_natCast, map_one, map_pow]
      have hsum : ∑ j ∈ Finset.range (k + 1),
          fstH (ψ₁ P.x ^ j) * fstH (ψ₂ P.x ^ (k + 1 - 1 - j)) =
            ((k + 1 : ℕ) : K) * fstH (ψ₁ P.x) ^ k := by
        trans ∑ j ∈ Finset.range (k + 1), fstH (ψ₁ P.x) ^ k
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Nat.add_sub_cancel, map_pow, map_pow,
            show fstH (ψ₂ P.x) = fstH (ψ₁ P.x) from (hfst₂ P.x).trans (hfst₁ P.x).symm,
            ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum, Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨Q, hQ, hQfst⟩ := hQ
  have hQ0 : Q * (ψ₁ P.x - ψ₂ P.x) = 0 := by rw [← hQ, h1, h2, sub_self]
  have hQne : Q.fst ≠ 0 := by
    rw [hQfst]
    set fstH := (TrivSqZeroExt.fstHom K K K).toRingHom
    change fstH (F.derivative.eval (ψ₁ P.x)) ≠ 0
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcomp : fstH.comp (ψ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B)) =
        ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B) :=
      RingHom.ext fun p => hfst₁ _
    have hx : fstH (ψ₁ P.x) = ev P.x := hfst₁ P.x
    rw [hcomp, hx]
    change Polynomial.eval₂ (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) B))
      (ev.toRingHom P.x) P.f.derivative ≠ 0
    rw [← Polynomial.hom_eval₂]
    have hu := P.hasMap.isUnit_derivative_f.map ev
    rw [Polynomial.aeval_def] at hu
    exact hu.ne_zero
  have hd0 : d = 0 := by
    have := congrArg TrivSqZeroExt.snd hQ0
    rw [hsub_eq, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.snd_zero, smul_eq_mul, MulOpposite.op_zero, zero_smul, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hQne
  have hx : φ₁ P.x = φ₂ P.x := by
    change ψ₁ P.x = ψ₂ P.x
    rw [← sub_eq_zero, hsub_eq, hd0, TrivSqZeroExt.inr_zero]
  have hφ : φ₁ = φ₂ := P.hom_ext hx
  exact AlgHom.ext fun b => AlgHom.congr_fun hφ b

end StandardEtaleTaylor

section LineAndRescale
variable {K : Type*} [Field K] {n : ℕ}

/-- **Coordinate-line restriction** `K⟦X₁,…,Xₙ⟧ →+* K⟦t⟧` sending `X_j ↦ t`, `X_i ↦ 0` (`i ≠ j`). -/
def lineRestrict (j : Fin n) : MvPowerSeries (Fin n) K →+* PowerSeries K :=
  (MvPowerSeries.substAlgHom (a := fun i : Fin n =>
    if i = j then (PowerSeries.X : PowerSeries K) else 0)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      split_ifs
      · exact PowerSeries.constantCoeff_X
      · exact map_zero _)).toRingHom

theorem lineRestrict_coeff (j : Fin n) (φ : MvPowerSeries (Fin n) K) (k : ℕ) :
    PowerSeries.coeff k (lineRestrict j φ) = coeff (Finsupp.single j k) φ := by
  unfold lineRestrict
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
  change coeff (Finsupp.single () k) (MvPowerSeries.subst _ φ) = _
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    split_ifs
    · exact PowerSeries.constantCoeff_X
    · exact map_zero _)]
  rw [finsum_eq_single _ (Finsupp.single j k)]
  · rw [Finsupp.prod_single_index (by simp)]
    simp only [↓reduceIte, smul_eq_mul]
    rw [show coeff (Finsupp.single () k) ((PowerSeries.X : PowerSeries K) ^ k) = 1 from by
      change PowerSeries.coeff k (PowerSeries.X ^ k) = 1; simp, mul_one]
  · intro d hd
    have h0 : coeff (Finsupp.single () k)
        (d.prod fun i e => (if i = j then (PowerSeries.X : PowerSeries K) else 0) ^ e) = 0 := by
      by_cases hsupp : ∀ i ∈ d.support, i = j
      · have hd_eq : d = Finsupp.single j (d j) := by
          ext i
          by_cases hi : i = j
          · subst hi; simp
          · rw [Finsupp.single_eq_of_ne hi]
            by_contra hne
            exact hi (hsupp i (Finsupp.mem_support_iff.mpr hne))
        have hdk : d j ≠ k := fun h => hd (hd_eq.trans (by rw [h]))
        rw [hd_eq, Finsupp.prod_single_index (by simp)]
        simp only [↓reduceIte]
        change PowerSeries.coeff k ((PowerSeries.X : PowerSeries K) ^ d j) = 0
        rw [PowerSeries.coeff_X_pow, if_neg (Ne.symm hdk)]
      · push Not at hsupp
        obtain ⟨i, hi, hij⟩ := hsupp
        have hprod : (d.prod fun i e =>
            (if i = j then (PowerSeries.X : PowerSeries K) else 0) ^ e) = 0 := by
          refine Finset.prod_eq_zero hi ?_
          dsimp only
          rw [if_neg hij, zero_pow (Finsupp.mem_support_iff.mp hi)]
        rw [hprod, map_zero]
    rw [h0, smul_zero]

theorem lineRestrict_constantCoeff (j : Fin n) (φ : MvPowerSeries (Fin n) K) :
    PowerSeries.constantCoeff (lineRestrict j φ) = constantCoeff φ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, lineRestrict_coeff, Finsupp.single_zero,
    coeff_zero_eq_constantCoeff_apply]

/-- Restriction of an integral series lies in the image of `PowerSeries O`. -/
theorem lineRestrict_intSeries (O : Subring K) (j : Fin n) {φ : MvPowerSeries (Fin n) K}
    (hφ : φ ∈ intSeries O) :
    ∃ ψ : PowerSeries O, ψ.map O.subtype = lineRestrict j φ :=
  ⟨PowerSeries.mk fun k => ⟨coeff (Finsupp.single j k) φ, hφ _⟩, PowerSeries.ext fun k => by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, lineRestrict_coeff]; rfl⟩

/-- **Substitution of integral series with zero constant term preserves `intSeries O`.** -/
theorem subst_mem_intSeries (O : Subring K) {P : Fin n → MvPowerSeries (Fin n) K}
    (hP0 : ∀ i, constantCoeff (P i) = 0) (hPint : ∀ i, P i ∈ intSeries O)
    {φ : MvPowerSeries (Fin n) K} (hφ : φ ∈ intSeries O) :
    MvPowerSeries.subst P φ ∈ intSeries O := by
  intro d
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hP0
  rw [MvPowerSeries.coeff_subst hsub]
  rw [finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite hsub φ d)]
  refine Subring.sum_mem _ fun e _ => Subring.mul_mem _ (hφ e) ?_
  have hprod : (e.prod fun i k => P i ^ k) ∈ intSeries O :=
    Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hPint i) _
  exact hprod d

theorem rescale_subst_comm [CharZero K] {P : Fin n → MvPowerSeries (Fin n) K}
    (hP0 : ∀ i, constantCoeff (P i) = 0) (M : ℕ) (hM : M ≠ 0) (φ : MvPowerSeries (Fin n) K) :
    rescale (fun _ => (M : K)) (MvPowerSeries.subst P φ) =
      MvPowerSeries.subst (fun i => C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i))
        (rescale (fun _ => (M : K)) φ) := by
  have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hP'0 : ∀ i, constantCoeff (C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i)) = 0 :=
    fun i => by rw [map_mul, constantCoeff_rescale_const, hP0 i, mul_zero]
  have hsub1 := MvPowerSeries.hasSubst_of_constantCoeff_zero hP0
  have hsub2 := MvPowerSeries.hasSubst_of_constantCoeff_zero hP'0
  ext d
  rw [coeff_rescale_const, MvPowerSeries.coeff_subst hsub1, MvPowerSeries.coeff_subst hsub2]
  have hterm : ∀ e : Fin n →₀ ℕ,
      (M : K) ^ d.degree * (coeff e φ • coeff d (e.prod fun i k => P i ^ k)) =
        coeff e (rescale (fun _ => (M : K)) φ) •
          coeff d (e.prod fun i k => (C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i)) ^ k) := by
    intro e
    have hprod : (e.prod fun i k => (C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i)) ^ k) =
        C ((M : K)⁻¹ ^ e.degree) * rescale (fun _ => (M : K)) (e.prod fun i k => P i ^ k) := by
      simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      congr 2
      exact Finset.prod_pow_eq_pow_sum e.support (fun x => e x) (M : K)⁻¹
    rw [hprod, coeff_C_mul, coeff_rescale_const, coeff_rescale_const, smul_eq_mul, smul_eq_mul]
    have : (M : K) ^ e.degree * ((M : K)⁻¹ ^ e.degree * ((M : K) ^ d.degree *
        coeff d (e.prod fun i k => P i ^ k))) =
        (M : K) ^ d.degree * coeff d (e.prod fun i k => P i ^ k) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hMK, one_pow, one_mul]
    linear_combination coeff e φ * this.symm
  rw [← smul_eq_mul, smul_finsum' ((M : K) ^ d.degree) (MvPowerSeries.coeff_subst_finite hsub1 φ d)]
  exact finsum_congr fun e => (smul_eq_mul _ _).trans (hterm e)

/-- **Simultaneous rescaling** making finitely many geometric series (with integral constant terms)
and a substitution `P` (with zero constant term and integral linear part) all integral. -/
theorem exists_rescale_intSeries_and_subst [CharZero K] (O : Subring K)
    {ι : Type*} (s : Finset ι) {g : ι → MvPowerSeries (Fin n) K}
    (hg : ∀ i ∈ s, g i ∈ geomSeries O) (hg0 : ∀ i ∈ s, constantCoeff (g i) ∈ O)
    {P : Fin n → MvPowerSeries (Fin n) K}
    (hP : ∀ i, P i ∈ geomSeries O) (hP0 : ∀ i, constantCoeff (P i) = 0)
    (hPlin : ∀ i j, coeff (Finsupp.single j 1) (P i) ∈ O) :
    ∃ M : ℕ, M ≠ 0 ∧
      (∀ i ∈ s, rescale (fun _ => (M : K)) (g i) ∈ intSeries O) ∧
      (∀ i, C ((M : K)⁻¹) * rescale (fun _ => (M : K)) (P i) ∈ intSeries O) := by
  obtain ⟨N₁, M₁, hN₁, hM₁, hb₁⟩ := exists_common_geomBound O s hg
  obtain ⟨N₂, M₂, hN₂, hM₂, hb₂⟩ := exists_common_geomBound O (Finset.univ : Finset (Fin n))
    (f := P) fun i _ => hP i
  set N := N₁ * N₂
  set M₀ := M₁ * M₂
  have hN : N ≠ 0 := mul_ne_zero hN₁ hN₂
  have hM₀ : M₀ ≠ 0 := mul_ne_zero hM₁ hM₂
  set M := M₀ * M₀ * N
  have hM : M ≠ 0 := by positivity
  refine ⟨M, hM, fun i hi => ?_, fun i d => ?_⟩
  · have hb : GeomBound O N M₀ (g i) := (hb₁ i hi).mono O (dvd_mul_right _ _) (dvd_mul_right _ _)
    have h1 : rescale (fun _ => (N : K)) (rescale (fun _ => (M₀ : K)) (g i)) ∈ intSeries O :=
      rescale_mem_intSeries_of_mul O N hb
        (by rw [constantCoeff_rescale_const]; exact hg0 i hi)
    have h2 : rescale (fun _ => (M : K)) (g i) =
        rescale (fun _ => (M₀ : K)) (rescale (fun _ => (N : K)) (rescale (fun _ => (M₀ : K)) (g i))) := by
      rw [rescale_const_rescale_const, rescale_const_rescale_const]
      congr 1; ext _; push_cast [M]; ring
    rw [h2]
    exact rescale_mem_intSeries O (natCast_mem O M₀) h1
  · rw [coeff_C_mul, coeff_rescale_const]
    rcases Nat.eq_zero_or_pos d.degree with hd0 | hdpos
    · rw [Finsupp.degree_eq_zero_iff] at hd0
      rw [hd0, coeff_zero_eq_constantCoeff_apply, hP0 i, mul_zero, mul_zero]
      exact O.zero_mem
    · by_cases hd1 : d.degree = 1
      · rw [hd1, pow_one, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hM)]
        have hsum : d.sum (fun _ k => k) = 1 := hd1
        obtain ⟨j, hj⟩ : ∃ j, d = Finsupp.single j 1 := by
          have hne : d.support.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [Finsupp.sum, hemp] at hsum
          obtain ⟨j, hj⟩ := hne
          have hdj : d j = 1 := by
            have hle : d j ≤ ∑ k ∈ d.support, d k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
            have hpos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            change ∑ k ∈ d.support, d k = 1 at hsum
            omega
          refine ⟨j, ?_⟩
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [hdj]
          · rw [Finsupp.single_eq_of_ne hkj]
            by_contra hdk
            have hk : k ∈ d.support := Finsupp.mem_support_iff.mpr hdk
            have hle : d j + d k ≤ ∑ l ∈ d.support, d l :=
              Finset.add_le_sum (fun _ _ => Nat.zero_le _) hj hk (Ne.symm hkj)
            have hpos : 0 < d k := Nat.pos_of_ne_zero hdk
            change ∑ l ∈ d.support, d l = 1 at hsum
            omega
        rw [hj]
        exact hPlin i j
      · have hd2 : 2 ≤ d.degree := by omega
        have hb : GeomBound O N M₀ (P i) :=
          (hb₂ i (Finset.mem_univ _)).mono O (dvd_mul_left _ _) (dvd_mul_left _ _)
        have hbd := hb d
        rw [coeff_C_mul, coeff_rescale_const] at hbd
        have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM
        have hfactor : (M : K)⁻¹ * ((M : K) ^ d.degree * coeff d (P i)) =
            ((M₀ : K) ^ (2 * d.degree - 2 - d.degree) * (N : K) ^ (d.degree - 2)) *
              ((N : K) * ((M₀ : K) ^ d.degree * coeff d (P i))) := by
          have hM_eq : (M : K) = (M₀ : K) ^ 2 * (N : K) := by push_cast [M]; ring
          have hpow : (M : K)⁻¹ * (M : K) ^ d.degree = (M : K) ^ (d.degree - 1) := by
            conv_lhs => rw [show d.degree = (d.degree - 1) + 1 by omega]
            rw [pow_succ, mul_comm ((M : K) ^ _), ← mul_assoc, inv_mul_cancel₀ hMK, one_mul]
          rw [← mul_assoc, hpow, hM_eq, mul_pow, ← pow_mul]
          have h1 : 2 * (d.degree - 1) = (2 * d.degree - 2 - d.degree) + d.degree := by omega
          have h2 : d.degree - 1 = (d.degree - 2) + 1 := by omega
          rw [h1, h2, pow_add, pow_succ]
          ring
        rw [hfactor]
        exact O.mul_mem (O.mul_mem (O.pow_mem (natCast_mem O M₀) _)
          (O.pow_mem (natCast_mem O N) _)) hbd

end LineAndRescale

section TangentConverse
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
variable (L : IntermediateField ℚ Closure)

/-- **Converse to `tangentRingHom`**: an `L`-algebra map `ψ : Γ(G, U) →+* DualNumber L` whose
constant part agrees with evaluation at `0` comes from a tangent vector `t : tangent (closedPoint L) G`. -/
def tangentOfRingHom {G : FieldVariety L} [GrpObj G] {U : G.left.Opens}
    (hU : IsAffineOpen U) (he : identityPoint L G ∈ U)
    (ψ : Γ(G.left, U) →+* DualNumber L)
    (hbase : ψ.comp (chartBaseMap L U) = TrivSqZeroExt.inlHom L L)
    (hfst : (TrivSqZeroExt.fstHom L L L).toRingHom.comp ψ =
      (TrivSqZeroExt.fstHom L L L).toRingHom.comp (tangentRingHom L hU he (1 : tangent (closedPoint L) G))) :
    { t : tangent (closedPoint L) G // tangentRingHom L hU he t = ψ } := by
  let fLeft : (dualTest L).left ⟶ G.left :=
    Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec
  have hfac : Spec.map (CommRingCat.ofHom (chartBaseMap L U)) = hU.fromSpec ≫ G.hom := by
    change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ G.hom.appLE ⊤ U le_top) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec G.hom (isAffineOpen_top (numberBase L)) hU le_top
  have hhom : fLeft ≫ G.hom = (dualTest L).hom := by
    change Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec ≫ G.hom =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom L L))
    rw [← hfac, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hbase]
  let f : dualTest L ⟶ G := Over.homMk fLeft hhom
  have hf_mem : closedPoint L ≫ f = (1 : pointTest L ⟶ G) := by
    apply Over.OverMorphism.ext
    have h1 : (closedPoint L ≫ f).left =
        Spec.map (CommRingCat.ofHom ((TrivSqZeroExt.fstHom L L L).toRingHom.comp ψ)) ≫ hU.fromSpec := by
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec) = _
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h2 : (1 : pointTest L ⟶ G).left =
        Spec.map (CommRingCat.ofHom ((TrivSqZeroExt.fstHom L L L).toRingHom.comp
          (tangentRingHom L hU he (1 : tangent (closedPoint L) G)))) ≫ hU.fromSpec := by
      have h1t : (closedPoint L ≫ (1 : tangent (closedPoint L) G).1).left = (1 : pointTest L ⟶ G).left :=
        congrArg CommaMorphism.left ((mem_tangent _ _).mp (1 : tangent (closedPoint L) G).2)
      rw [← h1t]
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom) ≫
        (1 : tangent (closedPoint L) G).1.left = _
      rw [← liftToAffine_fac L hU (1 : tangent (closedPoint L) G).1
          (tangent_mem_open L he (1 : tangent (closedPoint L) G)),
        ← spec_map_tangentRingHom L hU he (1 : tangent (closedPoint L) G),
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [h1, hfst, ← h2]
  let t : tangent (closedPoint L) G := ⟨f, (mem_tangent _ _).mpr hf_mem⟩
  refine ⟨t, ?_⟩
  have hspec : Spec.map (CommRingCat.ofHom (tangentRingHom L hU he t)) =
      Spec.map (CommRingCat.ofHom ψ) := by
    rw [spec_map_tangentRingHom]
    apply (cancel_mono hU.fromSpec).mp
    rw [liftToAffine_fac]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)

end TangentConverse

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
