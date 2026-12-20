/- Ravel Project, various models
**Unrescaled integral Taylor maps on smooth algebras over an arbitrary commutative ring `A`
(Piece 1, Sub-part 1.1: Lemmas 1.1.1–1.1.2).**

Generalizes Hensel/Newton iteration (`exists_root_mvPowerSeries_ring`,
`root_mvPowerSeries_unique_ring`) and `standardEtaleTaylorRing` from fields to arbitrary
commutative rings `A` (e.g., `𝒪_v = v.adicCompletionIntegers F`), producing an **unrescaled**
(`M = 1`, zero denominators) Taylor homomorphism `τ : R →ₐ[A] MvPowerSeries (Fin n) A` for any
smooth `A`-algebra at a local section `ε : S →ₐ[A] A` (`smoothAt_exists_unrescaledTaylor`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCanonicalTaylor
import Mathlib.RingTheory.Unramified.LocalStructure
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open MvPowerSeries

section SimpleRootRing
variable {A : Type*} [CommRing A] {σ : Type*}

theorem constantCoeff_eval_ring (F : Polynomial (MvPowerSeries σ A)) (y : MvPowerSeries σ A) :
    constantCoeff (F.eval y) = (F.map constantCoeff).eval (constantCoeff y) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]

theorem geom_sum₂_mul_eval_sub_ring (F : Polynomial (MvPowerSeries σ A))
    (y z : MvPowerSeries σ A) :
    ∃ Q : MvPowerSeries σ A, F.eval y - F.eval z = Q * (y - z) ∧
      (constantCoeff y = constantCoeff z →
        constantCoeff Q = constantCoeff (F.derivative.eval y)) := by
  let Q : MvPowerSeries σ A :=
    ∑ k ∈ Finset.range (F.natDegree + 1),
      F.coeff k * ∑ i ∈ Finset.range k, y ^ i * z ^ (k - 1 - i)
  refine ⟨Q, ?_, ?_⟩
  · simp only [Q, Polynomial.eval_eq_sum_range, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, mul_assoc]
    congr 1
    exact (geom_sum₂_mul y z k).symm
  · intro hcc
    have hder : F.derivative.eval y =
        ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * ((k : MvPowerSeries σ A) * y ^ (k - 1)) := by
      rw [Polynomial.eval_eq_sum_range' (n := F.natDegree + 1)
        (Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le F).trans (Nat.sub_le _ _)))]
      have h0 : ∑ k ∈ Finset.range (F.natDegree + 1), F.derivative.coeff k * y ^ k =
          ∑ k ∈ Finset.range (F.natDegree + 1),
            F.coeff k * ((k : MvPowerSeries σ A) * y ^ (k - 1)) := by
        cases hdeg : F.natDegree with
        | zero =>
          simp [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (show F.natDegree < 1 by omega)]
        | succ d =>
          have htop : F.derivative.coeff (d + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (Polynomial.natDegree_derivative_le F) (by omega))
          rw [Finset.sum_range_succ, htop, zero_mul, add_zero,
            Finset.sum_range_succ' (f := fun k => F.coeff k * ((k : MvPowerSeries σ A) * y ^ (k - 1))),
            Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.coeff_derivative, Nat.add_sub_cancel]
          push_cast; ring
      exact h0
    rw [hder, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, map_sum, map_mul, map_natCast, map_pow]
    congr 1
    have hterm : ∀ i ∈ Finset.range k,
        constantCoeff (y ^ i * z ^ (k - 1 - i)) = constantCoeff y ^ (k - 1) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      rw [map_mul, map_pow, map_pow, ← hcc, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Uniqueness of simple roots in `A⟦σ⟧`** over any commutative ring `A`:
if `F(y) = F(z) = 0`, `constantCoeff y = constantCoeff z`, and `F'(y)` has unit constant term,
then `y = z`. -/
theorem root_mvPowerSeries_unique_ring {F : Polynomial (MvPowerSeries σ A)}
    {y z : MvPowerSeries σ A} (hy : F.eval y = 0) (hz : F.eval z = 0)
    (hcc : constantCoeff y = constantCoeff z)
    (hd : IsUnit (constantCoeff (F.derivative.eval y))) : y = z := by
  obtain ⟨Q, hQ, hQcc⟩ := geom_sum₂_mul_eval_sub_ring F y z
  have hQ0 : Q * (y - z) = 0 := by rw [← hQ, hy, hz, sub_self]
  have hQu : IsUnit Q := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hQcc hcc]
    exact hd
  exact sub_eq_zero.mp (hQu.mul_right_eq_zero.mp hQ0)

/-- **Existence of simple roots in `A⟦σ⟧` (unrescaled Hensel/Newton iteration over any
commutative ring `A`)**: if `F(y₀) ≡ 0 (mod ord 1)` and `F'(y₀)` has unit constant term in `A`,
then `F` has a root `y ∈ A⟦σ⟧` with `constantCoeff y = y₀` (zero denominators, `M = 1`). -/
theorem exists_root_mvPowerSeries_ring {F : Polynomial (MvPowerSeries σ A)} {y₀ : A}
    (h0 : constantCoeff (F.eval (C y₀)) = 0)
    (hd : IsUnit (constantCoeff (F.derivative.eval (C y₀)))) :
    ∃ y : MvPowerSeries σ A, F.eval y = 0 ∧ constantCoeff y = y₀ := by
  obtain ⟨u, hu⟩ := hd
  let uinv : A := (u⁻¹ : Aˣ)
  set H : Polynomial (MvPowerSeries σ A) := Polynomial.C (C uinv) * Polynomial.taylor (C y₀) F
  have hH0 : constantCoeff (H.eval 0) = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval, zero_add, map_mul, h0,
      mul_zero]
  have hH1 : constantCoeff (H.derivative.eval 0) = 1 := by
    have hder : H.derivative = Polynomial.C (C uinv) * (Polynomial.taylor (C y₀) F).derivative := by
      simp [H]
    rw [hder, Polynomial.eval_mul, Polynomial.eval_C, map_mul, constantCoeff_C]
    have ht : (Polynomial.taylor (C y₀) F).derivative.eval 0 = F.derivative.eval (C y₀) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
        Nat.cast_zero, zero_add, mul_one, Polynomial.taylor_coeff_one]
    rw [ht, ← hu]
    exact u.inv_mul
  let seq : ℕ → MvPowerSeries σ A := Nat.rec 0 fun _ prev => prev - H.eval prev
  have hseq0 : ∀ m : ℕ, constantCoeff (seq m) = 0 := by
    intro m
    induction m with
    | zero => exact map_zero _
    | succ m ih =>
      change constantCoeff (seq m - H.eval (seq m)) = 0
      have hHu : constantCoeff (H.eval (seq m)) = 0 := by
        rw [constantCoeff_eval_ring, ih, ← map_zero (f := constantCoeff),
          ← constantCoeff_eval_ring]
        exact hH0
      rw [map_sub, ih, hHu, sub_self]
  have hstep : ∀ m : ℕ, (m : ℕ∞) ≤ (H.eval (seq m)).order := by
    intro m
    induction m with
    | zero => exact bot_le
    | succ m ih =>
      change ((m + 1 : ℕ) : ℕ∞) ≤ (H.eval (seq m - H.eval (seq m))).order
      obtain ⟨Q, hQ, hQcc⟩ := geom_sum₂_mul_eval_sub_ring H (seq m - H.eval (seq m)) (seq m)
      have hcc_eq : constantCoeff (seq m - H.eval (seq m)) = constantCoeff (seq m) :=
        (hseq0 (m + 1)).trans (hseq0 m).symm
      have heq : H.eval (seq m - H.eval (seq m)) = (1 - Q) * H.eval (seq m) := by
        have h1 : H.eval (seq m - H.eval (seq m)) - H.eval (seq m) = -(Q * H.eval (seq m)) := by
          rw [hQ]; ring
        linear_combination h1
      rw [heq]
      have hQ1 : constantCoeff Q = 1 := by
        rw [hQcc hcc_eq, constantCoeff_eval_ring, hseq0 (m + 1),
          ← map_zero (f := constantCoeff), ← constantCoeff_eval_ring]
        exact hH1
      have h1Q : 1 ≤ (1 - Q).order := by
        rw [one_le_order_iff_constCoeff_eq_zero, map_sub, map_one, hQ1, sub_self]
      calc ((m + 1 : ℕ) : ℕ∞) = 1 + (m : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
        _ ≤ (1 - Q).order + (H.eval (seq m)).order := add_le_add h1Q ih
        _ ≤ _ := le_order_mul
  have hstab : ∀ m d : ℕ, (m : ℕ∞) ≤ (seq (m + d) - seq m).order := by
    intro m d
    induction d with
    | zero => rw [add_zero, sub_self, order_zero]; exact le_top
    | succ d ih =>
      have hdiff : seq (m + (d + 1)) - seq m = (seq (m + d) - seq m) - H.eval (seq (m + d)) := by
        change (seq (m + d) - H.eval (seq (m + d))) - seq m = _
        ring
      rw [hdiff]
      apply nat_le_order
      intro e he
      rw [map_sub, coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) ih),
        coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_lt_of_le he (Nat.le_add_right m d))
          (hstep (m + d))), sub_self]
  let w : MvPowerSeries σ A := fun d => coeff d (seq (d.degree + 1))
  have hw_ord : ∀ m : ℕ, (m : ℕ∞) ≤ (w - seq m).order := by
    intro m
    apply nat_le_order
    intro e he
    rw [map_sub]
    change coeff e (seq (e.degree + 1)) - coeff e (seq m) = 0
    rcases le_total m (e.degree + 1) with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have h0 : coeff e (seq (m + d) - seq m) = 0 :=
        coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) (hstab m d))
      rw [hd]
      rwa [map_sub] at h0
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have h0 : coeff e (seq (e.degree + 1 + d) - seq (e.degree + 1)) = 0 :=
        coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self e.degree)
          (hstab (e.degree + 1) d))
      rw [hd, ← neg_eq_zero, neg_sub]
      rwa [map_sub] at h0
  have hw0 : constantCoeff w = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (seq ((0 : σ →₀ ℕ).degree + 1)) = 0
    rw [coeff_zero_eq_constantCoeff_apply]
    exact hseq0 ((0 : σ →₀ ℕ).degree + 1)
  have hHw : H.eval w = 0 := by
    ext d
    rw [map_zero]
    obtain ⟨Q, hQ, -⟩ := geom_sum₂_mul_eval_sub_ring H w (seq (d.degree + 1))
    have hord : ((d.degree + 1 : ℕ) : ℕ∞) ≤ (H.eval w - H.eval (seq (d.degree + 1))).order := by
      rw [hQ]
      calc ((d.degree + 1 : ℕ) : ℕ∞) = 0 + (d.degree + 1 : ℕ) := (zero_add _).symm
        _ ≤ Q.order + (w - seq (d.degree + 1)).order := add_le_add bot_le (hw_ord (d.degree + 1))
        _ ≤ _ := le_order_mul
    have h1 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d.degree) hord)
    have h2 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d.degree)
      (hstep (d.degree + 1)))
    rw [map_sub, h2, sub_zero] at h1
    exact h1
  refine ⟨C y₀ + w, ?_, ?_⟩
  · have h1 : C uinv * F.eval (C y₀ + w) = 0 := by
      have := hHw
      rwa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval, add_comm] at this
    have hu_unit : IsUnit (C uinv : MvPowerSeries σ A) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_C]
      exact u⁻¹.isUnit
    exact hu_unit.mul_right_eq_zero.mp h1
  · rw [map_add, constantCoeff_C, hw0, add_zero]

end SimpleRootRing

section StandardEtaleRing
variable {A : Type*} [CommRing A] {n : ℕ}
variable {B : Type*} [CommRing B] [Algebra A B]
  [Algebra (MvPolynomial (Fin n) A) B] [IsScalarTower A (MvPolynomial (Fin n) A) B]

/-- Base Taylor map `A[X₁,…,Xₙ] →ₐ[A] A⟦X₁,…,Xₙ⟧` centred at `ev : B →ₐ[A] A`. -/
def standardEtaleBaseMapRing (ev : B →ₐ[A] A) :
    MvPolynomial (Fin n) A →ₐ[A] MvPowerSeries (Fin n) A :=
  MvPolynomial.aeval fun i =>
    C (ev (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i))) + MvPowerSeries.X i

omit [IsScalarTower A (MvPolynomial (Fin n) A) B] in
theorem standardEtaleBaseMapRing_X (ev : B →ₐ[A] A) (i : Fin n) :
    standardEtaleBaseMapRing ev (MvPolynomial.X i) =
      C (ev (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i))) + MvPowerSeries.X i :=
  MvPolynomial.aeval_X _ i

theorem standardEtaleBaseMapRing_constantCoeff (ev : B →ₐ[A] A) (p : MvPolynomial (Fin n) A) :
    constantCoeff (standardEtaleBaseMapRing ev p) =
      ev (algebraMap (MvPolynomial (Fin n) A) B p) := by
  let ccAlg : MvPowerSeries (Fin n) A →ₐ[A] A :=
    { toRingHom := constantCoeff, commutes' := fun c => constantCoeff_C c }
  let lhs : MvPolynomial (Fin n) A →ₐ[A] A := ccAlg.comp (standardEtaleBaseMapRing ev)
  let rhs : MvPolynomial (Fin n) A →ₐ[A] A :=
    ev.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) B)
  have h : lhs = rhs := by
    apply MvPolynomial.algHom_ext; intro i
    change constantCoeff (standardEtaleBaseMapRing ev (MvPolynomial.X i)) = _
    rw [standardEtaleBaseMapRing_X, map_add, constantCoeff_C, constantCoeff_X, add_zero]
    rfl
  exact AlgHom.congr_fun h p

/-- **Unrescaled Taylor expansion on a standard étale `A[X₁,…,Xₙ]`-algebra `B`** centred at
`ev : B →ₐ[A] A`, with zero denominators (`M = 1`). -/
def standardEtaleTaylorRingBundle
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) B)
    (ev : B →ₐ[A] A) :
    { τ : B →ₐ[A] MvPowerSeries (Fin n) A //
      (∀ p : MvPolynomial (Fin n) A,
        τ (algebraMap (MvPolynomial (Fin n) A) B p) = standardEtaleBaseMapRing ev p) ∧
      constantCoeff (τ P.x) = ev P.x } := by
  let base := standardEtaleBaseMapRing (n := n) ev
  let F : Polynomial (MvPowerSeries (Fin n) A) := P.f.map base.toRingHom
  let y₀ : A := ev P.x
  have hcomp : constantCoeff.comp base.toRingHom =
      ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) A) B) :=
    RingHom.ext fun p => standardEtaleBaseMapRing_constantCoeff (n := n) ev p
  have h0 : constantCoeff (F.eval (C y₀)) = 0 := by
    rw [constantCoeff_eval_ring, constantCoeff_C, Polynomial.map_map, Polynomial.eval_map, hcomp]
    change Polynomial.eval₂ (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) A) B))
      (ev.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1
    rw [Polynomial.aeval_def] at hf
    rw [hf, map_zero]
  have hd : IsUnit (constantCoeff (F.derivative.eval (C y₀))) := by
    rw [Polynomial.derivative_map, constantCoeff_eval_ring, constantCoeff_C, Polynomial.map_map,
      Polynomial.eval_map, hcomp]
    change IsUnit (Polynomial.eval₂ (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) A) B))
      (ev.toRingHom P.x) P.f.derivative)
    rw [← Polynomial.hom_eval₂]
    have hu := P.hasMap.isUnit_derivative_f.map ev
    rw [Polynomial.aeval_def] at hu
    exact hu
  let y := (exists_root_mvPowerSeries_ring h0 hd).choose
  have hy : F.eval y = 0 ∧ constantCoeff y = y₀ := (exists_root_mvPowerSeries_ring h0 hd).choose_spec
  letI : Algebra (MvPolynomial (Fin n) A) (MvPowerSeries (Fin n) A) := base.toRingHom.toAlgebra
  have hhas : P.HasMap y := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hy.1
    · rw [MvPowerSeries.isUnit_iff_constantCoeff, Polynomial.aeval_def, ← Polynomial.eval_map,
        constantCoeff_eval_ring, hy.2, Polynomial.map_map, Polynomial.eval_map]
      change IsUnit (Polynomial.eval₂ (constantCoeff.comp base.toRingHom) (ev.toRingHom P.x) P.g)
      rw [hcomp, ← Polynomial.hom_eval₂]
      have hu := P.hasMap.2.map ev
      rw [Polynomial.aeval_def] at hu
      exact hu
  let τR : B →ₐ[MvPolynomial (Fin n) A] MvPowerSeries (Fin n) A :=
    (P.lift y hhas).comp P.equivRing.toAlgHom
  refine ⟨
    { toRingHom := τR.toRingHom
      commutes' := fun c => by
        change τR (algebraMap A B c) = C c
        rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) B c, τR.commutes]
        exact MvPolynomial.aeval_C _ c },
    fun p => τR.commutes p, ?_⟩
  change constantCoeff ((P.lift y hhas) (P.equivRing P.x)) = y₀
  rw [P.equivRing_x, P.lift_X]
  exact hy.2

/-- **Unrescaled Taylor map** on a standard étale `A[X₁,…,Xₙ]`-algebra `B` centred at `ev`. -/
def standardEtaleTaylorRing
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) B)
    (ev : B →ₐ[A] A) : B →ₐ[A] MvPowerSeries (Fin n) A :=
  (standardEtaleTaylorRingBundle P ev).1

theorem standardEtaleTaylorRing_algebraMap
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) B)
    (ev : B →ₐ[A] A) (p : MvPolynomial (Fin n) A) :
    standardEtaleTaylorRing P ev (algebraMap (MvPolynomial (Fin n) A) B p) =
      standardEtaleBaseMapRing ev p :=
  (standardEtaleTaylorRingBundle P ev).2.1 p

theorem standardEtaleTaylorRing_X
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) B)
    (ev : B →ₐ[A] A) (i : Fin n) :
    standardEtaleTaylorRing P ev (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i)) =
      C (ev (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i))) + MvPowerSeries.X i := by
  rw [standardEtaleTaylorRing_algebraMap, standardEtaleBaseMapRing_X]

theorem standardEtaleTaylorRing_x_constantCoeff
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) B) (ev : B →ₐ[A] A) :
    constantCoeff (standardEtaleTaylorRing P ev P.x) = ev P.x :=
  (standardEtaleTaylorRingBundle P ev).2.2

/-- **Constant term of `standardEtaleTaylorRing` is `ev`.** -/
theorem standardEtaleTaylorRing_constantCoeff
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) B) (ev : B →ₐ[A] A) (b : B) :
    constantCoeff (standardEtaleTaylorRing P ev b) = ev b := by
  let : Algebra (MvPolynomial (Fin n) A) A :=
    (ev.toRingHom.comp (algebraMap (MvPolynomial (Fin n) A) B)).toAlgebra
  let φ₁ : B →ₐ[MvPolynomial (Fin n) A] A :=
    { toRingHom := constantCoeff.comp (standardEtaleTaylorRing P ev).toRingHom
      commutes' := fun p => by
        change constantCoeff (standardEtaleTaylorRing P ev (algebraMap _ _ p)) = _
        rw [standardEtaleTaylorRing_algebraMap, standardEtaleBaseMapRing_constantCoeff]
        rfl }
  let φ₂ : B →ₐ[MvPolynomial (Fin n) A] A :=
    { toRingHom := ev.toRingHom
      commutes' := fun _ => rfl }
  have h : φ₁ = φ₂ := P.hom_ext (standardEtaleTaylorRing_x_constantCoeff P ev)
  exact AlgHom.congr_fun h b

/-- **Uniqueness of `A`-algebra homomorphisms from a standard étale `A[X₁,…,Xₙ]`-algebra into
`A⟦σ⟧`**: two homomorphisms agreeing on `A[X₁,…,Xₙ]` and having the same constant term at `P.x`
are equal. -/
theorem standardEtale_hom_unique_ring
    (P : StandardEtalePresentation (MvPolynomial (Fin n) A) B)
    {σ : Type*} (φ₁ φ₂ : B →ₐ[A] MvPowerSeries σ A)
    (hpoly : ∀ i : Fin n, φ₁ (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i)) =
      φ₂ (algebraMap (MvPolynomial (Fin n) A) B (MvPolynomial.X i)))
    (hcc : constantCoeff (φ₁ P.x) = constantCoeff (φ₂ P.x)) : φ₁ = φ₂ := by
  have hbase : ∀ p : MvPolynomial (Fin n) A,
      φ₁ (algebraMap (MvPolynomial (Fin n) A) B p) =
        φ₂ (algebraMap (MvPolynomial (Fin n) A) B p) := by
    have h1 : φ₁.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) B) =
        φ₂.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) B) :=
      MvPolynomial.algHom_ext hpoly
    exact AlgHom.congr_fun h1
  let base : MvPolynomial (Fin n) A →+* MvPowerSeries σ A :=
    φ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) A) B)
  let : Algebra (MvPolynomial (Fin n) A) (MvPowerSeries σ A) := base.toAlgebra
  let ψ₁ : B →ₐ[MvPolynomial (Fin n) A] MvPowerSeries σ A :=
    { toRingHom := φ₁.toRingHom, commutes' := fun _ => rfl }
  let ψ₂ : B →ₐ[MvPolynomial (Fin n) A] MvPowerSeries σ A :=
    { toRingHom := φ₂.toRingHom, commutes' := fun p => (hbase p).symm }
  have heval : ∀ (ψ : B →ₐ[MvPolynomial (Fin n) A] MvPowerSeries σ A),
      (P.f.map base).eval (ψ P.x) = 0 := fun ψ => by
    rw [Polynomial.eval_map]
    have hcomm : ψ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) A) B) = base :=
      RingHom.ext fun p => ψ.commutes p
    rw [← hcomm]
    change Polynomial.eval₂ (ψ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) A) B))
      (ψ.toRingHom P.x) P.f = 0
    rw [← Polynomial.hom_eval₂]
    have hf := P.hasMap.1
    rw [Polynomial.aeval_def] at hf
    rw [hf, map_zero]
  have hd : IsUnit (constantCoeff ((P.f.map base).derivative.eval (ψ₁ P.x))) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (constantCoeff (Polynomial.eval₂
      (ψ₁.toRingHom.comp (algebraMap (MvPolynomial (Fin n) A) B)) (ψ₁.toRingHom P.x)
        P.f.derivative))
    rw [← Polynomial.hom_eval₂]
    have hu := (P.hasMap.isUnit_derivative_f.map ψ₁).map constantCoeff
    rw [Polynomial.aeval_def] at hu
    exact hu
  have hx : ψ₁ P.x = ψ₂ P.x :=
    root_mvPowerSeries_unique_ring (heval ψ₁) (heval ψ₂) hcc hd
  have hψ : ψ₁ = ψ₂ := P.hom_ext hx
  exact AlgHom.ext fun b => AlgHom.congr_fun hψ b

end StandardEtaleRing

section SmoothLocalUnrescaled
open IsLocalRing

/-- **Unrescaled Taylor chart at a smooth local section over a local ring `A`** (e.g. `𝒪_v`):
if `S` is a finitely presented `A`-algebra, `ε : S →ₐ[A] A` is a section, and `S` is smooth over
`A` at the closed point `p = ε⁻¹(𝔪_A)`, then there exist `f ∈ S` with `IsUnit (ε f)`, a relative
dimension `n : ℕ`, a standard étale `A[X₁,…,Xₙ]`-structure on `Localization.Away f`, and an
**unrescaled** (`M = 1`, zero denominators) Taylor homomorphism
`τ : Localization.Away f →ₐ[A] MvPowerSeries (Fin n) A` with `constantCoeff ∘ τ = ε_loc` and
centred coordinates `τ (t_i) = X i` where `t_i = X_i - ε(X_i)`. -/
theorem smoothAt_exists_unrescaledTaylor {A S : Type*} [CommRing A] [IsLocalRing A]
    [CommRing S] [Algebra A S] [Algebra.FinitePresentation A S]
    (ε : S →ₐ[A] A)
    [Algebra.IsSmoothAt A (Ideal.comap ε.toRingHom (maximalIdeal A))] :
    ∃ (f : S) (_ : IsUnit (ε f)) (n : ℕ)
      (_ : Algebra (MvPolynomial (Fin n) A) (Localization.Away f))
      (_ : IsScalarTower A (MvPolynomial (Fin n) A) (Localization.Away f))
      (_ : StandardEtalePresentation (MvPolynomial (Fin n) A) (Localization.Away f))
      (ε_loc : Localization.Away f →ₐ[A] A)
      (τ : Localization.Away f →ₐ[A] MvPowerSeries (Fin n) A),
      (∀ s : S, ε_loc (algebraMap S (Localization.Away f) s) = ε s) ∧
      (∀ r : Localization.Away f, constantCoeff (τ r) = ε_loc r) ∧
      (∀ i : Fin n,
        τ (algebraMap (MvPolynomial (Fin n) A) (Localization.Away f) (MvPolynomial.X i) -
          algebraMap A (Localization.Away f)
            (ε_loc (algebraMap (MvPolynomial (Fin n) A) (Localization.Away f) (MvPolynomial.X i)))) =
          MvPowerSeries.X i) := by
  set p : Ideal S := Ideal.comap ε.toRingHom (maximalIdeal A)
  have : p.IsPrime := Ideal.IsPrime.comap ε.toRingHom
  obtain ⟨f, hfp, n, instAlg, htower, het⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (S := S) (p := p)
  have hf : IsUnit (ε f) := by
    by_contra hnu
    exact hfp ((mem_maximalIdeal (ε f)).mpr hnu)
  obtain ⟨⟨P⟩⟩ := het
  let ε_loc : Localization.Away f →ₐ[A] A :=
    { toRingHom := IsLocalization.Away.lift f (g := ε.toRingHom) hf
      commutes' := fun a => by
        change IsLocalization.Away.lift f (g := ε.toRingHom) hf
          (algebraMap S (Localization.Away f) (algebraMap A S a)) = a
        rw [IsLocalization.Away.lift_eq f hf, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ε.commutes]; rfl }
  have hε_loc : ∀ s : S, ε_loc (algebraMap S (Localization.Away f) s) = ε s := fun s =>
    IsLocalization.Away.lift_eq f hf s
  let τ : Localization.Away f →ₐ[A] MvPowerSeries (Fin n) A :=
    standardEtaleTaylorRing P ε_loc
  refine ⟨f, hf, n, instAlg, htower, P, ε_loc, τ, hε_loc,
    standardEtaleTaylorRing_constantCoeff P ε_loc, fun i => ?_⟩
  rw [map_sub, standardEtaleTaylorRing_X P ε_loc i, AlgHom.commutes,
    ← MvPowerSeries.c_eq_algebraMap, add_sub_cancel_left]

end SmoothLocalUnrescaled

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
