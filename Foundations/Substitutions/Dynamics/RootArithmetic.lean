import Foundations.Substitutions.Dynamics.PisotIrreducible
import Foundations.Substitutions.Dynamics.NonunitConjugateProducts

/-! # Layer 0: root arithmetic and matrix algebras

Pure polynomial and matrix statements, with no substitution, no `SplitData` and no Pisot
hypothesis unless the statement is about Pisot polynomials.

* `nonunit_root_product_exclusion`: for a monic irreducible `q : ℤ[X]` with `|q(0)| > 1`, no
  product of `k ≥ 2` complex roots is a root (norms of conjugates in the splitting field).
* `perron_zpow_irrational`: every nonzero integer power of a real Perron root of an irreducible
  `q` of degree `≥ 2` (all other roots strictly smaller) is irrational; `plucker_exponent_pin`
  is its exponent corollary, for every integer `m`.
* `general_root_gap`: `|q(0)| ≤ ‖β‖ ‖λ‖ ∏_{z ∈ Out, z ≠ λ} ‖z‖` for every monic separable `q`,
  with `root_gap_pisot` and `root_gap_salem`.
* `cyclic_span_eq_top`, `centralizer_eq_aeval`: an irreducible matrix is cyclic and its
  centralizer is `K[T]`, over any field.
* `full_matrix_algebra_two_by_two`, `full_matrix_algebra_of_rank_one`,
  `full_matrix_algebra_of_irreducible` (Jacobson density).
* `isPisotPoly_pow_of_pisot`: powers of any integer matrix with Pisot characteristic polynomial
  are Pisot (spectral mapping and generalized eigenspaces; no irreducibility).
-/

open Polynomial

namespace PisotSpec.RootArithmetic

/-! ## Products of roots, Perron powers, root gaps -/

theorem isRoot_map_iff (q : ℤ[X]) (z : ℂ) : (q.map (Int.castRingHom ℂ)).IsRoot z ↔ aeval z q = 0 := by
  rw [IsRoot, eval_map, aeval_def, algebraMap_int_eq]

theorem irreducible_map_rat {q : ℤ[X]} (monic : q.Monic) (irr : Irreducible q) :
    Irreducible (q.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic.isPrimitive).1 irr

theorem aeval_map_rat (q : ℤ[X]) (z : ℂ) : aeval z (q.map (Int.castRingHom ℚ)) = aeval z q := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

/-- **No product of `k ≥ 2` complex roots is a root** of a monic irreducible integer polynomial
with `|q(0)| > 1`. -/
theorem nonunit_root_product_exclusion {q : ℤ[X]} (monic : q.Monic) (irr : Irreducible q)
    (nonunit : 1 < |(q.coeff 0 : ℝ)|) {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℂ)
    (hx : ∀ i, (q.map (Int.castRingHom ℂ)).IsRoot (x i)) {y : ℂ}
    (hy : (q.map (Int.castRingHom ℂ)).IsRoot y) : ∏ i, x i ≠ y := by
  classical
  set Q := q.map (Int.castRingHom ℚ) with hQ
  have irrQ : Irreducible Q := irreducible_map_rat monic irr
  let L := IntermediateField.adjoin ℚ (Q.rootSet ℂ)
  have : Q.IsSplittingField ℚ L :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : Normal ℚ L := Normal.of_isSplittingField Q
  have : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L Q
  have mem (z : ℂ) (hz : (q.map (Int.castRingHom ℂ)).IsRoot z) : z ∈ L := by
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨irrQ.ne_zero, ?_⟩
    rw [hQ, aeval_map_rat]
    exact (isRoot_map_iff q z).mp hz
  have lift (z : ℂ) (hz : (q.map (Int.castRingHom ℂ)).IsRoot z) :
      aeval (⟨z, mem z hz⟩ : L) q = 0 := by
    apply (algebraMap L ℂ).injective
    rw [map_zero, ← aeval_algebraMap_apply]
    exact (isRoot_map_iff q z).mp hz
  intro hprod
  have nonunitQ : 1 < |(q.coeff 0 : ℚ)| := by
    have : ((|(q.coeff 0 : ℚ)| : ℚ) : ℝ) = |(q.coeff 0 : ℝ)| := by push_cast; rfl
    exact_mod_cast (this ▸ nonunit)
  apply Foundations.Substitutions.Dynamics.NonunitConjugateProducts.integer_polynomial_higher_root_product_ne
    q monic irrQ nonunitQ (⟨y, mem y hy⟩ : L) (lift y hy)
    (List.ofFn fun i => (⟨x i, mem (x i) (hx i)⟩ : L)) (by simpa using hk)
  · intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact lift (x i) (hx i)
  · apply (algebraMap L ℂ).injective
    rw [List.prod_ofFn, map_prod]
    exact hprod

theorem coeff_zero_ne_zero_of_irreducible {q : ℤ[X]} (irr : Irreducible q) (hdeg : 2 ≤ q.natDegree) :
    q.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr h0
  rcases irr.isUnit_or_isUnit hr with hX | hU
  · exact not_isUnit_X hX
  · have hr0 : r.natDegree = 0 := natDegree_eq_zero_of_isUnit hU
    have : q.natDegree = 1 := by
      rw [hr, natDegree_mul X_ne_zero hU.ne_zero, natDegree_X, hr0]
    omega

/-- **Powers of a Perron root of degree `≥ 2` are irrational**, for every nonzero integer exponent. -/
theorem perron_zpow_irrational {q : ℤ[X]} (monic : q.Monic) (irr : Irreducible q)
    (hdeg : 2 ≤ q.natDegree) {β : ℝ} (root : (q.map (Int.castRingHom ℂ)).IsRoot (β : ℂ))
    (perron : ∀ z : ℂ, (q.map (Int.castRingHom ℂ)).IsRoot z → z ≠ β → ‖z‖ < |β|) :
    ∀ e : ℤ, e ≠ 0 → ∀ r : ℚ, β ^ e ≠ (r : ℝ) := by
  classical
  set Q := q.map (Int.castRingHom ℚ) with hQ
  have irrQ : Irreducible Q := irreducible_map_rat monic irr
  have rootβ : aeval (β : ℂ) Q = 0 := by rw [hQ, aeval_map_rat]; exact (isRoot_map_iff q _).mp root
  have hmin : Q = minpoly ℚ (β : ℂ) := minpoly.eq_of_irreducible_of_monic irrQ rootβ (monic.map _)
  have degQ : Q.natDegree = q.natDegree := monic.natDegree_map _
  have β0 : β ≠ 0 := by
    rintro rfl
    have : Q = X := by rw [hmin]; simp
    rw [this, natDegree_X] at degQ
    omega
  -- reduce to positive exponents
  have pos : ∀ m : ℕ, 1 ≤ m → ∀ s : ℚ, β ^ m ≠ (s : ℝ) := by
    intro m hm s hs
    have hdvd : Q ∣ X^m - C s := by
      rw [hmin]
      apply minpoly.dvd
      simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast]
      rw [sub_eq_zero]
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hs
    have qne : q.map (Int.castRingHom ℂ) ≠ 0 := (monic.map _).ne_zero
    have sepC : (q.map (Int.castRingHom ℂ)).Separable := by
      have h := irrQ.separable.map (f := algebraMap ℚ ℂ)
      rwa [hQ, Polynomial.map_map, ← algebraMap_int_eq, ← IsScalarTower.algebraMap_eq] at h
    have card : 1 < (q.map (Int.castRingHom ℂ)).roots.toFinset.card := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots sepC),
        IsAlgClosed.card_roots_eq_natDegree, monic.natDegree_map]
      omega
    obtain ⟨z, hz, hzβ⟩ := Finset.exists_mem_ne card (β : ℂ)
    have hzr : (q.map (Int.castRingHom ℂ)).IsRoot z := (mem_roots qne).mp (Multiset.mem_toFinset.mp hz)
    have hzq : aeval z Q = 0 := by rw [hQ, aeval_map_rat]; exact (isRoot_map_iff q z).mp hzr
    have hzm : z ^ m = (s : ℂ) := by
      obtain ⟨t, ht⟩ := hdvd
      have h := congrArg (aeval z) ht
      rw [map_mul, hzq, zero_mul] at h
      simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast] at h
      exact sub_eq_zero.mp h
    have e : ‖z‖ ^ m = |β| ^ m := by
      rw [← norm_pow, hzm, Complex.norm_ratCast, ← hs, abs_pow]
    have hlt := perron z hzr hzβ
    have : ‖z‖ ^ m < |β| ^ m := pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)
    linarith
  intro e he r hr
  rcases lt_or_gt_of_ne he with hn | hp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -e := ⟨(-e).toNat, Int.toNat_of_nonneg (by omega)⟩
    have r0 : (r : ℝ) ≠ 0 := by rw [← hr]; exact zpow_ne_zero _ β0
    apply pos m (by omega) r⁻¹
    rw [show e = -(m : ℤ) by omega, zpow_neg, zpow_natCast] at hr
    push_cast
    rw [← hr, inv_inv]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = e := ⟨e.toNat, Int.toNat_of_nonneg hp.le⟩
    apply pos m (by omega) r
    rw [← hm, zpow_natCast] at hr
    exact hr

/-- **Plücker exponent pinning**, for every integer exponent `m` and every Perron `q` of degree
`d ≥ 2`: `(-1)^d q(0) β^{(d-2)-m} ∈ ℤ` forces `m = d - 2` and the integer to be `(-1)^d q(0)`. -/
theorem plucker_exponent_pin {q : ℤ[X]} (monic : q.Monic) (irr : Irreducible q)
    (hdeg : 2 ≤ q.natDegree) {β : ℝ} (root : (q.map (Int.castRingHom ℂ)).IsRoot (β : ℂ))
    (perron : ∀ z : ℂ, (q.map (Int.castRingHom ℂ)).IsRoot z → z ≠ β → ‖z‖ < |β|) {m z : ℤ}
    (hz : ((-1 : ℝ)^q.natDegree * (q.coeff 0 : ℝ)) * β ^ (((q.natDegree : ℤ) - 2) - m) = (z : ℝ)) :
    m = (q.natDegree : ℤ) - 2 ∧ z = (-1)^q.natDegree * q.coeff 0 := by
  have h0 := coeff_zero_ne_zero_of_irreducible irr hdeg
  have c0 : ((-1 : ℝ)^q.natDegree * (q.coeff 0 : ℝ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast h0)
  by_cases he : ((q.natDegree : ℤ) - 2) - m = 0
  · refine ⟨by omega, ?_⟩
    rw [he, zpow_zero, mul_one] at hz
    exact_mod_cast hz.symm
  · exfalso
    apply perron_zpow_irrational monic irr hdeg root perron _ he ((z : ℚ) / ((-1)^q.natDegree * q.coeff 0))
    push_cast
    rw [← hz]
    field_simp

/-! ## Root gaps -/

theorem abs_coeff_zero_eq_prod {q : ℤ[X]} (monic : q.Monic) (sep : (q.map (Int.castRingHom ℂ)).Separable) :
    |(q.coeff 0 : ℝ)| = ∏ z ∈ (q.map (Int.castRingHom ℂ)).roots.toFinset, ‖z‖ := by
  classical
  set p := q.map (Int.castRingHom ℂ) with hp
  have c := (IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic (monic.map _)
  have e : p.roots.prod = ∏ z ∈ p.roots.toFinset, z := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots sep),
      Multiset.map_id']
  rw [hp, coeff_map, eq_intCast, e] at c
  have n := congrArg norm c
  rw [Complex.norm_intCast, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod] at n
  exact n

/-- The exact factorization `|q(0)| = |β| ‖λ‖ ∏_{z ≠ β, λ} ‖z‖`. -/
theorem abs_coeff_zero_eq_two {q : ℤ[X]} (monic : q.Monic) (sep : (q.map (Int.castRingHom ℂ)).Separable)
    {β l : ℂ} (hβ : β ∈ (q.map (Int.castRingHom ℂ)).roots) (hl : l ∈ (q.map (Int.castRingHom ℂ)).roots)
    (ne : l ≠ β) :
    |(q.coeff 0 : ℝ)| = ‖β‖ * ‖l‖ * ∏ z ∈ (((q.map (Int.castRingHom ℂ)).roots.toFinset.erase β).erase l), ‖z‖ := by
  classical
  rw [abs_coeff_zero_eq_prod monic sep, ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.mpr hβ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ne, Multiset.mem_toFinset.mpr hl⟩), mul_assoc]

/-- **The general root gap.** For a monic separable `q` with roots `β ≠ λ`, with
`Out = {z ≠ β : 1 ≤ ‖z‖}`: `|q(0)| ≤ ‖β‖ ‖λ‖ ∏_{z ∈ Out, z ≠ λ} ‖z‖`. -/
theorem general_root_gap {q : ℤ[X]} (monic : q.Monic) (sep : (q.map (Int.castRingHom ℂ)).Separable)
    {β l : ℂ} (hβ : β ∈ (q.map (Int.castRingHom ℂ)).roots) (hl : l ∈ (q.map (Int.castRingHom ℂ)).roots)
    (ne : l ≠ β) :
    |(q.coeff 0 : ℝ)| ≤ ‖β‖ * ‖l‖ *
      ∏ z ∈ (((q.map (Int.castRingHom ℂ)).roots.toFinset.filter fun z => z ≠ β ∧ 1 ≤ ‖z‖).erase l), ‖z‖ := by
  classical
  rw [abs_coeff_zero_eq_two monic sep hβ hl ne]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  set Z := (q.map (Int.castRingHom ℂ)).roots.toFinset
  set O := (Z.filter fun z => z ≠ β ∧ 1 ≤ ‖z‖).erase l
  have sub : O ⊆ (Z.erase β).erase l := by
    intro z hz
    obtain ⟨hzl, hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzZ, hzβ, -⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨hzl, Finset.mem_erase.mpr ⟨hzβ, hzZ⟩⟩
  rw [← Finset.prod_sdiff sub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun z hz => ?_)
  obtain ⟨hz, hzO⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hzl, hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzβ, hzZ⟩ := Finset.mem_erase.mp hz
  by_contra h
  exact hzO (Finset.mem_erase.mpr ⟨hzl, Finset.mem_filter.mpr ⟨hzZ, hzβ, (not_le.mp h).le⟩⟩)

/-- **The Pisot root gap**: no root besides `β` outside the unit disc, and `|q(0)| > 1` or
`deg q ≥ 3`, give `1 < |β| ‖λ‖`. -/
theorem root_gap_pisot {q : ℤ[X]} (monic : q.Monic) (sep : (q.map (Int.castRingHom ℂ)).Separable)
    (h0 : q.coeff 0 ≠ 0) {β : ℝ} (hβ : (β : ℂ) ∈ (q.map (Int.castRingHom ℂ)).roots) {l : ℂ}
    (hl : l ∈ (q.map (Int.castRingHom ℂ)).roots) (ne : l ≠ β)
    (pisot : ∀ z ∈ (q.map (Int.castRingHom ℂ)).roots, z ≠ β → ‖z‖ < 1)
    (h : 1 < |(q.coeff 0 : ℝ)| ∨ 3 ≤ q.natDegree) : 1 < |β| * ‖l‖ := by
  classical
  have nb : ‖(β : ℂ)‖ = |β| := Complex.norm_real β
  rcases h with h | h
  · have g := general_root_gap monic sep hβ hl ne
    have empty : ((q.map (Int.castRingHom ℂ)).roots.toFinset.filter fun z => z ≠ (β : ℂ) ∧ 1 ≤ ‖z‖) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro z hz ⟨hzβ, h1⟩
      exact absurd (pisot z (Multiset.mem_toFinset.mp hz) hzβ) (not_lt.mpr h1)
    rw [empty, Finset.erase_empty, Finset.prod_empty, mul_one, nb] at g
    linarith
  · have e := abs_coeff_zero_eq_two monic sep hβ hl ne
    rw [nb] at e
    set Z := (q.map (Int.castRingHom ℂ)).roots.toFinset
    have cardZ : Z.card = q.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), IsAlgClosed.card_roots_eq_natDegree,
        monic.natDegree_map]
    have hβZ : (β : ℂ) ∈ Z := Multiset.mem_toFinset.mpr hβ
    have c2 : 1 < (Z.erase (β : ℂ)).card := by
      rw [Finset.card_erase_of_mem hβZ, cardZ]; omega
    obtain ⟨w, hw, hwl⟩ := Finset.exists_mem_ne c2 l
    have hwT : w ∈ (Z.erase (β : ℂ)).erase l := Finset.mem_erase.mpr ⟨hwl, hw⟩
    have small (z : ℂ) (hz : z ∈ (Z.erase (β : ℂ)).erase l) : ‖z‖ < 1 := by
      obtain ⟨-, hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzβ, hzZ⟩ := Finset.mem_erase.mp hz
      exact pisot z (Multiset.mem_toFinset.mp hzZ) hzβ
    have P1 : ∏ z ∈ (Z.erase (β : ℂ)).erase l, ‖z‖ < 1 := by
      rw [← Finset.mul_prod_erase _ _ hwT]
      have r := Finset.prod_le_one (s := ((Z.erase (β : ℂ)).erase l).erase w) (f := fun z => ‖z‖)
        (fun _ _ => norm_nonneg _) fun z hz => (small z (Finset.mem_of_mem_erase hz)).le
      calc ‖w‖ * ∏ z ∈ ((Z.erase (β : ℂ)).erase l).erase w, ‖z‖ ≤ ‖w‖ * 1 :=
            mul_le_mul_of_nonneg_left r (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact small w hwT
    have P0 : 0 ≤ ∏ z ∈ (Z.erase (β : ℂ)).erase l, ‖z‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have one : (1 : ℝ) ≤ |(q.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_right hle P0
    exact lt_irrefl (0:ℝ) (by linear_combination one + e + this + P1)

/-- **The Salem root gap**: when every root `z ≠ β` outside the open unit disc lies on the unit
circle, `|q(0)| ≤ |β| ‖λ‖`; and a unit-circle `λ` has `1 < |β| ‖λ‖` once `1 < |β|`. -/
theorem root_gap_salem {q : ℤ[X]} (monic : q.Monic) (sep : (q.map (Int.castRingHom ℂ)).Separable)
    {β : ℝ} (hβ : (β : ℂ) ∈ (q.map (Int.castRingHom ℂ)).roots) {l : ℂ}
    (hl : l ∈ (q.map (Int.castRingHom ℂ)).roots) (ne : l ≠ β)
    (salem : ∀ z ∈ (q.map (Int.castRingHom ℂ)).roots, z ≠ β → 1 ≤ ‖z‖ → ‖z‖ = 1) :
    |(q.coeff 0 : ℝ)| ≤ |β| * ‖l‖ ∧ (1 < |β| → ‖l‖ = 1 → 1 < |β| * ‖l‖) := by
  classical
  refine ⟨?_, fun hb hl1 => by rw [hl1, mul_one]; exact hb⟩
  have g := general_root_gap monic sep hβ hl ne
  rw [Complex.norm_real] at g
  have one : ∏ z ∈ (((q.map (Int.castRingHom ℂ)).roots.toFinset.filter fun z => z ≠ (β : ℂ) ∧ 1 ≤ ‖z‖).erase l),
      ‖z‖ = 1 := by
    refine Finset.prod_eq_one fun z hz => ?_
    obtain ⟨hzZ, hzβ, h1⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)
    exact salem z (Multiset.mem_toFinset.mp hzZ) hzβ h1
  rwa [one, mul_one] at g


section MatrixAlgebra

open Matrix

variable {K : Type*} [Field K] {d : ℕ}

/-- **The Krylov map of an irreducible matrix is onto**: every vector is `g(T) u`. -/
theorem cyclic_aeval_surj (T : Matrix (Fin d) (Fin d) K) (irr : Irreducible T.charpoly)
    {u : Fin d → K} (hu : u ≠ 0) (w : Fin d → K) : ∃ g : K[X], w = aeval T g *ᵥ u := by
  classical
  let φ : degreeLT K d →ₗ[K] (Fin d → K) :=
    { toFun := fun g => aeval T (g : K[X]) *ᵥ u
      map_add' := fun g h => by simp [Matrix.add_mulVec]
      map_smul' := fun c g => by simp [Matrix.smul_mulVec] }
  have degT : T.charpoly.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    by_contra hg0
    have hgne : (g : K[X]) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hgdeg : (g : K[X]).degree < d := mem_degreeLT.1 g.2
    have hndvd : ¬ T.charpoly ∣ (g : K[X]) := by
      intro hdv
      have := Polynomial.natDegree_le_of_dvd hdv hgne
      have h2 : (g : K[X]).natDegree < d := by
        rw [Polynomial.degree_eq_natDegree hgne] at hgdeg; exact_mod_cast hgdeg
      omega
    obtain ⟨a, b, hab⟩ := irr.coprime_iff_not_dvd.2 hndvd
    apply hu
    have e := congrArg (fun g' => (aeval T g') *ᵥ u) hab
    simp only [map_add, map_mul, map_one, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.aeval_self_charpoly, Matrix.mul_zero,
      zero_add] at e
    have hgu : (aeval T (g : K[X])) *ᵥ u = 0 := hg
    rw [hgu, Matrix.mulVec_zero] at e
    exact e.symm
  have top : LinearMap.range φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv K d).finrank_eq]
  obtain ⟨g, hg⟩ := (LinearMap.range_eq_top.mp top) w
  exact ⟨g, hg.symm⟩

theorem aeval_mulVec_mem_span (T : Matrix (Fin d) (Fin d) K) (u : Fin d → K) (g : K[X]) :
    aeval T g *ᵥ u ∈ Submodule.span K (Set.range fun k : ℕ => (T^k) *ᵥ u) := by
  induction g using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, Matrix.add_mulVec]; exact Submodule.add_mem _ hp hr
  | monomial i c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

/-- **Cyclicity**: the `T`-orbit of any nonzero vector spans `K^d` when `T` has irreducible
characteristic polynomial. -/
theorem cyclic_span_eq_top (T : Matrix (Fin d) (Fin d) K) (irr : Irreducible T.charpoly)
    {u : Fin d → K} (hu : u ≠ 0) :
    Submodule.span K (Set.range fun k : ℕ => (T^k) *ᵥ u) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨g, rfl⟩ := cyclic_aeval_surj T irr hu w
  exact aeval_mulVec_mem_span T u g

theorem commute_aeval {T C : Matrix (Fin d) (Fin d) K} (h : T * C = C * T) (g : K[X]) :
    aeval T g * C = C * aeval T g := by
  induction g using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, add_mul, mul_add, hp, hr]
  | monomial i c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
      Matrix.mul_smul, ((Commute.pow_left (show Commute T C from h) i)).eq]

/-- **The centralizer of an irreducible matrix is `K[T]`.** -/
theorem centralizer_eq_aeval (T : Matrix (Fin d) (Fin d) K) (irr : Irreducible T.charpoly)
    {C : Matrix (Fin d) (Fin d) K} (h : T * C = C * T) : ∃ p : K[X], C = aeval T p := by
  classical
  have d0 : 0 < d := by
    have := irr.natDegree_pos
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  let u : Fin d → K := Pi.single ⟨0, d0⟩ 1
  have hu : u ≠ 0 := fun h0 => by simpa [u] using congrFun h0 ⟨0, d0⟩
  obtain ⟨p, hp⟩ := cyclic_aeval_surj T irr hu (C *ᵥ u)
  refine ⟨p, Matrix.toLin'.injective (LinearMap.ext fun w => ?_)⟩
  obtain ⟨g, rfl⟩ := cyclic_aeval_surj T irr hu w
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  rw [← commute_aeval h g, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, mul_comm]

theorem no_eigen_of_irreducible {T : Matrix (Fin d) (Fin d) K} (irr : Irreducible T.charpoly)
    (hd : 2 ≤ d) {w : Fin d → K} {t : K} (hw : T *ᵥ w = t • w) : w = 0 := by
  by_contra w0
  have det : (Matrix.scalar (Fin d) t - T).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w, w0, ?_⟩
    rw [Matrix.sub_mulVec, hw, Matrix.scalar_apply, Matrix.diagonal_const_mulVec, sub_self]
  have root : T.charpoly.IsRoot t := by rw [IsRoot, Matrix.eval_charpoly]; exact det
  have := Polynomial.degree_eq_one_of_irreducible_of_root irr root
  rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin] at this
  have : d = 1 := by exact_mod_cast this
  omega

/-- **`2 × 2` full matrix algebra**: an irreducible `F₁` and any `F₂` not commuting with it give
the basis `1, F₁, F₂, F₁ F₂`. -/
theorem full_matrix_algebra_two_by_two {F₁ F₂ : Matrix (Fin 2) (Fin 2) K}
    (irr : Irreducible F₁.charpoly) (nc : F₁ * F₂ ≠ F₂ * F₁) :
    Submodule.span K (Set.range ![1, F₁, F₂, F₁ * F₂]) = ⊤ := by
  classical
  have ind : LinearIndependent K ![1, F₁, F₂, F₁ * F₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • (1 : Matrix (Fin 2) (Fin 2) K) + c 1 • F₁ + c 2 • F₂ + c 3 • (F₁ * F₂) = 0 := by
      simpa [Fin.sum_univ_four] using hc
    set a : Matrix (Fin 2) (Fin 2) K := c 0 • 1 + c 1 • F₁ with ha
    set b : Matrix (Fin 2) (Fin 2) K := c 2 • 1 + c 3 • F₁ with hb
    have rel : a + b * F₂ = 0 := by
      rw [← hc', hb, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]; abel
    have ca : F₁ * a = a * F₁ := by
      rw [ha, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, smul_mul_assoc, smul_mul_assoc,
        mul_one, one_mul]
    have cb : F₁ * b = b * F₁ := by
      rw [hb, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, smul_mul_assoc, smul_mul_assoc,
        mul_one, one_mul]
    have b0 : b.det = 0 := by
      by_contra hdet
      apply nc
      have hu : IsUnit b := (Matrix.isUnit_iff_isUnit_det b).mpr (Ne.isUnit hdet)
      have bF : b * F₂ = -a := eq_neg_of_add_eq_zero_right rel
      have key : b * (F₁ * F₂ - F₂ * F₁) = 0 := by
        rw [mul_sub, ← mul_assoc, ← cb, mul_assoc, bF, ← mul_assoc, bF, mul_neg, neg_mul, ca, sub_self]
      have := hu.mul_left_cancel (key.trans (mul_zero b).symm)
      exact sub_eq_zero.mp this
    obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr b0
    have c3 : c 3 = 0 := by
      by_contra h3
      apply w0
      refine no_eigen_of_irreducible irr le_rfl (t := -(c 2 / c 3)) ?_
      rw [hb, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hw
      have : c 3 • (F₁ *ᵥ w) = -(c 2 • w) := eq_neg_of_add_eq_zero_right hw
      have e : F₁ *ᵥ w = (c 3)⁻¹ • -(c 2 • w) := by rw [← this, smul_smul, inv_mul_cancel₀ h3, one_smul]
      rw [e, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
    have c2 : c 2 = 0 := by
      rw [hb, c3, zero_smul, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hw
      exact (smul_eq_zero.mp hw).resolve_right w0
    have a0 : a = 0 := by rw [hb, c2, c3, zero_smul, zero_smul, add_zero, zero_mul, add_zero] at rel; exact rel
    have c1 : c 1 = 0 := by
      by_contra h1
      let e0 : Fin 2 → K := Pi.single 0 1
      have e00 : e0 ≠ 0 := fun h => by simpa [e0] using congrFun h 0
      apply e00
      refine no_eigen_of_irreducible irr le_rfl (t := -(c 0 / c 1)) ?_
      have h := congrArg (· *ᵥ e0) a0
      simp only [ha, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec] at h
      have : c 1 • (F₁ *ᵥ e0) = -(c 0 • e0) := eq_neg_of_add_eq_zero_right h
      have e : F₁ *ᵥ e0 = (c 1)⁻¹ • -(c 0 • e0) := by rw [← this, smul_smul, inv_mul_cancel₀ h1, one_smul]
      rw [e, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
    have c0 : c 0 = 0 := by
      rw [ha, c1, zero_smul, add_zero] at a0
      have := congrFun (congrFun a0 0) 0
      simpa using this
    intro i
    fin_cases i <;> simp [c0, c1, c2, c3]
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card ind, Module.finrank_matrix]
  simp

theorem vmv_add_left (a b y : Fin d → K) : vecMulVec (a + b) y = vecMulVec a y + vecMulVec b y := by
  ext i j; simp [vecMulVec_apply, add_mul]

theorem vmv_add_right (x a b : Fin d → K) : vecMulVec x (a + b) = vecMulVec x a + vecMulVec x b := by
  ext i j; simp [vecMulVec_apply, mul_add]

theorem vmv_smul_left (c : K) (a y : Fin d → K) : vecMulVec (c • a) y = c • vecMulVec a y := by
  ext i j; simp [vecMulVec_apply, mul_assoc]

theorem vmv_smul_right (c : K) (x a : Fin d → K) : vecMulVec x (c • a) = c • vecMulVec x a := by
  ext i j; simp [vecMulVec_apply, mul_left_comm]

theorem vecMulVec_mem_of_span (D : Submodule K (Matrix (Fin d) (Fin d) K)) {X Y : Set (Fin d → K)}
    (hX : Submodule.span K X = ⊤) (hY : Submodule.span K Y = ⊤)
    (h : ∀ x ∈ X, ∀ y ∈ Y, vecMulVec x y ∈ D) (x y : Fin d → K) : vecMulVec x y ∈ D := by
  have hx : ∀ y ∈ Y, ∀ x' ∈ Submodule.span K X, vecMulVec x' y ∈ D := by
    intro y hy x' hx'
    induction hx' using Submodule.span_induction with
    | mem z hz => exact h z hz y hy
    | zero => simp
    | add a b _ _ ha hb => rw [vmv_add_left]; exact D.add_mem ha hb
    | smul c a _ ha => rw [vmv_smul_left]; exact D.smul_mem c ha
  have hy : ∀ y' ∈ Submodule.span K Y, vecMulVec x y' ∈ D := by
    intro y' hy'
    induction hy' using Submodule.span_induction with
    | mem z hz => exact hx z hz x (by rw [hX]; trivial)
    | zero => simp
    | add a b _ _ ha hb => rw [vmv_add_right]; exact D.add_mem ha hb
    | smul c a _ ha => rw [vmv_smul_right]; exact D.smul_mem c ha
  exact hy y (by rw [hY]; trivial)

theorem matrix_eq_sum_vecMulVec (N : Matrix (Fin d) (Fin d) K) :
    N = ∑ i, vecMulVec (Pi.single i 1) (N i) := by
  ext a b
  simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

/-- **A rank-one element and an irreducible element generate the full matrix algebra.** -/
theorem full_matrix_algebra_of_rank_one (D : Subalgebra K (Matrix (Fin d) (Fin d) K))
    {T : Matrix (Fin d) (Fin d) K} (hT : T ∈ D) (irr : Irreducible T.charpoly)
    {u v : Fin d → K} (huv : vecMulVec u v ≠ 0) (hD : vecMulVec u v ∈ D) :
    Submodule.span K (Set.range fun k : ℕ => (T^k) *ᵥ u) = ⊤ ∧
      Submodule.span K (Set.range fun m : ℕ => (T.transpose^m) *ᵥ v) = ⊤ ∧ D = ⊤ := by
  classical
  have u0 : u ≠ 0 := by rintro rfl; exact huv (by simp)
  have v0 : v ≠ 0 := by rintro rfl; exact huv (by simp)
  have irrT : Irreducible T.transpose.charpoly := by rw [Matrix.charpoly_transpose]; exact irr
  have sU := cyclic_span_eq_top T irr u0
  have sV := cyclic_span_eq_top T.transpose irrT v0
  refine ⟨sU, sV, ?_⟩
  have gen : ∀ x ∈ Set.range (fun k : ℕ => (T^k) *ᵥ u), ∀ y ∈ Set.range (fun m : ℕ => (T.transpose^m) *ᵥ v),
      vecMulVec x y ∈ Subalgebra.toSubmodule D := by
    rintro _ ⟨k, rfl⟩ _ ⟨m, rfl⟩
    have e : vecMulVec ((T^k) *ᵥ u) ((T.transpose^m) *ᵥ v) = T^k * vecMulVec u v * T^m := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.transpose_pow, Matrix.mulVec_transpose]
    rw [e]
    exact D.mul_mem (D.mul_mem (D.pow_mem hT k) hD) (D.pow_mem hT m)
  rw [eq_top_iff]
  intro N _
  rw [matrix_eq_sum_vecMulVec N]
  exact D.sum_mem fun i _ => vecMulVec_mem_of_span _ sU sV gen _ _

/-- **Density**: a subalgebra containing an irreducible `F₁`, whose centralizer in `K[F₁]` is
`K • 1`, is the full matrix algebra (Jacobson density on the simple module `K^d`). -/
theorem full_matrix_algebra_of_irreducible (D : Subalgebra K (Matrix (Fin d) (Fin d) K))
    {F₁ : Matrix (Fin d) (Fin d) K} (hF : F₁ ∈ D) (irr : Irreducible F₁.charpoly)
    (cent : ∀ x ∈ Algebra.adjoin K {F₁}, (∀ y ∈ D, x * y = y * x) → ∃ c : K, x = c • 1) :
    D = ⊤ := by
  classical
  have d0 : 0 < d := by
    have := irr.natDegree_pos
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  let ρ : D →+* Module.End K (Fin d → K) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) K ≃ₐ[K] _).toRingHom.comp D.val.toRingHom
  let : Module D (Fin d → K) := Module.compHom (Fin d → K) ρ
  have smul_def (r : D) (v : Fin d → K) : r • v = (r : Matrix (Fin d) (Fin d) K) *ᵥ v := rfl
  have adj (g : K[X]) : aeval F₁ g ∈ D :=
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hF)) (Polynomial.aeval_mem_adjoin_singleton K F₁)
  have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
  have hso : IsSimpleOrder (Submodule D (Fin d → K)) := by
    refine { eq_bot_or_eq_top := fun N => ?_ }
    by_cases h : N = ⊥
    · exact Or.inl h
    · right
      obtain ⟨w, hw, w0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      rw [eq_top_iff]
      intro x _
      obtain ⟨g, rfl⟩ := cyclic_aeval_surj F₁ irr w0 x
      have : (⟨aeval F₁ g, adj g⟩ : D) • w ∈ N := N.smul_mem _ hw
      exact this
  have := hso
  have simple : IsSimpleModule D (Fin d → K) := ⟨⟩
  -- every `D`-linear endomorphism is a scalar
  have scalar (φ : Module.End D (Fin d → K)) : ∃ c : K, ∀ v, φ v = c • v := by
    have smulK (c : K) (v : Fin d → K) : φ (c • v) = c • φ v := by
      have e (v : Fin d → K) : c • v = (algebraMap K D c) • v := by
        change c • v = (algebraMap K (Matrix (Fin d) (Fin d) K) c) *ᵥ v
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [e v, e (φ v)]
      exact φ.map_smul _ _
    let φK : (Fin d → K) →ₗ[K] (Fin d → K) :=
      { toFun := φ, map_add' := φ.map_add, map_smul' := smulK }
    let C := LinearMap.toMatrix' φK
    have hC (v : Fin d → K) : C *ᵥ v = φ v := by
      rw [show C *ᵥ v = Matrix.toLin' C v from rfl, Matrix.toLin'_toMatrix']; rfl
    have comm (y : D) : C * y = y * C := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hC]
      have := φ.map_smul y v
      change φ ((y : Matrix (Fin d) (Fin d) K) *ᵥ v) = (y : Matrix (Fin d) (Fin d) K) *ᵥ φ v at this
      exact this
    obtain ⟨p, hp⟩ := centralizer_eq_aeval F₁ irr (comm ⟨F₁, hF⟩).symm
    obtain ⟨c, hc⟩ := cent C (by rw [hp]; exact Polynomial.aeval_mem_adjoin_singleton K F₁)
      (fun y hy => comm ⟨y, hy⟩)
    refine ⟨c, fun v => ?_⟩
    rw [← hC, hc, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [eq_top_iff]
  intro N _
  let f : Module.End (Module.End D (Fin d → K)) (Fin d → K) :=
    { toFun := fun v => N *ᵥ v
      map_add' := fun v w => Matrix.mulVec_add N v w
      map_smul' := fun φ v => by
        obtain ⟨c, hc⟩ := scalar φ
        show N *ᵥ φ v = φ (N *ᵥ v)
        rw [hc, hc, Matrix.mulVec_smul] }
  obtain ⟨r, hr⟩ := jacobson_density f (Finset.univ.image fun i : Fin d => (Pi.single i 1 : Fin d → K))
  have eq : N = (r : Matrix (Fin d) (Fin d) K) := by
    refine Matrix.toLin'.injective (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    have h := hr (Pi.single i 1) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single, Matrix.toLin'_apply]
    exact h
  rw [eq]
  exact r.2

end MatrixAlgebra

/-! ## Powers of Pisot matrices -/

section PisotPower

open Matrix

/-- **Powers of a Pisot matrix are Pisot**: for every integer matrix with Pisot characteristic
polynomial (no irreducibility) and every `L ≥ 1`, `(M^L).charpoly` is Pisot for `β^L`. -/
theorem isPisotPoly_pow_of_pisot {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) {β : ℝ}
    (pisot : IsPisotPoly M.charpoly β) {L : ℕ} (hL : 1 ≤ L) :
    IsPisotPoly (M ^ L).charpoly (β ^ L) := by
  classical
  obtain ⟨-, hβ1, hmult, hsmall⟩ := pisot
  set A : Matrix (Fin d) (Fin d) ℂ := M.map (Int.castRingHom ℂ) with hA
  have cpA : M.charpoly.map (Int.castRingHom ℂ) = A.charpoly := (Matrix.charpoly_map _ _).symm
  have cpAL : (M ^ L).charpoly.map (Int.castRingHom ℂ) = (A ^ L).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    exact (Int.castRingHom ℂ).mapMatrix.map_pow M L
  set f : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' A with hf
  have cpf : f.charpoly = A.charpoly := Matrix.charpoly_toLin' A
  have cpfL : (f ^ L).charpoly = (A ^ L).charpoly := by
    have h := Matrix.charpoly_toLin' (A ^ L)
    rw [show Matrix.toLin' (A ^ L) = f ^ L from map_pow (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d)) A L] at h
    exact h
  have b0 : 0 < β := zero_lt_one.trans hβ1
  -- the spectrum of `f` is the set of roots
  have rootsA : ∀ μ : ℂ, μ ∈ spectrum ℂ f ↔ μ ∈ A.charpoly.roots := fun μ => by
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, cpf, mem_roots A.charpoly_monic.ne_zero]
  have small : ∀ μ ∈ spectrum ℂ f, μ ≠ (β : ℂ) → ‖μ‖ < 1 := fun μ hμ ne =>
    hsmall μ (by rw [cpA]; exact (rootsA μ).mp hμ) ne
  -- multiplicities agree: `f^L - β^L = (f - β) r(f)` with `r(f)` a unit
  set r : ℂ[X] := ∑ i ∈ Finset.range L, X ^ i * (C (β : ℂ)) ^ (L - 1 - i) with hr
  have geom : r * (X - C (β : ℂ)) = X ^ L - C ((β : ℂ) ^ L) := by
    rw [hr, geom_sum₂_mul, C_pow]
  have hd : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this
    have : A.charpoly = 1 := by
      rw [Matrix.charpoly]
      simp
    rw [cpA, this, rootMultiplicity_eq_zero (by simp)] at hmult
    exact zero_ne_one hmult
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have unit : IsUnit (aeval f r) := by
    have nz : (0 : ℂ) ∉ spectrum ℂ (aeval f r) := by
      rw [spectrum.map_polynomial_aeval_of_nonempty f r
        (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ f)]
      rintro ⟨μ, hμ, e⟩
      have e : eval μ r = 0 := e
      have prod : eval μ r * (μ - β) = μ ^ L - (β : ℂ) ^ L := by
        have := congrArg (eval μ) geom
        simpa using this
      rw [e, zero_mul] at prod
      have pw : μ ^ L = (β : ℂ) ^ L := (sub_eq_zero.mp prod.symm)
      by_cases hμβ : μ = β
      · subst hμβ
        have : eval (β : ℂ) r = (L : ℂ) * (β : ℂ) ^ (L - 1) := by
          rw [hr, eval_finsetSum]
          simp only [eval_mul, eval_pow, eval_X, eval_C]
          rw [Finset.sum_congr rfl fun i hi => by
            rw [← pow_add, show i + (L - 1 - i) = L - 1 by have := Finset.mem_range.mp hi; omega]]
          simp
        rw [this] at e
        have : (L : ℂ) * (β : ℂ) ^ (L - 1) ≠ 0 :=
          mul_ne_zero (by exact_mod_cast (by omega : L ≠ 0)) (pow_ne_zero _ (by exact_mod_cast b0.ne'))
        exact this e
      · have := small μ hμ hμβ
        have n1 : ‖μ ^ L‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) this (by omega)
        rw [pw, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b0] at n1
        exact absurd n1 (not_lt.mpr (one_le_pow₀ hβ1.le))
    have u0 := spectrum.notMem_iff.mp nz
    rw [map_zero, zero_sub] at u0
    simpa using u0.neg
  have fact : f ^ L - (β : ℂ) ^ L • (1 : Module.End ℂ (Fin d → ℂ)) = aeval f r * (f - (β : ℂ) • 1) := by
    have h := congrArg (aeval f) geom
    rw [map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_X_pow, aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    exact h.symm
  have comm : Commute (aeval f r) (f - (β : ℂ) • 1) := by
    have : f - (β : ℂ) • 1 = aeval f (X - C (β : ℂ)) := by
      rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact (Commute.all _ _).map (aeval f)
  have genEq : f.maxGenEigenspace (β : ℂ) = (f ^ L).maxGenEigenspace (((β ^ L : ℝ)) : ℂ) := by
    ext v
    rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
    push_cast
    rw [fact]
    refine exists_congr fun k => ?_
    rw [comm.mul_pow, Module.End.mul_apply]
    constructor
    · intro h; rw [h, map_zero]
    · intro h
      obtain ⟨b, hb⟩ := (unit.pow k).exists_left_inv
      have e := congrArg (fun g : Module.End ℂ (Fin d → ℂ) => g (((f - (β : ℂ) • 1) ^ k) v)) hb
      simp only [Module.End.mul_apply, Module.End.one_apply, h, map_zero] at e
      exact e.symm
  refine ⟨Matrix.charpoly_monic _, one_lt_pow₀ hβ1 (by omega), ?_, ?_⟩
  · rw [cpAL, ← cpfL, ← LinearMap.finrank_maxGenEigenspace_eq, ← genEq, LinearMap.finrank_maxGenEigenspace_eq,
      cpf, ← cpA, hmult]
  · intro z hz hzβ
    rw [cpAL, ← cpfL] at hz
    have hzs : z ∈ spectrum ℂ (f ^ L) := by
      rw [Module.End.mem_spectrum_iff_isRoot_charpoly]
      exact (mem_roots (Matrix.charpoly_monic _ |>.ne_zero |> fun h => by rw [cpfL]; exact h)).mp hz
    rw [spectrum.map_pow_of_pos f (by omega : 0 < L)] at hzs
    obtain ⟨μ, hμ, rfl⟩ := hzs
    have hμβ : μ ≠ (β : ℂ) := by rintro rfl; exact hzβ (by push_cast; rfl)
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (small μ hμ hμβ) (by omega)

end PisotPower

/-! ## General Krylov spanning for any coprime irreducible factor (any field `K`) -/

section KrylovCoprime

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Auxiliary: if `S` is `f`-invariant, then `(f.restrict hS).charpoly ∣ f.charpoly`. -/
private theorem charpoly_restrict_dvd {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (S : Submodule K V)
    (hS : ∀ v ∈ S, f v ∈ S) :
    (f.restrict hS).charpoly ∣ f.charpoly := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  let bS := Module.finBasis K S
  let bC := Module.finBasis K C
  let eSC : (S × C) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl S C hC
  let bV : Module.Basis (Fin (Module.finrank K S) ⊕ Fin (Module.finrank K C)) K V :=
    (bS.prod bC).map eSC
  have hmat : LinearMap.toMatrix bV bV f =
      Matrix.fromBlocks (LinearMap.toMatrix bS bS (f.restrict hS))
        (Matrix.of fun i j => (bV.repr (f (bV (Sum.inr j)))) (Sum.inl i))
        0
        (Matrix.of fun i j => (bV.repr (f (bV (Sum.inr j)))) (Sum.inr i)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
      have h1 : bV (Sum.inl j) = (bS j : V) := by
        simp [bV, eSC, Module.Basis.prod_apply]
      have h2 : f (bV (Sum.inl j)) = eSC ((f.restrict hS) (bS j), 0) := by
        rw [h1]; simp [eSC]
      rw [h2]
      simp [bV, Module.Basis.prod_repr_inl]
    · simp [Matrix.fromBlocks_apply₁₂, LinearMap.toMatrix_apply]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply]
      have h1 : bV (Sum.inl j) = (bS j : V) := by
        simp [bV, eSC, Module.Basis.prod_apply]
      have h2 : f (bV (Sum.inl j)) = eSC ((f.restrict hS) (bS j), 0) := by
        rw [h1]; simp [eSC]
      rw [h2]
      simp [bV, Module.Basis.prod_repr_inr]
    · simp [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
  have hcp : f.charpoly = (LinearMap.toMatrix bV bV f).charpoly :=
    (LinearMap.charpoly_toMatrix f bV).symm
  have hcpS : (f.restrict hS).charpoly = (LinearMap.toMatrix bS bS (f.restrict hS)).charpoly :=
    (LinearMap.charpoly_toMatrix (f.restrict hS) bS).symm
  rw [hcp, hmat, Matrix.charpoly_fromBlocks_zero₂₁, ← hcpS]
  exact dvd_mul_right _ _

/-- Auxiliary: if `S₁` and `S₂` are disjoint `f`-invariant subspaces, then
`(f.restrict hS₁).charpoly * (f.restrict hS₂).charpoly ∣ f.charpoly`. -/
private theorem charpoly_restrict_sup_dvd {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (S₁ S₂ : Submodule K V)
    (hS₁ : ∀ v ∈ S₁, f v ∈ S₁) (hS₂ : ∀ v ∈ S₂, f v ∈ S₂) (hdisj : Disjoint S₁ S₂) :
    (f.restrict hS₁).charpoly * (f.restrict hS₂).charpoly ∣ f.charpoly := by
  classical
  have hS : ∀ v ∈ S₁ ⊔ S₂, f v ∈ S₁ ⊔ S₂ := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact Submodule.add_mem_sup (hS₁ x hx) (hS₂ y hy)
  -- Decompose f.restrict hS into S₁ ⊕ S₂ via basis
  let b₁ := Module.finBasis K S₁
  let b₂ := Module.finBasis K S₂
  let e12 : (S₁ × S₂) ≃ₗ[K] (S₁ ⊔ S₂ : Submodule K V) :=
    LinearEquiv.ofBijective
      { toFun := fun p => ⟨(p.1 : V) + (p.2 : V), Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun p q => by ext; simp [add_assoc, add_left_comm]
        map_smul' := fun c p => by ext; simp }
      ⟨by
        rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ h
        have h' : x₁ + y₁ = x₂ + y₂ := congrArg Subtype.val h
        have hdiff : x₁ - x₂ = y₂ - y₁ := by
          have := sub_eq_zero.mpr h'
          calc x₁ - x₂ = (x₁ + y₁ - (x₂ + y₂)) + (y₂ - y₁) := by abel
            _ = 0 + (y₂ - y₁) := by rw [this]
            _ = y₂ - y₁ := zero_add _
        have hmem1 : x₁ - x₂ ∈ S₁ := S₁.sub_mem hx₁ hx₂
        have hmem2 : x₁ - x₂ ∈ S₂ := hdiff ▸ S₂.sub_mem hy₂ hy₁
        have hz : x₁ - x₂ = 0 := Submodule.disjoint_def.mp hdisj _ hmem1 hmem2
        have hx : x₁ = x₂ := sub_eq_zero.mp hz
        have hy : y₁ = y₂ := (sub_eq_zero.mp (hdiff.symm.trans hz)).symm
        ext <;> assumption,
       by
        rintro ⟨v, hv⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
  let bS : Module.Basis (Fin (Module.finrank K S₁) ⊕ Fin (Module.finrank K S₂)) K (S₁ ⊔ S₂ : Submodule K V) :=
    (b₁.prod b₂).map e12
  have he12 : ∀ p : S₁ × S₂, (e12 p : V) = (p.1 : V) + (p.2 : V) := fun _ => rfl
  have hmat : LinearMap.toMatrix bS bS (f.restrict hS) =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ (f.restrict hS₁)) 0 0
        (LinearMap.toMatrix b₂ b₂ (f.restrict hS₂)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
      have h1 : bS (Sum.inl j) = e12 (b₁ j, 0) := by simp [bS, Module.Basis.prod_apply]
      have h2 : (f.restrict hS) (bS (Sum.inl j)) = e12 ((f.restrict hS₁) (b₁ j), 0) := by
        rw [h1]; apply Subtype.ext
        change f (e12 (b₁ j, 0) : V) = (e12 ((f.restrict hS₁) (b₁ j), 0) : V)
        rw [he12, he12]; simp
      rw [h2]
      simp [bS, Module.Basis.prod_repr_inl]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearMap.toMatrix_apply]
      have h1 : bS (Sum.inr j) = e12 (0, b₂ j) := by simp [bS, Module.Basis.prod_apply]
      have h2 : (f.restrict hS) (bS (Sum.inr j)) = e12 (0, (f.restrict hS₂) (b₂ j)) := by
        rw [h1]; apply Subtype.ext
        change f (e12 (0, b₂ j) : V) = (e12 (0, (f.restrict hS₂) (b₂ j)) : V)
        rw [he12, he12]; simp
      rw [h2]
      simp [bS, Module.Basis.prod_repr_inl]
    · simp only [Matrix.fromBlocks_apply₂₁, LinearMap.toMatrix_apply]
      have h1 : bS (Sum.inl j) = e12 (b₁ j, 0) := by simp [bS, Module.Basis.prod_apply]
      have h2 : (f.restrict hS) (bS (Sum.inl j)) = e12 ((f.restrict hS₁) (b₁ j), 0) := by
        rw [h1]; apply Subtype.ext
        change f (e12 (b₁ j, 0) : V) = (e12 ((f.restrict hS₁) (b₁ j), 0) : V)
        rw [he12, he12]; simp
      rw [h2]
      simp [bS, Module.Basis.prod_repr_inr]
    · simp only [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
      have h1 : bS (Sum.inr j) = e12 (0, b₂ j) := by simp [bS, Module.Basis.prod_apply]
      have h2 : (f.restrict hS) (bS (Sum.inr j)) = e12 (0, (f.restrict hS₂) (b₂ j)) := by
        rw [h1]; apply Subtype.ext
        change f (e12 (0, b₂ j) : V) = (e12 (0, (f.restrict hS₂) (b₂ j)) : V)
        rw [he12, he12]; simp
      rw [h2]
      simp [bS, Module.Basis.prod_repr_inr]
  have hprod : (f.restrict hS).charpoly = (f.restrict hS₁).charpoly * (f.restrict hS₂).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (f.restrict hS) bS, hmat, Matrix.charpoly_fromBlocks_zero₂₁,
      LinearMap.charpoly_toMatrix (f.restrict hS₁) b₁, LinearMap.charpoly_toMatrix (f.restrict hS₂) b₂]
  rw [← hprod]
  exact charpoly_restrict_dvd f (S₁ ⊔ S₂) hS

/-- **General Krylov spanning** over ANY field `K` and ANY coprime irreducible factor `q`:
if `M.charpoly = p * q` with `IsCoprime p q` and `Irreducible q`, then the `M`-orbit of any
nonzero `u ∈ ker q(M)` spans `ker q(M)` (no `X^k` restriction, no `ℚ` restriction). -/
theorem krylov_spans_of_coprime (M : Matrix (Fin n) (Fin n) K) {p q : K[X]}
    (hpq : M.charpoly = p * q) (hcop : IsCoprime p q) (hqirr : Irreducible q)
    {u y : Fin n → K} (hu0 : u ≠ 0) (huQ : (aeval M q) *ᵥ u = 0)
    (hyQ : (aeval M q) *ᵥ y = 0) :
    ∃ g : K[X], y = (aeval M g) *ᵥ u := by
  classical
  set f : Module.End K (Fin n → K) := Matrix.toLin' M with hf
  have haev : ∀ g : K[X], aeval f g = Matrix.toLin' (aeval M g) := by
    intro g
    have h := Polynomial.aeval_algHom_apply
      (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toAlgHom M g
    apply LinearMap.ext; intro v; exact congrFun (congrArg DFunLike.coe h) v
  have happ : ∀ (g : K[X]) (v : Fin n → K), aeval f g v = (aeval M g) *ᵥ v := by
    intro g v; rw [haev, Matrix.toLin'_apply]
  set q₀ : K[X] := C q.leadingCoeff⁻¹ * q with hq₀
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqirr.ne_zero
  have hq₀_monic : q₀.Monic := by
    rw [hq₀, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hq₀_irr : Irreducible q₀ :=
    (associated_unit_mul_left q _
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc)))).symm.irreducible hqirr
  have hq₀_deg : q₀.natDegree = q.natDegree := by
    rw [hq₀, Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
  have hq₀_ann : ∀ v : Fin n → K, (aeval M q) *ᵥ v = 0 → (aeval M q₀) *ᵥ v = 0 := by
    intro v hv
    rw [hq₀, map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  set d := q₀.natDegree with hd
  let mkPhi (v : Fin n → K) : Polynomial.degreeLT K d →ₗ[K] (Fin n → K) :=
    { toFun := fun g => (aeval M (g : K[X])) *ᵥ v
      map_add' := fun g h => by simp [Matrix.add_mulVec]
      map_smul' := fun c g => by simp [Matrix.smul_mulVec] }
  have mkPhi_inj : ∀ {v : Fin n → K}, v ≠ 0 → (aeval M q₀) *ᵥ v = 0 →
      Function.Injective (mkPhi v) := by
    intro v hv0 hvQ
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    by_contra hg0
    have hgne : (g : K[X]) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hgdeg : (g : K[X]).degree < d := Polynomial.mem_degreeLT.1 g.2
    have hndvd : ¬ q₀ ∣ (g : K[X]) := by
      intro hdv
      have := Polynomial.natDegree_le_of_dvd hdv hgne
      have h2 : (g : K[X]).natDegree < d := by
        rw [Polynomial.degree_eq_natDegree hgne] at hgdeg; exact_mod_cast hgdeg
      omega
    obtain ⟨a, b, hab⟩ := hq₀_irr.coprime_iff_not_dvd.2 hndvd
    apply hv0
    have e := congrArg (fun g' => (aeval M g') *ᵥ v) hab
    simp only [map_add, map_mul, map_one, Matrix.one_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, hvQ, Matrix.mulVec_zero, zero_add] at e
    have hgv : (aeval M (g : K[X])) *ᵥ v = 0 := hg
    rw [hgv, Matrix.mulVec_zero] at e
    exact e.symm
  have mkPhi_inv : ∀ {v : Fin n → K}, (aeval M q₀) *ᵥ v = 0 →
      ∀ w ∈ LinearMap.range (mkPhi v), f w ∈ LinearMap.range (mkPhi v) := by
    rintro v hvQ _ ⟨g, rfl⟩
    let r := (X * (g : K[X])) %ₘ q₀
    have hrdeg : r ∈ Polynomial.degreeLT K d := by
      rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hq₀_monic.ne_zero]
      exact Polynomial.degree_modByMonic_lt _ hq₀_monic
    refine ⟨⟨r, hrdeg⟩, ?_⟩
    show (aeval M r) *ᵥ v = f ((aeval M (g : K[X])) *ᵥ v)
    rw [hf, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    have hdiv := Polynomial.modByMonic_add_div (X * (g : K[X])) q₀
    have hX : M * aeval M (g : K[X]) = aeval M (X * (g : K[X])) := by
      rw [map_mul, aeval_X]
    rw [hX, ← hdiv, map_add, mul_comm q₀, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      hvQ, Matrix.mulVec_zero, add_zero]
  have mkPhi_charpoly : ∀ {v : Fin n → K} (hv0 : v ≠ 0) (hvQ : (aeval M q₀) *ᵥ v = 0),
      (f.restrict (mkPhi_inv hvQ)).charpoly = q₀ := by
    intro v hv0 hvQ
    set fS := f.restrict (mkPhi_inv hvQ)
    have hrank : Module.finrank K (LinearMap.range (mkPhi v)) = d := by
      rw [LinearMap.finrank_range_of_inj (mkPhi_inj hv0 hvQ),
        (Polynomial.degreeLTEquiv K d).finrank_eq]
      simp
    have hannS : aeval fS q₀ = 0 := by
      apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      have hpow : ∀ i : ℕ, ((fS ^ i) ⟨w, hw⟩ : Fin n → K) = (f ^ i) w := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          exact congrArg f ih
      have hsub : ∀ p : K[X], (aeval fS p ⟨w, hw⟩ : Fin n → K) = aeval f p w := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | monomial i c =>
          simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            LinearMap.smul_apply, Submodule.coe_smul, hpow]
      rw [hsub q₀, happ]
      obtain ⟨g, rfl⟩ := hw
      show (aeval M q₀) *ᵥ ((aeval M (g : K[X])) *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← Matrix.mulVec_mulVec, hvQ,
        Matrix.mulVec_zero]
    have hmin_dvd_q₀ : minpoly K fS ∣ q₀ := minpoly.dvd K fS hannS
    have hNontrivS : Nontrivial (LinearMap.range (mkPhi v)) := by
      have hdpos : 0 < d := hq₀_irr.natDegree_pos
      have hv_mem : v ∈ LinearMap.range (mkPhi v) := by
        refine ⟨⟨1, Polynomial.mem_degreeLT.mpr ?_⟩, ?_⟩
        · rw [Polynomial.degree_one]; exact_mod_cast hdpos
        · simp [mkPhi]
      exact ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    have : Nontrivial (Module.End K (LinearMap.range (mkPhi v))) :=
      ⟨⟨1, 0, fun h => by
        obtain ⟨x, y, hxy⟩ := hNontrivS
        have hx := congrArg (fun T : Module.End K _ => T (x - y)) h
        simp [sub_eq_zero] at hx
        exact hxy hx⟩⟩
    have hmin_ne : ¬ IsUnit (minpoly K fS) := by
      intro hu
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpos : 0 < (minpoly K fS).natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral fS)
      omega
    have hmin_eq : minpoly K fS = q₀ := by
      obtain ⟨c, hc⟩ := hmin_dvd_q₀
      rcases hq₀_irr.isUnit_or_isUnit hc with h1 | h2
      · exact absurd h1 hmin_ne
      · have hmc : (minpoly K fS).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral fS)
        have hlc_c : c = 1 := by
          obtain ⟨u, _, rfl⟩ := Polynomial.isUnit_iff.mp h2
          have hlead := congrArg Polynomial.leadingCoeff hc
          rw [hq₀_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hmc.leadingCoeff, one_mul,
            Polynomial.leadingCoeff_C] at hlead
          rw [← hlead, map_one]
        rw [hlc_c, mul_one] at hc
        exact hc.symm
    have hcp_monic : fS.charpoly.Monic := LinearMap.charpoly_monic fS
    have hcp_deg : fS.charpoly.natDegree = d := by
      rw [LinearMap.charpoly_natDegree, hrank]
    have hdvd : q₀ ∣ fS.charpoly := by
      rw [← hmin_eq]; exact LinearMap.minpoly_dvd_charpoly fS
    obtain ⟨c, hc⟩ := hdvd
    have hc_ne : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact hcp_monic.ne_zero hc
    have hc_deg : c.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hc
      rw [hcp_deg, Polynomial.natDegree_mul hq₀_monic.ne_zero hc_ne] at h1
      omega
    have hc_eq : c = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
      have hlead := congrArg Polynomial.leadingCoeff hc
      rw [hcp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hq₀_monic.leadingCoeff, one_mul,
        Polynomial.eq_C_of_natDegree_eq_zero hc_deg, Polynomial.leadingCoeff_C] at hlead
      rw [← hlead, map_one]
    rw [hc, hc_eq, mul_one]
  -- Now prove y ∈ LinearMap.range (mkPhi u)
  have huQ₀ := hq₀_ann u huQ
  have hyQ₀ := hq₀_ann y hyQ
  by_cases hy : y ∈ LinearMap.range (mkPhi u)
  · obtain ⟨g, hg⟩ := hy
    exact ⟨(g : K[X]), hg.symm⟩
  · exfalso
    have hy0 : y ≠ 0 := fun h => hy ⟨0, by simp [mkPhi, h]⟩
    have hdisj : Disjoint (LinearMap.range (mkPhi u)) (LinearMap.range (mkPhi y)) := by
      rw [Submodule.disjoint_def]
      intro w hwu hwy
      by_contra hw0
      obtain ⟨g, rfl⟩ := hwy
      have hgne : (g : K[X]) ≠ 0 := fun h => hw0 (by simp [mkPhi, h])
      have hgdeg : (g : K[X]).degree < d := Polynomial.mem_degreeLT.1 g.2
      have hndvd : ¬ q₀ ∣ (g : K[X]) := by
        intro hdv
        have := Polynomial.natDegree_le_of_dvd hdv hgne
        have h2 : (g : K[X]).natDegree < d := by
          rw [Polynomial.degree_eq_natDegree hgne] at hgdeg; exact_mod_cast hgdeg
        omega
      obtain ⟨a, b, hab⟩ := hq₀_irr.coprime_iff_not_dvd.2 hndvd
      have hy_eq : y = aeval f b (mkPhi y g) := by
        rw [happ]
        have e := congrArg (fun g' => (aeval M g') *ᵥ y) hab
        simp only [map_add, map_mul, map_one, Matrix.one_mulVec, Matrix.add_mulVec,
          ← Matrix.mulVec_mulVec, hyQ₀, Matrix.mulVec_zero, zero_add] at e
        exact e.symm
      have ha_mem : ∀ (p : K[X]) (z : Fin n → K), z ∈ LinearMap.range (mkPhi u) →
          aeval f p z ∈ LinearMap.range (mkPhi u) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ =>
          intro z hz; rw [map_add, LinearMap.add_apply]
          exact Submodule.add_mem _ (h₁ z hz) (h₂ z hz)
        | monomial i c =>
          intro z hz
          rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            LinearMap.smul_apply]
          refine Submodule.smul_mem _ _ ?_
          induction i generalizing z with
          | zero => simpa using hz
          | succ i ih =>
            rw [pow_succ', Module.End.mul_apply]
            exact mkPhi_inv huQ₀ _ (ih z hz)
      exact hy (hy_eq ▸ ha_mem b _ hwu)
    have hdvd2 : q₀ * q₀ ∣ f.charpoly := by
      have h := charpoly_restrict_sup_dvd f (LinearMap.range (mkPhi u)) (LinearMap.range (mkPhi y))
        (mkPhi_inv huQ₀) (mkPhi_inv hyQ₀) hdisj
      rwa [mkPhi_charpoly hu0 huQ₀, mkPhi_charpoly hy0 hyQ₀] at h
    have hq_dvd_q₀ : q ∣ q₀ := ⟨C q.leadingCoeff⁻¹, by rw [hq₀, mul_comm]⟩
    have hq2 : q * q ∣ p * q := by
      have h1 : q * q ∣ q₀ * q₀ := mul_dvd_mul hq_dvd_q₀ hq_dvd_q₀
      rw [hf, Matrix.charpoly_toLin', hpq] at hdvd2
      exact h1.trans hdvd2
    have hqp : q ∣ p := by
      obtain ⟨c, hc⟩ := hq2
      refine ⟨c, ?_⟩
      have h' : (p - q * c) * q = 0 := by linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hqirr.ne_zero)
    exact hqirr.not_isUnit (hcop.isUnit_of_dvd' hqp dvd_rfl)

end KrylovCoprime

end PisotSpec.RootArithmetic
