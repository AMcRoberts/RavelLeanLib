import Foundations.Substitutions.Dynamics.OrderedSignatureNoErasure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Normal.Basic
import Foundations.Substitutions.Dynamics.PisotExteriorExclusion

/-! The spectral content forced by a bounded difference between a
balanced pair and its reversal. All tensor powers use original counts. -/

namespace Foundations.Substitutions.Dynamics.SubstitutionMagnus

open Foundations.WordSubstitution Matrix Finset Polynomial

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
theorem wordTensor_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (M : Matrix A A R) (d : ℕ) :
    (wordTensor M d).map φ = wordTensor (M.map φ) d := by
  ext i j
  simp [wordTensor, map_prod]

omit [Fintype A] in
theorem wordTensor_diagonal {K : Type*} [Field K] (roots : A → K) (d : ℕ) :
    wordTensor (diagonal roots) d = diagonal (fun u : Fin d → A => ∏ i, roots (u i)) := by
  ext u v
  by_cases same : u = v
  · subst v
    simp [wordTensor]
  · obtain ⟨i, different⟩ : ∃ i, u i ≠ v i := by
      by_contra! all
      exact same (funext all)
    have zero : diagonal roots (u i) (v i) = 0 := Matrix.diagonal_apply_ne _ different
    have prodZero : (∏ j, diagonal roots (u j) (v j)) = 0 :=
      Finset.prod_eq_zero (mem_univ i) zero
    rw [wordTensor, prodZero, Matrix.diagonal_apply_ne _ same]

/-- A fixed vector of a positive power of the tensor forces an actual
root of unity among its eigenvalue products. -/
theorem periodic_tensor_forces_root_product {K : Type*} [Field K]
    (M W : Matrix A A K) (roots : A → K)
    (basis : W.det ≠ 0) (row : W * M = diagonal roots * W)
    (d p : ℕ) (f : (Fin d → A) → K) (nonzero : f ≠ 0)
    (fixed : wordTensor M d ^ p *ᵥ f = f) :
    ∃ u : Fin d → A, (∏ i, roots (u i)) ^ p = 1 := by
  let D := diagonal (fun u : Fin d → A => ∏ i, roots (u i))
  let B := wordTensor M d
  let U := wordTensor W d
  have one : U * B = D * U := by
    rw [← wordTensor_mul, row, wordTensor_mul, wordTensor_diagonal]
  have transport (r : ℕ) : U * B ^ r = D ^ r * U := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ' B, ← Matrix.mul_assoc, one, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
        ← pow_succ' D]
  have image : D ^ p *ᵥ (U *ᵥ f) = U *ᵥ f := by
    rw [mulVec_mulVec, ← transport p, ← mulVec_mulVec, fixed]
  have survives : U *ᵥ f ≠ 0 := by
    intro erased
    apply nonzero
    apply wordTensor_mulVec_injective W basis d
    simpa only [mulVec_zero] using erased
  obtain ⟨u, signal⟩ : ∃ u, (U *ᵥ f) u ≠ 0 := by
    by_contra! all
    exact survives (funext all)
  refine ⟨u, mul_right_cancel₀ signal ?_⟩
  have entry := congrFun image u
  simpa only [D, diagonal_pow, mulVec_diagonal, Pi.pow_apply, one_mul] using entry

/-- The tensor of a diagonalizable original action has no generalized
periodic vectors beyond its periodic vectors. In particular a Jordan
drift of the child-count transfer cannot survive on the signature. -/
theorem tensor_generalized_periodic_is_periodic {K : Type*} [Field K]
    (M W : Matrix A A K) (r : A → K)
    (basis : W.det ≠ 0) (row : W * M = diagonal r * W)
    (d p k : ℕ) (f : (Fin d → A) → K)
    (annihilation : (wordTensor M d ^ p - 1) ^ k *ᵥ f = 0) :
    wordTensor M d ^ p *ᵥ f = f := by
  let B := wordTensor M d
  let U := wordTensor W d
  let eigen (u : Fin d → A) := ∏ i, r (u i)
  let D := diagonal eigen
  have inter : D * U = U * B := by
    symm
    rw [← wordTensor_mul, row, wordTensor_mul, wordTensor_diagonal]
  have transport := intertwining_period_difference_powers D U B inter p k
  have image : (D ^ p - 1) ^ k *ᵥ (U *ᵥ f) = 0 := by
    rw [mulVec_mulVec, transport, ← mulVec_mulVec, annihilation, mulVec_zero]
  have diagEq : D ^ p - 1 = diagonal (fun u => (eigen u) ^ p - 1) := by
    rw [show D = diagonal eigen from rfl, diagonal_pow, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    rfl
  have periodic : D ^ p *ᵥ (U *ᵥ f) = U *ᵥ f := by
    funext u
    have coordinate := congrFun image u
    rw [diagEq, diagonal_pow, mulVec_diagonal, Pi.pow_apply] at coordinate
    change ((eigen u) ^ p - 1) ^ k * (U *ᵥ f) u = 0 at coordinate
    have one : (eigen u) ^ p * (U *ᵥ f) u = (U *ᵥ f) u := by
      by_cases survives : (U *ᵥ f) u = 0
      · simp [survives]
      · have erased := (mul_eq_zero.mp coordinate).resolve_right survives
        by_contra failure
        have ne : (eigen u) ^ p - 1 ≠ 0 := by
          intro zero
          exact failure (by rw [sub_eq_zero.mp zero, one_mul])
        exact (pow_ne_zero k ne) erased
    simpa only [D, diagonal_pow, mulVec_diagonal, Pi.pow_apply] using one
  apply wordTensor_mulVec_injective W basis d
  change U *ᵥ (B ^ p *ᵥ f) = U *ᵥ f
  rw [mulVec_mulVec, ← intertwining_powers D U B inter p, ← mulVec_mulVec, periodic]

open scoped IntermediateField

theorem incidence_root_norm_power {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (M : Matrix A A ℤ) (a : K)
    (irreducible : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (split : ((M.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)
    (root : Polynomial.aeval a (M.charpoly.map (Int.castRingHom ℚ)) = 0) :
    Algebra.norm ℚ a = ((M.det : ℤ) : ℚ) ^ Module.finrank ℚ⟮a⟯ K := by
  let P := M.charpoly.map (Int.castRingHom ℚ)
  have minimal : minpoly ℚ a = P :=
    (minpoly.eq_of_irreducible_of_monic irreducible root (M.charpoly_monic.map _)).symm
  have hmap : (M.map (Int.castRingHom K)).charpoly = P.map (algebraMap ℚ K) := by
    dsimp only [P]
    rw [Matrix.charpoly_map, Polynomial.map_map]
    congr 1
    ext z
    simp
  have hsplit : ((minpoly ℚ a).map (algebraMap ℚ K)).Splits := by rwa [minimal]
  have rootsProduct : ((minpoly ℚ a).aroots K).prod = ((M.det : ℤ) : K) := by
    change ((minpoly ℚ a).map (algebraMap ℚ K)).roots.prod = _
    have splitsNative : (M.map (Int.castRingHom K)).charpoly.Splits := by rwa [hmap]
    rw [minimal, ← hmap, ← Matrix.det_eq_prod_roots_charpoly_of_splits splitsNative]
    exact ((Int.castRingHom K).map_det M).symm
  apply (algebraMap ℚ K).injective
  rw [Algebra.norm_eq_prod_roots K hsplit, map_pow, rootsProduct]
  simp

/-- Each root of the same irreducible nonunit incidence polynomial has
absolute norm greater than one in any finite field splitting it. -/
theorem nonunit_incidence_root_norm_gt_one {K : Type*} [Field K]
    [Algebra ℚ K] [FiniteDimensional ℚ K] (M : Matrix A A ℤ) (a : K)
    (irreducible : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (split : ((M.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)
    (root : Polynomial.aeval a (M.charpoly.map (Int.castRingHom ℚ)) = 0)
    (nonunit : (1 : ℤ) < |M.det|) :
    (1 : ℚ) < |Algebra.norm ℚ a| := by
  rw [incidence_root_norm_power M a irreducible split root, abs_pow]
  have castGreater : (1 : ℚ) < |((M.det : ℤ) : ℚ)| := by exact_mod_cast nonunit
  exact one_lt_pow₀ castGreater (Module.finrank_pos.ne')

theorem no_root_of_unity_product_of_nonunit_incidence {K : Type*} [Field K]
    [Algebra ℚ K] [FiniteDimensional ℚ K] (M : Matrix A A ℤ) (r : A → K)
    (irreducible : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (split : ((M.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)
    (roots : ∀ a, Polynomial.aeval (r a) (M.charpoly.map (Int.castRingHom ℚ)) = 0)
    (nonunit : (1 : ℤ) < |M.det|) {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (u : Fin d → A) :
    (∏ i, r (u i)) ^ p ≠ 1 := by
  have base : ∀ i : Fin d, (1 : ℚ) < |Algebra.norm ℚ (r (u i))| := fun i =>
    nonunit_incidence_root_norm_gt_one M (r (u i)) irreducible split (roots (u i)) nonunit
  have hnorm : (1 : ℚ) < |Algebra.norm ℚ (∏ i, r (u i))| := by
    rw [map_prod, Finset.abs_prod]
    have less := Finset.prod_lt_prod (s := (univ : Finset (Fin d))) (f := fun _ => (1 : ℚ))
      (fun _ _ => zero_lt_one) (fun i _ => (base i).le)
      ⟨⟨0, hd⟩, mem_univ _, base _⟩
    simpa only [prod_const_one] using less
  intro relation
  have power := congrArg (fun z : K => |Algebra.norm ℚ z|) relation
  simp only [map_pow, map_one, abs_pow, abs_one] at power
  exact (one_lt_pow₀ hnorm hp.ne').ne' power

/-- Recover the full original spectrum in a splitting field. No
restriction on the determinant other than in the later nonunit test. -/
theorem left_eigenrows_of_irreducible_splitting {K : Type*} [Field K]
    [Algebra ℚ K] (M : Matrix A A ℤ)
    (irreducible : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (split : ((M.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits) :
    ∃ (W : Matrix A A K) (r : A → K), W.det ≠ 0 ∧
      W * M.map (Int.castRingHom K) = diagonal r * W ∧
      Function.Injective r ∧
      (∀ x : K, Polynomial.aeval x (M.charpoly.map (Int.castRingHom ℚ)) = 0 ↔ ∃ a, r a = x) := by
  classical
  let N := M.map (Int.castRingHom K)
  have charpoly : N.charpoly = (M.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) := by
    dsimp only [N]
    rw [Matrix.charpoly_map, Polynomial.map_map]
    congr 1
    ext z
    simp
  have splitN : N.charpoly.Splits := charpoly ▸ split
  have simple : N.charpoly.Separable := by
    rw [charpoly]
    exact (PerfectField.separable_of_irreducible irreducible).map
  let S := N.charpoly.roots.toFinset
  have size : S.card = Fintype.card A := by
    dsimp only [S]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots simple),
      splits_iff_card_roots.1 splitN, Matrix.charpoly_natDegree_eq_dim]
  let indices : A ≃ S := Fintype.equivOfCardEq ((Fintype.card_coe S).trans size).symm
  let r (a : A) : K := (indices a).val
  have injective : Function.Injective r := fun a b h =>
    indices.injective (Subtype.ext h)
  have root (a : A) : N.charpoly.IsRoot (r a) :=
    (mem_roots N.charpoly_monic.ne_zero).1 (Multiset.mem_toFinset.1 (indices a).property)
  have vectors (a : A) : ∃ v : A → K, v ≠ 0 ∧ Nᵀ *ᵥ v = r a • v := by
    have detZero : ((scalar A (r a)) - Nᵀ).det = 0 := by
      rw [← eval_charpoly, Matrix.charpoly_transpose]
      exact root a
    obtain ⟨v, nonzero, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 detZero
    rw [sub_mulVec, sub_eq_zero] at eq
    refine ⟨v, nonzero, eq.symm.trans ?_⟩
    ext b
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  choose v nonzero hv using vectors
  let W : Matrix A A K := Matrix.of v
  have independent : LinearIndependent K v := by
    apply Module.End.eigenvectors_linearIndependent' (Matrix.toLin' Nᵀ) r injective
    intro a
    exact ⟨by
      apply Module.End.mem_eigenspace_iff.mpr
      exact hv a, nonzero a⟩
  have detW : W.det ≠ 0 := by
    have rows : LinearIndependent K W.row := independent
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det W).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp rows))
  refine ⟨W, r, detW, ?_, injective, ?_⟩
  · ext a b
    rw [Matrix.diagonal_mul]
    have entry := congrFun (hv a) b
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, W, N, mul_comm] using entry
  · intro x
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← charpoly]
    constructor
    · intro rootX
      have membership : x ∈ S := Multiset.mem_toFinset.mpr
        ((mem_roots N.charpoly_monic.ne_zero).mpr rootX)
      obtain ⟨a, eq⟩ := indices.surjective ⟨x,membership⟩
      exact ⟨a, congrArg Subtype.val eq⟩
    · rintro ⟨a, rfl⟩
      exact root a

theorem eigenrows_product_eq_incidence_det {K : Type*} [Field K] (M : Matrix A A ℤ)
    (W : Matrix A A K) (r : A → K) (basis : W.det ≠ 0)
    (equation : W * M.map (Int.castRingHom K) = diagonal r * W) :
    (∏ a, r a) = (M.det : K) := by
  have determinant := congrArg Matrix.det equation
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at determinant
  have castDet : (M.map (Int.castRingHom K)).det = (M.det : K) :=
    ((Int.castRingHom K).map_det M).symm
  rw [castDet, mul_comm W.det] at determinant
  exact (mul_right_cancel₀ basis determinant).symm

private theorem periodic_wordTensor_splitting_product {K : Type*} [Field K] [Algebra ℚ K]
    (M : Matrix A A ℤ) (irr : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (split : ((M.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)
    {d p : ℕ} (f : (Fin d → A) → ℤ) (different : f ≠ 0)
    (fixed : wordTensor M d ^ p *ᵥ f = f) :
    ∃ (r : A → K) (u : Fin d → A),
      Function.Injective r ∧
      (∀ x : K, Polynomial.aeval x (M.charpoly.map (Int.castRingHom ℚ)) = 0 ↔ ∃ a, r a = x) ∧
      (∏ a, r a) = (M.det : K) ∧ (∏ i, r (u i)) ^ p = 1 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨W, r, basis, equation, injective, roots⟩ :=
    left_eigenrows_of_irreducible_splitting M irr split
  let cast := Int.castRingHom K
  let g : (Fin d → A) → K := fun u => cast (f u)
  have nonzero : g ≠ 0 := by
    intro zero
    apply different
    funext u
    have eq := congrFun zero u
    change (f u : K) = 0 at eq
    change f u = 0
    exact_mod_cast eq
  have fixedK : wordTensor (M.map cast) d ^ p *ᵥ g = g := by
    funext u
    have mapFixed := congrArg (fun v : (Fin d → A) → ℤ => cast (v u)) fixed
    rw [RingHom.map_mulVec, Matrix.map_pow, wordTensor_map] at mapFixed
    exact mapFixed
  obtain ⟨u, eigen⟩ := periodic_tensor_forces_root_product (M.map cast) W r basis equation
    d p g nonzero fixedK
  exact ⟨r, u, injective, roots, eigenrows_product_eq_incidence_det M W r basis equation, eigen⟩

theorem irreducible_tensor_generalized_periodic_is_periodic (M : Matrix A A ℤ)
    (irr : Irreducible (M.charpoly.map (Int.castRingHom ℚ))) (d p k : ℕ)
    (f : (Fin d → A) → ℤ)
    (annihilation : (wordTensor M d ^ p - 1) ^ k *ᵥ f = 0) :
    wordTensor M d ^ p *ᵥ f = f := by
  let P := M.charpoly.map (Int.castRingHom ℚ)
  let K := P.SplittingField
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let cast := Int.castRingHom K
  let g : (Fin d → A) → K := cast ∘ f
  have split : (P.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits P
  obtain ⟨W, r, invertible, row, _, _⟩ := left_eigenrows_of_irreducible_splitting M irr split
  have mapDifference : (wordTensor M d ^ p - 1).map cast = wordTensor (M.map cast) d ^ p - 1 := by
    rw [← wordTensor_map, ← Matrix.map_pow]
    ext i j
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply]
  have mapped : (wordTensor (M.map cast) d ^ p - 1) ^ k *ᵥ g = 0 := by
    funext u
    have e := congrArg (fun v : (Fin d → A) → ℤ => cast (v u)) annihilation
    rw [RingHom.map_mulVec, Matrix.map_pow, mapDifference] at e
    change (((wordTensor (M.map cast) d ^ p - 1) ^ k) *ᵥ (cast ∘ f)) u = 0
    exact e.trans (map_zero cast)
  have fixed := tensor_generalized_periodic_is_periodic (M.map cast) W r invertible row d p k g mapped
  funext u
  have e := congrFun fixed u
  rw [← wordTensor_map, ← Matrix.map_pow] at e
  change (((wordTensor M d ^ p).map cast) *ᵥ (cast ∘ f)) u = cast (f u) at e
  rw [← RingHom.map_mulVec] at e
  exact (Int.cast_injective : Function.Injective (fun z : ℤ => (z : K))) e

/-- Irreducible nonunit original incidence rules out a periodic
nonzero signature at every positive degree without a degree cutoff. -/
theorem nonunit_irreducible_tensor_has_no_periodic_vector (M : Matrix A A ℤ)
    (irreducible : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (nonunit : (1 : ℤ) < |M.det|) {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (f : (Fin d → A) → ℤ) (fixed : wordTensor M d ^ p *ᵥ f = f) :
    f = 0 := by
  classical
  let P := M.charpoly.map (Int.castRingHom ℚ)
  let K := P.SplittingField
  have split : (P.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits P
  by_contra different
  obtain ⟨r, u, _, roots, _, eigen⟩ :=
    periodic_wordTensor_splitting_product M irreducible split f different fixed
  exact no_root_of_unity_product_of_nonunit_incidence M r irreducible split
    (fun a => (roots _).mpr ⟨a,rfl⟩) nonunit hd hp u eigen

/-- Across a Pisot conjugate set, a periodic tensor monomial can only
use the same number of copies of every root. This applies at every
degree, including in the unit case where such a product can occur. -/
theorem periodic_pisot_product_equal_powers {K : Type*} [Field K] [Algebra ℚ K] [Normal ℚ K]
    (r : A → K) (place : K →+* ℂ) (perron : A) (exponents : A → ℕ)
    (injective : Function.Injective r) (alg : IsAlgebraic ℚ (r perron))
    (roots : ∀ x : K, Polynomial.aeval x (minpoly ℚ (r perron)) = 0 ↔ ∃ i, r i = x)
    (nonzero : ∀ i, r i ≠ 0)
    (stable : ∀ i, i ≠ perron → ‖place (r i)‖ < 1)
    (norm_ge : 1 ≤ ∏ i, ‖place (r i)‖) {p : ℕ} (hp : 0 < p)
    (period : (∏ i, r i ^ exponents i) ^ p = 1) :
    ∃ m : ℕ, ∀ i, exponents i = m := by
  classical
  let c (i : A) : ℤ := (exponents i : ℤ)
  let l (i : A) : ℝ := Real.log ‖place (r i)‖
  have pos (i : A) : 0 < ‖place (r i)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff place place.injective).mpr (nonzero i))
  have stable' (i : A) (ne : i ≠ perron) : l i < 0 := Real.log_neg (pos i) (stable i ne)
  have norm_ge' : 0 ≤ ∑ i, l i := by
    dsimp only [l]
    rw [← Real.log_prod (fun i _ => (pos i).ne')]
    exact Real.log_nonneg norm_ge
  have relation : ∀ j : A, ∃ g : Equiv.Perm A, g j = perron ∧
      ∑ i, (c i : ℝ) * l (g i) = 0 := by
    intro j
    obtain ⟨tau, g, hg, perm⟩ := Foundations.Substitutions.Dynamics.PisotExteriorExclusion.pisot_root_permutation
      r perron j injective alg roots
    refine ⟨g, hg, ?_⟩
    have repeated : (∏ i, r (g i) ^ exponents i) ^ p = 1 := by
      simp_rw [perm, ← map_pow, ← map_prod, ← map_pow, period, map_one]
    have logged := congrArg (fun z : K => Real.log ‖place z‖) repeated
    simp only [map_pow, map_prod, norm_pow, norm_prod, map_one, norm_one, Real.log_one,
      Real.log_pow] at logged
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (pos (g i)).ne')] at logged
    simp only [Real.log_pow] at logged
    have ppos : 0 < (p : ℝ) := by exact_mod_cast hp
    have zero := (mul_eq_zero.mp logged).resolve_left ppos.ne'
    simpa only [c, l, Int.cast_natCast] using zero
  obtain ⟨m, hm, _⟩ :=
    Foundations.Substitutions.Dynamics.PisotExteriorExclusion.pisot_resonance_of_conjugate_relations
      c l perron (sum_nonneg (fun i _ => Int.natCast_nonneg (exponents i))) stable' norm_ge' relation
  have hm_nonneg : 0 ≤ m := by
    rw [← hm perron]
    exact Int.natCast_nonneg _
  refine ⟨m.toNat, fun i => ?_⟩
  have eq := hm i
  dsimp only [c] at eq
  exact_mod_cast eq.trans (Int.toNat_of_nonneg hm_nonneg).symm

/-- Identify the expanding place and the exact product of conjugate
magnitudes from the original Pisot characteristic polynomial. -/
theorem pisot_splitting_root_data {K : Type*} [Field K] [Algebra ℚ K]
    (M : Matrix A A ℤ) {β : ℝ} (pisot : PisotSpec.IsPisotPoly M.charpoly β)
    (irreducible : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (det : M.det ≠ 0)
    (split : ((M.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits)
    (r : A → K) (inj : Function.Injective r)
    (roots : ∀ x : K, Polynomial.aeval x (M.charpoly.map (Int.castRingHom ℚ)) = 0 ↔ ∃ a, r a = x)
    (determinant : (∏ a, r a) = (M.det : K)) (place : K →ₐ[ℚ] ℂ) :
    ∃ perron, place (r perron) = (β : ℂ) ∧
      (∀ x : K, Polynomial.aeval x (minpoly ℚ (r perron)) = 0 ↔ ∃ a, r a = x) ∧
      (∀ i, r i ≠ 0) ∧ (∀ i, i ≠ perron → ‖place (r i)‖ < 1) ∧
      (∏ i, ‖place (r i)‖) = |(M.det : ℝ)| := by
  classical
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let P := M.charpoly.map (Int.castRingHom ℚ)
  have monic : P.Monic := M.charpoly_monic.map _
  have commute : place.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext q
    exact place.commutes q
  have changeMap : (P.map (algebraMap ℚ K)).map place.toRingHom =
      M.charpoly.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map, commute]
    dsimp only [P]
    rw [Polynomial.map_map]
    congr 1
  have evalComm (z : K) : ((P.map (algebraMap ℚ K)).map place.toRingHom).eval (place z) =
      place (Polynomial.aeval z P) := by
    rw [Polynomial.map_map, commute, Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_algHom_apply]
  have rootβ : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
    by_contra failure
    have simple := pisot.2.2.1
    rw [rootMultiplicity_eq_zero failure] at simple
    omega
  rw [← changeMap] at rootβ
  have belongs := split.mem_range_of_isRoot (monic.map _).ne_zero rootβ
  obtain ⟨root, atβ⟩ := belongs
  have rootK : Polynomial.aeval root P = 0 := by
    apply place.injective
    have mapped := rootβ
    change ((P.map (algebraMap ℚ K)).map place.toRingHom).eval (β : ℂ) = 0 at mapped
    rw [← atβ] at mapped
    change ((P.map (algebraMap ℚ K)).map place.toRingHom).eval (place root) = 0 at mapped
    rw [evalComm] at mapped
    change place (Polynomial.aeval root P) = place 0
    exact mapped.trans (map_zero place).symm
  obtain ⟨perron, atRoot⟩ := (roots root).mp rootK
  have perronVal : place (r perron) = (β : ℂ) := by rw [atRoot]; exact atβ
  have minimal : minpoly ℚ (r perron) = P :=
    (minpoly.eq_of_irreducible_of_monic irreducible ((roots _).mpr ⟨perron,rfl⟩) monic).symm
  have poweredRoots : ∀ x : K, Polynomial.aeval x (minpoly ℚ (r perron)) = 0 ↔ ∃ a, r a = x := by
    rw [minimal]
    exact roots
  have ne (i : A) : r i ≠ 0 := by
    intro zero
    have zeros : ∏ j, r j = 0 := Finset.prod_eq_zero (mem_univ i) zero
    rw [determinant] at zeros
    exact det (by exact_mod_cast zeros)
  have contracting (i : A) (notPerron : i ≠ perron) : ‖place (r i)‖ < 1 := by
    have zr := (roots _).mpr ⟨i,rfl⟩
    have inRoots : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot (place (r i)) := by
      rw [← changeMap]
      change ((P.map (algebraMap ℚ K)).map place.toRingHom).eval (place (r i)) = 0
      rw [evalComm]
      exact congrArg place zr |>.trans (map_zero _)
    apply pisot.2.2.2 _ ((mem_roots (M.charpoly_monic.map _).ne_zero).mpr inRoots)
    intro eq
    exact notPerron (inj (place.injective (eq.trans perronVal.symm)))
  have normEq : (∏ i, ‖place (r i)‖) = |(M.det : ℝ)| := by
    rw [← norm_prod, ← map_prod, determinant, map_intCast, Complex.norm_intCast]
  exact ⟨perron, perronVal, poweredRoots, ne, contracting, normEq⟩

/-- A periodic order signal for a nonsingular irreducible Pisot
incidence has degree a multiple of the original alphabet size.
In the unit case this still excludes every intervening degree. -/
theorem pisot_periodic_tensor_degree_dvd (M : Matrix A A ℤ) {β : ℝ}
    (pisot : PisotSpec.IsPisotPoly M.charpoly β)
    (irreducible : Irreducible (M.charpoly.map (Int.castRingHom ℚ)))
    (det : M.det ≠ 0) {d p : ℕ} (hp : 0 < p)
    (f : (Fin d → A) → ℤ) (different : f ≠ 0)
    (fixed : wordTensor M d ^ p *ᵥ f = f) :
    Fintype.card A ∣ d := by
  classical
  let P := M.charpoly.map (Int.castRingHom ℚ)
  let K := P.SplittingField
  letI : Normal ℚ K := Polynomial.SplittingField.instNormal P
  let place : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have split : (P.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits P
  obtain ⟨r, u, inj, roots, determinant, eigen⟩ :=
    periodic_wordTensor_splitting_product M irreducible split f different fixed
  obtain ⟨perron, _, poweredRoots, ne, contracting, normEq⟩ :=
    pisot_splitting_root_data M pisot irreducible det split r inj roots determinant place
  have norm_ge : 1 ≤ ∏ i, ‖place (r i)‖ := by
    rw [normEq]
    exact_mod_cast Int.one_le_abs det
  let weight (a : A) := Fintype.card {i : Fin d // u i = a}
  have group : (∏ a, r a ^ weight a) = ∏ i, r (u i) := by
    classical
    simpa only [weight, Finset.prod_const, Finset.card_univ] using (Fintype.prod_fiberwise' u r)
  have counts : (∑ a, weight a) = d := by
    simpa only [weight, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, Nat.cast_id] using (Fintype.sum_fiberwise' u (fun _ => (1 : ℕ)))
  have alg : IsAlgebraic ℚ (r perron) := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨m, same⟩ := periodic_pisot_product_equal_powers r place.toRingHom perron weight
    inj alg poweredRoots ne contracting norm_ge hp (by rwa [group])
  have total : Fintype.card A * m = d := by simpa [same, sum_const, nsmul_eq_mul] using counts
  exact ⟨m,total.symm⟩

/-- Polynomially drifting reversal differences still force a periodic
leading tensor. The condition allows any transient and any multiplicity
of roots of unity in the reversal part of the child transfer. -/
theorem annihilated_reversal_contrasts_force_periodic_tensor {V : Type*} [Fintype V]
    [DecidableEq V] (σ : Substitution A)
    (irr : Irreducible ((Matrix.of fun a b : A => ((σ b).count a : ℤ)).charpoly.map
      (Int.castRingHom ℚ)))
    (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (x y : V → List A) (children : V → List V)
    (plus : ∀ s, substituteWord σ (x s) = (children s).flatMap x)
    (minus : ∀ s, substituteWord σ (y s) = (children s).flatMap y)
    (reversed : let C := Matrix.of (fun s t : V => ((children t).count s : ℤ))
      ∀ s, ∃ (t : V) (delay p k : ℕ), x s = y t ∧ y s = x t ∧ 0 < p ∧
        C ^ delay *ᵥ ((C ^ p - 1) ^ k *ᵥ (Pi.single s 1 - Pi.single t 1)) = 0)
    (different : ∃ s, x s ≠ y s) :
    ∃ (d p : ℕ) (f : (Fin d → A) → ℤ),
      0 < d ∧ 0 < p ∧ f ≠ 0 ∧ (tensorBlock σ d) ^ p *ᵥ f = f ∧
      (∀ s q, q.length < d → (terms (x s)).count q = (terms (y s)).count q) ∧
      ∃ s q, q.length = d ∧ (terms (x s)).count q ≠ (terms (y s)).count q := by
  obtain ⟨d, s, q, hd, qlen, signal, lower⟩ := first_detected_family_degree x y different
  obtain ⟨t, delay, p, k, xs, ys, hp, nil⟩ := reversed s
  let H := leadingSignatureMatrix x y d
  let contrast : V → ℤ := Pi.single s 1 - Pi.single t 1
  let f := H *ᵥ contrast
  have fsignal : f ≠ 0 := by
    intro noSignal
    let atOrder (i : Fin d) : A := q[Fin.cast qlen.symm i]
    have word : List.ofFn atOrder = q := by
      unfold atOrder
      subst d
      simp
    have entry := congrFun noSignal atOrder
    change (H *ᵥ (Pi.single s 1 - Pi.single t 1)) atOrder = 0 at entry
    rw [mulVec_sub, mulVec_single_one, mulVec_single_one, Pi.sub_apply] at entry
    change leadingSignatureMatrix x y d atOrder s -
      leadingSignatureMatrix x y d atOrder t = 0 at entry
    simp only [leadingSignatureMatrix, ← xs, ← ys, word] at entry
    have eq : ((terms (x s)).count q : ℤ) = (terms (y s)).count q := by linarith
    exact signal (by exact_mod_cast eq)
  have generalized : ((tensorBlock σ d) ^ p - 1) ^ k *ᵥ f = 0 :=
    reversal_difference_annihilator_transports σ det x y children d plus minus lower
      contrast delay p k nil
  have periodic : (tensorBlock σ d) ^ p *ᵥ f = f :=
    irreducible_tensor_generalized_periodic_is_periodic
      (Matrix.of fun a b : A => ((σ b).count a : ℤ)) irr d p k f generalized
  exact ⟨d,p,f,hd,hp,fsignal,periodic,lower,s,q,qlen,signal⟩

/-- Bounded reversed-pair contrasts exclude a nontrivial balanced
family for irreducible nonunit incidence, even if they never merge. -/
theorem nonunit_balanced_family_excluded_by_bounded_reversal {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Substitution A)
    (irreducible : Irreducible ((Matrix.of fun a b : A => ((σ b).count a : ℤ)).charpoly.map
      (Int.castRingHom ℚ)))
    (nonunit : (1 : ℤ) < |(Matrix.of fun a b : A => ((σ b).count a : ℤ)).det|)
    (x y : V → List A) (children : V → List V)
    (plus : ∀ s, substituteWord σ (x s) = (children s).flatMap x)
    (minus : ∀ s, substituteWord σ (y s) = (children s).flatMap y)
    (reversed : ∀ s, ∃ t, x s = y t ∧ y s = x t ∧
      (Set.range (fun r : ℕ => fun v =>
        (Matrix.of (fun u w : V => ((children w).count u : ℤ)) ^ r) v s -
        (Matrix.of (fun u w : V => ((children w).count u : ℤ)) ^ r) v t)).Finite) :
    ∀ s, x s = y s := by
  by_contra! different
  let M : Matrix A A ℤ := Matrix.of fun a b => ((σ b).count a : ℤ)
  have det : M.det ≠ 0 := by
    intro zero
    change (1 : ℤ) < |M.det| at nonunit
    rw [zero, abs_zero] at nonunit
    omega
  obtain ⟨d, p, f, hd, hp, nonzero, fixed, _, _⟩ :=
    finite_reversal_contrasts_force_periodic_tensor σ det x y children plus minus reversed different
  exact nonzero (nonunit_irreducible_tensor_has_no_periodic_vector M irreducible nonunit hd hp f fixed)

open Foundations.Substitutions.Dynamics.BalancedEnumeration
open Foundations.Substitutions.Dynamics.CoincidenceObstruction

/-- For the actual earliest-cut decomposition, a closed family with
bounded reversal contrasts must be coincident in the original
irreducible nonunit case. -/
theorem actual_nonunit_balanced_family_excluded_by_bounded_reversal (σ : Substitution A)
    (irreducible : Irreducible ((Matrix.of fun a b : A => ((σ b).count a : ℤ)).charpoly.map
      (Int.castRingHom ℚ)))
    (nonunit : (1 : ℤ) < |(Matrix.of fun a b : A => ((σ b).count a : ℤ)).det|)
    (T : Finset (List A × List A))
    (closed : ∀ s ∈ T, ∀ t ∈ reducePair (substituteWord σ s.1) (substituteWord σ s.2), t ∈ T)
    (balanced : ∀ s ∈ T, ParikhEquivalent s.1 s.2)
    (reversed : let C := Matrix.of (fun u p : T =>
        (@List.count T instBEqOfDecidableEq u (actualBalancedChildren σ T closed p) : ℤ))
      ∀ s : T, ∃ t : T, s.val.1 = t.val.2 ∧ s.val.2 = t.val.1 ∧
        (Set.range (fun r : ℕ => fun v : T => (C ^ r) v s - (C ^ r) v t)).Finite) :
    ∀ s ∈ T, s.1 = s.2 := by
  intro s hs
  exact nonunit_balanced_family_excluded_by_bounded_reversal σ irreducible nonunit
    (fun u : T => u.val.1) (fun u : T => u.val.2) (actualBalancedChildren σ T closed)
    (fun v => (actualBalancedChildren_reconstruct σ T closed balanced v).1.symm)
    (fun v => (actualBalancedChildren_reconstruct σ T closed balanced v).2.symm)
    reversed ⟨s,hs⟩

/-- Bounded reversal contrasts force the first detected order of an
actual nontrivial balanced family to be a multiple of the alphabet
size. The test is usable for unit sources without bounding the words. -/
theorem actual_pisot_bounded_reversal_first_degree (σ : Substitution A) {β : ℝ}
    (pisot : PisotSpec.IsPisotPoly (Matrix.of fun a b : A => ((σ b).count a : ℤ)).charpoly β)
    (irreducible : Irreducible ((Matrix.of fun a b : A => ((σ b).count a : ℤ)).charpoly.map
      (Int.castRingHom ℚ)))
    (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (T : Finset (List A × List A))
    (closed : ∀ s ∈ T, ∀ t ∈ reducePair (substituteWord σ s.1) (substituteWord σ s.2), t ∈ T)
    (balanced : ∀ s ∈ T, ParikhEquivalent s.1 s.2)
    (reversed : let C := Matrix.of (fun u p : T =>
        (@List.count T instBEqOfDecidableEq u (actualBalancedChildren σ T closed p) : ℤ))
      ∀ s : T, ∃ t : T, s.val.1 = t.val.2 ∧ s.val.2 = t.val.1 ∧
        (Set.range (fun r : ℕ => fun v : T => (C ^ r) v s - (C ^ r) v t)).Finite)
    (different : ∃ s ∈ T, s.1 ≠ s.2) :
    ∃ d : ℕ, 0 < d ∧ Fintype.card A ∣ d ∧
      (∀ s ∈ T, ∀ q : List A, q.length < d → (terms s.1).count q = (terms s.2).count q) ∧
      ∃ s ∈ T, ∃ q : List A, q.length = d ∧ (terms s.1).count q ≠ (terms s.2).count q := by
  obtain ⟨s, hs, ne⟩ := different
  obtain ⟨d, p, f, hd, hp, signal, fixed, lower, t, q, length, read⟩ :=
    finite_reversal_contrasts_force_periodic_tensor σ det
      (fun u : T => u.val.1) (fun u : T => u.val.2) (actualBalancedChildren σ T closed)
      (fun v => (actualBalancedChildren_reconstruct σ T closed balanced v).1.symm)
      (fun v => (actualBalancedChildren_reconstruct σ T closed balanced v).2.symm)
      reversed ⟨⟨s,hs⟩,ne⟩
  have degree := pisot_periodic_tensor_degree_dvd
    (Matrix.of fun a b : A => ((σ b).count a : ℤ)) pisot irreducible det hp f signal fixed
  exact ⟨d, hd, degree, fun s hs => lower ⟨s,hs⟩, t.val, t.property, q, length, read⟩

/-- For a nontrivial actual closed balanced family, eventual
polynomial drift on every reversed contrast forces a unit original
determinant and the same degree divisibility as the bounded case. -/
theorem actual_pisot_reversal_drift_forces_unit_and_degree (σ : Substitution A) {β : ℝ}
    (pisot : PisotSpec.IsPisotPoly (Matrix.of fun a b : A => ((σ b).count a : ℤ)).charpoly β)
    (irr : Irreducible ((Matrix.of fun a b : A => ((σ b).count a : ℤ)).charpoly.map
      (Int.castRingHom ℚ)))
    (det : (Matrix.of fun a b : A => ((σ b).count a : ℤ)).det ≠ 0)
    (T : Finset (List A × List A))
    (closed : ∀ s ∈ T, ∀ t ∈ reducePair (substituteWord σ s.1) (substituteWord σ s.2), t ∈ T)
    (balanced : ∀ s ∈ T, ParikhEquivalent s.1 s.2)
    (reversed : let C := Matrix.of (fun u p : T =>
        (@List.count T instBEqOfDecidableEq u (actualBalancedChildren σ T closed p) : ℤ))
      ∀ s : T, ∃ (t : T) (delay p k : ℕ), s.val.1 = t.val.2 ∧ s.val.2 = t.val.1 ∧ 0 < p ∧
        C ^ delay *ᵥ ((C ^ p - 1) ^ k *ᵥ (Pi.single s 1 - Pi.single t 1)) = 0)
    (different : ∃ s ∈ T, s.1 ≠ s.2) :
    |(Matrix.of fun a b : A => ((σ b).count a : ℤ)).det| = 1 ∧
      ∃ d : ℕ, 0 < d ∧ Fintype.card A ∣ d ∧
        (∀ s ∈ T, ∀ q : List A, q.length < d → (terms s.1).count q = (terms s.2).count q) ∧
        ∃ s ∈ T, ∃ q : List A, q.length = d ∧ (terms s.1).count q ≠ (terms s.2).count q := by
  obtain ⟨s, hs, ne⟩ := different
  obtain ⟨d, p, f, hd, hp, nonzero, fixed, lower, t, q, length, signal⟩ :=
    annihilated_reversal_contrasts_force_periodic_tensor σ irr det
      (fun u : T => u.val.1) (fun u : T => u.val.2) (actualBalancedChildren σ T closed)
      (fun v => (actualBalancedChildren_reconstruct σ T closed balanced v).1.symm)
      (fun v => (actualBalancedChildren_reconstruct σ T closed balanced v).2.symm)
      reversed ⟨⟨s,hs⟩,ne⟩
  let M : Matrix A A ℤ := Matrix.of fun a b => ((σ b).count a : ℤ)
  have degree := pisot_periodic_tensor_degree_dvd M pisot irr det hp f nonzero fixed
  have unit : |M.det| = 1 := by
    apply le_antisymm _ (Int.one_le_abs det)
    by_contra! nonunit
    exact nonzero (nonunit_irreducible_tensor_has_no_periodic_vector M irr nonunit hd hp f fixed)
  exact ⟨unit,d,hd,degree,fun s hs => lower ⟨s,hs⟩,t.val,t.property,q,length,signal⟩

end Foundations.Substitutions.Dynamics.SubstitutionMagnus
