import Foundations.Substitutions.Dynamics.RealizedSeams
import Foundations.Substitutions.Dynamics.NilpotentAlias
import Mathlib

/-! Exact finite-place separation on the original nonunit length lattice.
Krylov determinants provide an integral modulus threshold without
choosing a number-field basis or bounding individual conjugates. -/

namespace PisotSpec.NonunitReturnSeparation

open Matrix Polynomial
open scoped BigOperators

variable {n : ℕ}

def orbitMatrix {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => ((M ^ (j : ℕ)) *ᵥ v) i

private theorem orbitMatrix_map (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    (orbitMatrix M v).map (Int.castRingHom ℚ) =
      orbitMatrix (M.map (Int.castRingHom ℚ)) (fun i => (v i : ℚ)) := by
  ext i j
  have h := RingHom.map_mulVec (Int.castRingHom ℚ) (M ^ (j : ℕ)) v i
  have mapPower : (M ^ (j : ℕ)).map (Int.castRingHom ℚ) =
      (M.map (Int.castRingHom ℚ)) ^ (j : ℕ) :=
    (Int.castRingHom ℚ).mapMatrix.map_pow M _
  rw [mapPower] at h
  exact h

/-- A nonzero integer phase of a full-degree original matrix has
a nonzero orbit determinant. -/
theorem orbit_det_ne_zero (M : Matrix (Fin n) (Fin n) ℤ)
    (irreducible : Irreducible ((M.map (Int.castRingHom ℚ)).charpoly))
    (v : Fin n → ℤ) (nonzero : v ≠ 0) : (orbitMatrix M v).det ≠ 0 := by
  classical
  intro zero
  let A := M.map (Int.castRingHom ℚ)
  let x : Fin n → ℚ := fun i => v i
  have singular : (orbitMatrix A x).det = 0 := by
    rw [← orbitMatrix_map]
    change ((Int.castRingHom ℚ).mapMatrix (orbitMatrix M v)).det = 0
    rw [← RingHom.map_det, zero, map_zero]
  obtain ⟨c,hc,kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let p : ℚ[X] := ∑ j : Fin n, monomial (j : ℕ) (c j)
  have coeff (i : Fin n) : p.coeff i = c i := by
    dsimp only [p]
    rw [finsetSum_coeff]
    simp only [coeff_monomial,Fin.val_inj]
    simp
  have hp : p ≠ 0 := by
    intro hz
    apply hc
    funext i
    simpa [hz] using (coeff i).symm
  have small : p.degree < n := by
    apply (mem_degreeLT.1 ?_)
    dsimp only [p]
    apply Submodule.sum_mem
    intro j _
    exact mem_degreeLT.2 ((degree_monomial_le (j : ℕ) (c j)).trans_lt (by exact_mod_cast j.isLt))
  have last : ¬ A.charpoly ∣ p := by
    intro divides
    have large := natDegree_le_of_dvd divides hp
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at large
    rw [degree_eq_natDegree hp] at small
    exact (not_lt_of_ge large) (by exact_mod_cast small)
  have dies : (aeval A p) *ᵥ x = 0 := by
    dsimp only [p]
    rw [map_sum, Matrix.sum_mulVec]
    funext i
    have hi := congrFun kernel i
    simpa [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, orbitMatrix, mul_comm] using hi
  obtain ⟨a,b,bezout⟩ := irreducible.coprime_iff_not_dvd.2 last
  have kills := congrArg (fun q : ℚ[X] => aeval A q *ᵥ x) bezout
  change aeval A (a * A.charpoly + b * p) *ᵥ x = aeval A (1 : ℚ[X]) *ᵥ x at kills
  simp only [map_add,map_mul,Matrix.aeval_self_charpoly,mul_zero,zero_add,map_one,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, dies, Matrix.mulVec_zero] at kills
  apply nonzero
  funext i
  have hi := congrFun kills.symm i
  change (v i : ℚ) = 0 at hi
  exact_mod_cast hi

theorem orbitMatrix_inflate (M : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (v : Fin n → ℤ) :
    orbitMatrix M ((M ^ k) *ᵥ v) = M ^ k * orbitMatrix M v := by
  ext i j
  have commutes : (M ^ (j : ℕ)) * M ^ k = M ^ k * M ^ (j : ℕ) := by
    rw [← pow_add, ← pow_add, Nat.add_comm]
  change ((M ^ (j : ℕ)) *ᵥ ((M ^ k) *ᵥ v)) i =
    ((M ^ k) *ᵥ ((M ^ (j : ℕ)) *ᵥ v)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, commutes]

/-- A sufficiently deep original-lattice congruence forces exact
zero in any envelope with a stated integral orbit-determinant bound. -/
theorem zero_of_deep_divisibility (M : Matrix (Fin n) (Fin n) ℤ)
    (irreducible : Irreducible ((M.map (Int.castRingHom ℚ)).charpoly))
    (v : Fin n → ℤ) (k : ℕ) (small : |(orbitMatrix M v).det| < |M.det| ^ k)
    (divisible : ∃ u : Fin n → ℤ, (M ^ k) *ᵥ u = v) : v = 0 := by
  by_contra nonzero
  rcases divisible with ⟨u,rfl⟩
  have hu : u ≠ 0 := by
    intro h
    exact nonzero (by simp [h])
  rw [orbitMatrix_inflate, Matrix.det_mul, Matrix.det_pow, abs_mul, abs_pow] at small
  have lower : 1 ≤ |(orbitMatrix M u).det| := by
    have positive := abs_pos.mpr (orbit_det_ne_zero M irreducible u hu)
    omega
  have ge := mul_le_mul_of_nonneg_left lower (pow_nonneg (abs_nonneg M.det) k)
  rw [mul_one] at ge
  exact (not_lt_of_ge ge) small

/-- **No infinitely divisible vector.** The only integer vector lying in every lattice `Mᵏ ℤⁿ`
is `0`. This is exactly what the deep congruence tests use. It holds for every irreducible nonunit
matrix (`noDivisible_of_irreducible`), and for reducible matrices such as `2·I` as well. -/
def NoDivisible (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ v : Fin n → ℤ, (∀ k : ℕ, ∃ u : Fin n → ℤ, (M ^ k) *ᵥ u = v) → v = 0

/-- An irreducible nonunit matrix has no infinitely divisible vector (`zero_of_deep_divisibility`). -/
theorem noDivisible_of_irreducible (M : Matrix (Fin n) (Fin n) ℤ)
    (irreducible : Irreducible ((M.map (Int.castRingHom ℚ)).charpoly))
    (nonunit : 1 < |M.det|) : NoDivisible M := by
  intro v div
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((|(orbitMatrix M v).det| : ℤ) : ℝ)
    (show (1 : ℝ) < (↑|M.det| : ℝ) by exact_mod_cast nonunit)
  exact zero_of_deep_divisibility M irreducible v k (by exact_mod_cast hk) (div k)

/-- For a fixed finite native displacement set, one modulus tests
every possible displacement for exact alignment simultaneously. The only input is that no nonzero
vector is divisible by every power of `M`. -/
theorem finite_envelope_alignment (M : Matrix (Fin n) (Fin n) ℤ)
    (deep : NoDivisible M) (S : Finset (Fin n → ℤ)) :
    ∃ k : ℕ, ∀ v ∈ S, (∃ u : Fin n → ℤ, (M ^ k) *ᵥ u = v) ↔ v = 0 := by
  classical
  have each (v : Fin n → ℤ) : ∃ k : ℕ, (∃ u : Fin n → ℤ, (M ^ k) *ᵥ u = v) → v = 0 := by
    by_cases h : ∀ k : ℕ, ∃ u : Fin n → ℤ, (M ^ k) *ᵥ u = v
    · exact ⟨0,fun _ => deep v h⟩
    · simp only [not_forall, not_exists] at h
      obtain ⟨k,hk⟩ := h
      exact ⟨k,fun ⟨u,hu⟩ => absurd hu (hk u)⟩
  choose K hK using each
  refine ⟨S.sup K,fun v hv => ⟨fun ⟨u,hu⟩ => hK v ⟨(M ^ (S.sup K - K v)) *ᵥ u,?_⟩,?_⟩⟩
  · rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' (Finset.le_sup hv)]
    exact hu
  · rintro rfl
    exact ⟨0,Matrix.mulVec_zero _⟩

/-- Once the modulus separates the terminal displacement envelope,
the aggregate emitted prefix counts alone determine seam status.
The initial phase disappears from the congruence. -/
theorem finite_envelope_child_path_seam {sigma : Subst n} {beta : ℝ}
    {ell : Fin n → ℝ} (lengths : sigma.LengthVec beta ell)
    (faithful : ∀ D : Fin n → ℤ, (∑ a, ell a * (D a : ℝ)) = 0 → D = 0)
    (deep : NoDivisible sigma.mat) (S : Finset (Fin n → ℤ)) :
    ∃ k : ℕ, ∀ {o t : Subst.Overlap n} {C : Fin n → ℤ}
      (_ : sigma.ChildPath beta ell o t k C)
      {D E : Fin n → ℤ}
      (_ : (∑ a, ell a * (D a : ℝ)) = o.2.2)
      (_ : (∑ a, ell a * (E a : ℝ)) = t.2.2) (_ : E ∈ S),
      t.2.2 = 0 ↔ ∃ u : Fin n → ℤ, (sigma.mat ^ k) *ᵥ u = C := by
  obtain ⟨k,test⟩ := finite_envelope_alignment sigma.mat deep S
  refine ⟨k,?_⟩
  intro o t C path D E start finish member
  have arrives := Subst.path_lift lengths faithful path D E start finish
  have terminal : t.2.2 = 0 ↔ E = 0 := by
    refine ⟨fun zero => faithful E (finish.trans zero), ?_⟩
    rintro rfl
    simpa using finish.symm
  rw [terminal, ← test E member]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u-D,by rw [Matrix.mulVec_sub,hu,arrives]; abel⟩
  · rintro ⟨u,hu⟩
    exact ⟨D+u,by rw [Matrix.mulVec_add,hu,arrives]⟩

/-- The physical observation of an original integer cut difference. -/
def observedLength (ell : Fin n → ℝ) (D : Fin n → ℤ) : ℝ :=
  ∑ a, ell a * (D a : ℝ)

private theorem observedLength_sub (ell : Fin n → ℝ) (D E : Fin n → ℤ) :
    observedLength ell (D-E) = observedLength ell D - observedLength ell E := by
  simp only [observedLength, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

/-- Ghosts die: under a Pisot characteristic polynomial a vector of length zero is killed by
`Mⁿ` (`lam_zero_imp_nilpotent`, no irreducibility). -/
theorem ghosts_die {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (D : Fin n → ℤ) (hD : observedLength ell D = 0) : (sigma.mat^n) *ᵥ D = 0 := by
  have h := lam_zero_imp_nilpotent sigma.mat pisot ell lengths.1 lengths.2 (fun a => (D a : ℚ))
    (by simpa [Lam, observedLength] using hD)
  funext a
  have e := RingHom.map_mulVec (Int.castRingHom ℚ) (sigma.mat ^ n) D a
  have mapPower : (sigma.mat ^ n).map (Int.castRingHom ℚ) = (sigma.mat.map (Int.castRingHom ℚ)) ^ n :=
    (Int.castRingHom ℚ).mapMatrix.map_pow sigma.mat n
  rw [mapPower] at e
  have ha := congrFun h a
  have q : (((sigma.mat ^ n) *ᵥ D) a : ℚ) = 0 := by
    change Int.castRingHom ℚ (((sigma.mat ^ n) *ᵥ D) a) = 0
    rw [e]
    exact ha
  simpa using q

/-- **A periodic ghost is zero**: a length-zero vector fixed by a positive power `Mᵏ` is killed by
`Mⁿ` (`ghosts_die`), hence by `Mᵏⁿ`, which fixes it. -/
theorem periodic_ghost_zero {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    {k : ℕ} (hk : 0 < k) {E : Fin n → ℤ} (fix : (sigma.mat^k) *ᵥ E = E)
    (hE : observedLength ell E = 0) : E = 0 := by
  have pw (j : ℕ) : (sigma.mat^(k*j)) *ᵥ E = E := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, ← Matrix.mulVec_mulVec, fix, ih]
  have le : n ≤ k*n := Nat.le_mul_of_pos_left n hk
  calc E = (sigma.mat^(k*n)) *ᵥ E := (pw n).symm
    _ = (sigma.mat^(k*n - n)) *ᵥ ((sigma.mat^n) *ᵥ E) := by
        rw [Matrix.mulVec_mulVec, ← pow_add, Nat.sub_add_cancel le]
    _ = 0 := by rw [ghosts_die pisot lengths E hE, Matrix.mulVec_zero]

private theorem observedLength_inflate {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (k : ℕ) (D : Fin n → ℤ) :
    observedLength ell ((sigma.mat ^ k) *ᵥ D) = beta ^ k * observedLength ell D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change (∑ a, ell a * ((sigma.mat *ᵥ ((sigma.mat ^ k) *ᵥ D)) a : ℝ)) = _
    rw [Subst.length_mulVec lengths]
    change beta * observedLength ell ((sigma.mat ^ k) *ᵥ D) = _
    rw [ih, pow_succ']
    ring

/-- With an invertible matrix, ghosts are zero: lengths are faithful on `ℤⁿ`. -/
theorem faithful_of_det {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (det : sigma.mat.det ≠ 0) : ∀ D : Fin n → ℤ, observedLength ell D = 0 → D = 0 := fun D hD =>
  Matrix.eq_zero_of_mulVec_eq_zero (by rw [Matrix.det_pow]; exact pow_ne_zero _ det)
    (ghosts_die pisot lengths D hD)

/-- Faithful lengths force an invertible matrix: an integer kernel vector has length zero. -/
theorem det_ne_zero_of_faithful {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (hb : 0 < beta) (lengths : sigma.LengthVec beta ell)
    (faithful : ∀ D : Fin n → ℤ, observedLength ell D = 0 → D = 0) : sigma.mat.det ≠ 0 := by
  intro det
  obtain ⟨D, D0, kern⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  apply D0
  apply faithful
  have l := observedLength_inflate lengths 1 D
  rw [pow_one, pow_one, kern] at l
  have z : observedLength ell 0 = 0 := by simp [observedLength]
  rw [z] at l
  exact (mul_eq_zero.mp l.symm).resolve_left hb.ne'

/-- Faithful lengths make a Pisot characteristic polynomial irreducible over `ℚ`. -/
theorem irreducible_of_faithful {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (faithful : ∀ D : Fin n → ℤ, observedLength ell D = 0 → D = 0) :
    Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly) := by
  have det := det_ne_zero_of_faithful (zero_lt_one.trans pisot.2.1) lengths faithful
  have h0 : sigma.mat.charpoly.coeff 0 ≠ 0 := by
    intro h
    apply det
    rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero]
  rw [Matrix.charpoly_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pisot.1.isPrimitive).1
    (irreducible_of_pisot pisot h0)

/-- The saturation needed for the geometric residue test. A zero-length
count difference is equivalent to zero before taking the finite modulus. -/
def GeometricCongruence (M : Matrix (Fin n) (Fin n) ℤ)
    (ell : Fin n → ℝ) (k : ℕ) (D : Fin n → ℤ) : Prop :=
  ∃ E : Fin n → ℤ, observedLength ell (D - (M ^ k) *ᵥ E) = 0

theorem geometricCongruence_iff_observed {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (k : ℕ) (D : Fin n → ℤ) :
    GeometricCongruence sigma.mat ell k D ↔
      ∃ E : Fin n → ℤ, observedLength ell D = beta ^ k * observedLength ell E := by
  simp only [GeometricCongruence, observedLength_sub, observedLength_inflate lengths,
    sub_eq_zero]

/-- The corrected test agrees with the original test when the length
observation is faithful. -/
theorem geometricCongruence_iff_of_faithful (M : Matrix (Fin n) (Fin n) ℤ)
    (ell : Fin n → ℝ) (faithful : ∀ D, observedLength ell D = 0 → D = 0)
    (k : ℕ) (D : Fin n → ℤ) :
    GeometricCongruence M ell k D ↔ ∃ E : Fin n → ℤ, (M ^ k) *ᵥ E = D := by
  constructor
  · rintro ⟨E,hE⟩
    exact ⟨E,(sub_eq_zero.mp (faithful _ hE)).symm⟩
  · rintro ⟨E,rfl⟩
    exact ⟨E,by simp [observedLength]⟩

/-- For Pisot original spectra the precise zero-length channel is the
one annihilated by homogeneous inflation. This holds before considering
any order-dependent re-emission. -/
theorem erased_exchange_iff {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (D : Fin n → ℤ) :
    observedLength ell D = 0 ↔ (sigma.mat ^ n) *ᵥ D = 0 := by
  constructor
  · intro zero
    have vanish : Lam ell (fun a => (D a : ℚ)) = 0 := by
      simpa [observedLength,Lam] using zero
    have dead := lam_zero_imp_nilpotent sigma.mat pisot ell lengths.1 lengths.2 _ vanish
    funext a
    have entry := (Int.castRingHom ℚ).map_mulVec (sigma.mat ^ n) D a
    have mapPower : (sigma.mat ^ n).map (Int.castRingHom ℚ) =
        (sigma.mat.map (Int.castRingHom ℚ)) ^ n :=
      (Int.castRingHom ℚ).mapMatrix.map_pow sigma.mat _
    rw [mapPower] at entry
    change ((sigma.mat ^ n *ᵥ D) a : ℚ) =
      (((sigma.mat.map (Int.castRingHom ℚ)) ^ n) *ᵥ (fun i => (D i : ℚ))) a at entry
    rw [dead] at entry
    change ((sigma.mat ^ n *ᵥ D) a : ℚ) = 0 at entry
    exact_mod_cast entry
  · intro dead
    have observed := observedLength_inflate lengths n D
    rw [dead, show observedLength ell 0 = 0 by simp [observedLength]] at observed
    exact (mul_eq_zero.mp observed.symm).resolve_left
      (pow_ne_zero _ (zero_lt_one.trans pisot.2.1).ne')

/-- A count difference erased by the original operator is always
diagonal in the geometric residue test, at every modulus. -/
theorem erased_exchange_geometric_diagonal {sigma : Subst n} {beta : ℝ}
    {ell : Fin n → ℝ} (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (lengths : sigma.LengthVec beta ell) (k : ℕ) {D : Fin n → ℤ}
    (dead : (sigma.mat ^ n) *ᵥ D = 0) : GeometricCongruence sigma.mat ell k D :=
  (geometricCongruence_iff_observed lengths k D).2
    ⟨0,by
      rw [(erased_exchange_iff pisot lengths D).2 dead]
      simp [observedLength]⟩

/-- The corrected residue test can also be performed entirely in
original counts. Age the same recorded difference with no new emissions
and raise the tested modulus by the same amount. -/
theorem geometricCongruence_iff_after_homogeneous_steps
    {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (lengths : sigma.LengthVec beta ell)
    (k : ℕ) (D : Fin n → ℤ) :
    GeometricCongruence sigma.mat ell k D ↔
      ∃ E : Fin n → ℤ, (sigma.mat ^ n) *ᵥ D = (sigma.mat ^ (n+k)) *ᵥ E := by
  unfold GeometricCongruence
  apply exists_congr
  intro E
  rw [erased_exchange_iff pisot lengths, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, ← pow_add, sub_eq_zero]

/-- With faithful lengths the saturation preserves the certified
separation of every element of the finite native envelope. -/
theorem finite_envelope_geometric_alignment (M : Matrix (Fin n) (Fin n) ℤ)
    (deep : NoDivisible M) (ell : Fin n → ℝ)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0) (S : Finset (Fin n → ℤ)) :
    ∃ k : ℕ, ∀ D ∈ S, GeometricCongruence M ell k D ↔ observedLength ell D = 0 := by
  obtain ⟨k,test⟩ := finite_envelope_alignment M deep S
  refine ⟨k,fun D hD => ?_⟩
  rw [geometricCongruence_iff_of_faithful M ell faithful, test D hD]
  exact ⟨by rintro rfl; simp [observedLength], faithful D⟩

section ResidueMass

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The marginals of a nonnegative residue pairing obey the finite
neighbor inequality, regardless of the correlations of the sheets. -/
theorem residue_neighbor_inequality (joint : V → V → ℝ)
    (positive : ∀ x y, 0 ≤ joint x y) (left right : Finset V)
    (supported : ∀ x ∈ left, ∀ y ∉ right, joint x y = 0) :
    (∑ x ∈ left, ∑ y : V, joint x y) ≤ ∑ y ∈ right, ∑ x : V, joint x y := by
  have rows (x : V) (hx : x ∈ left) :
      (∑ y : V, joint x y) = ∑ y ∈ right, joint x y := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => supported x hx y hy)
  calc
    (∑ x ∈ left, ∑ y : V, joint x y) = ∑ x ∈ left, ∑ y ∈ right, joint x y :=
      Finset.sum_congr rfl rows
    _ = ∑ y ∈ right, ∑ x ∈ left, joint x y := Finset.sum_comm
    _ ≤ ∑ y ∈ right, ∑ x : V, joint x y :=
      Finset.sum_le_sum fun y _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => positive x y)

/-- A strict shortfall in the allowed off-diagonal neighbors
forces an actual diagonal entry. The two marginals can differ. -/
theorem residue_diagonal_of_neighbor_deficit (joint : V → V → ℝ)
    (positive : ∀ x y, 0 ≤ joint x y) (left right : Finset V)
    (supported : ∀ x ∈ left, ∀ y ∉ right, x ≠ y → joint x y = 0)
    (deficit : (∑ y ∈ right, ∑ x : V, joint x y) < ∑ x ∈ left, ∑ y : V, joint x y) :
    ∃ x ∈ left, x ∉ right ∧ 0 < joint x x := by
  by_contra! missing
  apply (not_lt_of_ge (residue_neighbor_inequality joint positive left right ?_)) deficit
  intro x hx y hy
  by_cases same : x = y
  · subst y
    exact (missing x hx hy).antisymm (positive x x)
  · exact supported x hx y hy same

/-- Marginal errors can be carried through the same finite test.
This criterion works for finite-depth counts as well as limiting masses. -/
theorem residue_diagonal_of_marginal_bounds (joint : V → V → ℝ)
    (positive : ∀ x y, 0 ≤ joint x y) (left right : Finset V)
    (supported : ∀ x ∈ left, ∀ y ∉ right, x ≠ y → joint x y = 0)
    (mass : V → ℝ) (leftError rightError : ℝ)
    (leftBound : (∑ x ∈ left, mass x) - leftError ≤ ∑ x ∈ left, ∑ y : V, joint x y)
    (rightBound : (∑ y ∈ right, ∑ x : V, joint x y) ≤ (∑ y ∈ right, mass y) + rightError)
    (margin : (∑ y ∈ right, mass y) + rightError < (∑ x ∈ left, mass x) - leftError) :
    ∃ x ∈ left, x ∉ right ∧ 0 < joint x x :=
  residue_diagonal_of_neighbor_deficit joint positive left right supported
    (rightBound.trans_lt (margin.trans_le leftBound))

omit [Fintype V] in
/-- An all-slot certificate, applied to the actual paired cut indices.
Neighbor information need only be supplied for nonzero displacements.
The certificate produces a slot with equal residues. -/
theorem some_slot_of_residue_deficit {I : Type*}
    (slots : Finset I) (plus minus : I → V) (left right : Finset V)
    (supported : ∀ i ∈ slots, plus i ∈ left → minus i ∉ right → plus i = minus i)
    (deficit : ∑ i ∈ slots, (if minus i ∈ right then (1 : ℝ) else 0) <
      ∑ i ∈ slots, (if plus i ∈ left then (1 : ℝ) else 0)) :
    ∃ i ∈ slots, plus i = minus i := by
  classical
  by_contra! noMatch
  apply (not_lt_of_ge ?_) deficit
  apply Finset.sum_le_sum
  intro i hi
  by_cases atLeft : plus i ∈ left
  · have atRight : minus i ∈ right := by
      by_contra outside
      exact noMatch i hi (supported i hi atLeft outside)
    simp [atLeft,atRight]
  · simp only [atLeft, if_false]
    split <;> norm_num

omit [Fintype V] in
/-- The full integer neighbor deficit is a lower bound on the number
of matched slots, retaining the positions of all matches. -/
theorem residue_matches_ge_deficit {I : Type*}
    (slots : Finset I) (plus minus : I → V) (left right : Finset V)
    (supported : ∀ i ∈ slots, plus i ∈ left → minus i ∉ right → plus i = minus i) :
    (∑ i ∈ slots, (if plus i ∈ left then (1 : ℤ) else 0)) -
      (∑ i ∈ slots, (if minus i ∈ right then (1 : ℤ) else 0)) ≤
      ((slots.filter (fun i => plus i = minus i)).card : ℤ) := by
  rw [← Finset.sum_sub_distrib,Finset.card_filter]
  push_cast
  apply Finset.sum_le_sum
  intro i hi
  by_cases pl : plus i ∈ left <;> by_cases mi : minus i ∈ right
  · rw [if_pos pl,if_pos mi,sub_self]
    split <;> norm_num
  · rw [if_pos pl,if_neg mi,if_pos (supported i hi pl mi),sub_zero]
  · rw [if_neg pl,if_pos mi]
    split <;> norm_num
  · rw [if_neg pl,if_neg mi,sub_self]
    split <;> norm_num

omit [Fintype V] in
/-- Hall comparison can be applied directly to successive residue
records instead of requiring a high density of individual matches. -/
theorem some_run_of_ordered_residue_deficit (slots : Finset ℕ) (plus minus : ℕ → V)
    (width : ℕ) (left right : Finset (Fin width → V))
    (supported : ∀ i ∈ slots, (fun j : Fin width => plus (i+j)) ∈ left →
      (fun j : Fin width => minus (i+j)) ∉ right →
        ∀ j : Fin width, plus (i+j) = minus (i+j))
    (deficit : ∑ i ∈ slots, (if (fun j : Fin width => minus (i+j)) ∈ right then (1 : ℝ) else 0) <
      ∑ i ∈ slots, (if (fun j : Fin width => plus (i+j)) ∈ left then (1 : ℝ) else 0)) :
    ∃ i ∈ slots, ∀ j : Fin width, plus (i+j) = minus (i+j) := by
  obtain ⟨i,hi,eq⟩ := some_slot_of_residue_deficit slots
    (fun i (j : Fin width) => plus (i+j)) (fun i (j : Fin width) => minus (i+j)) left right
    (fun i hi hp hm => funext (supported i hi hp hm)) deficit
  exact ⟨i,hi,congrFun eq⟩

end ResidueMass

/-- The exact capacity of a run of successive slots with no
adjacent matches. Pair positions (0,1), (2,3), and so on. -/
theorem two_adjacent_of_card {N : ℕ} {T : Finset ℕ}
    (inside : T ⊆ Finset.range N) (large : (N+1)/2 < T.card) :
    ∃ t ∈ T, t+1 ∈ T := by
  by_contra! noAdj
  have bound : T.card ≤ (Finset.range ((N+1)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i/2)
    · intro i hi
      have hi' := Finset.mem_range.mp (inside hi)
      apply Finset.mem_range.mpr
      change i/2 < (N+1)/2
      omega
    · intro a ha b hb eq
      change a/2 = b/2 at eq
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | lt
      · have h : a+1=b := by omega
        exact noAdj a ha (h.symm ▸ hb)
      · have h : b+1=a := by omega
        exact noAdj b hb (h.symm ▸ ha)
  rw [Finset.card_range] at bound
  omega

/-- Two successive zero-length return residuals pin down the two
ends of a single matched tile. Faithfulness then identifies its label. -/
theorem literal_consecutive_seams_coincide {ell : Fin n → ℝ}
    (faithful : ∀ D, observedLength ell D = 0 → D = 0)
    (w : List (Fin n)) {i h : ℕ} (bound : i+h < w.length) (R : Fin n → ℤ)
    (first : observedLength ell (Subst.ab (Subst.sourceWindow w i h) - R) = 0)
    (second : observedLength ell (Subst.ab (Subst.sourceWindow w (i+1) h) - R) = 0) :
    w[i+h] = w[i]'(by omega) := by
  have z := faithful _ first
  have z' := faithful _ second
  have eq : Subst.ab (Subst.sourceWindow w (i+1) h) -
      Subst.ab (Subst.sourceWindow w i h) = 0 := by
    rw [sub_eq_zero.mp z,sub_eq_zero.mp z',sub_self]
  rw [Subst.sourceWindow_slide w bound] at eq
  by_contra different
  have hit := congrFun eq w[i+h]
  simp [Pi.single_eq_of_ne different] at hit

/-- A run of matching cut records identifies every intervening tile
at the same certified modulus. -/
theorem finite_envelope_run_coincidence (M : Matrix (Fin n) (Fin n) ℤ)
    (deep : NoDivisible M) (ell : Fin n → ℝ)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0) (S : Finset (Fin n → ℤ)) :
    ∃ k : ℕ, ∀ (w : List (Fin n)) (start h width : ℕ) (R : Fin n → ℤ)
      (_ : start+h+width ≤ w.length),
      (∀ j ≤ width, Subst.ab (Subst.sourceWindow w (start+j) h) - R ∈ S) →
      (∀ j ≤ width, GeometricCongruence M ell k
        (Subst.ab (Subst.sourceWindow w (start+j) h) - R)) →
      ∀ j < width, ∃ (hi : start+j+h < w.length) (hj : start+j < w.length),
        observedLength ell (Subst.ab (Subst.sourceWindow w (start+j) h) - R) = 0 ∧
        w[start+j+h] = w[start+j] := by
  obtain ⟨k,test⟩ := finite_envelope_geometric_alignment M deep ell faithful S
  refine ⟨k,?_⟩
  intro w start h width R bound space equal j hj
  have valid : start+j+h < w.length := by omega
  have first := (test _ (space j hj.le)).1 (equal j hj.le)
  have second := (test _ (space (j+1) (by omega))).1 (equal (j+1) (by omega))
  rw [show start+(j+1) = start+j+1 by omega] at second
  exact ⟨valid,by omega,first,literal_consecutive_seams_coincide faithful w valid R first second⟩

/-- A single finite modulus gives a coincidence certificate on every
source comparison run whose residue match count exceeds the
independent-slot capacity. All tested residuals use the same native
finite envelope. -/
theorem finite_envelope_two_cut_coincidence (M : Matrix (Fin n) (Fin n) ℤ)
    (deep : NoDivisible M) (ell : Fin n → ℝ)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0) (S : Finset (Fin n → ℤ)) :
    ∃ k : ℕ, ∀ (w : List (Fin n)) (start h N : ℕ) (R : Fin n → ℤ)
      (T : Finset ℕ), T ⊆ Finset.range N →
      start+h+N ≤ w.length →
      (∀ j ∈ T, Subst.ab (Subst.sourceWindow w (start+j) h) - R ∈ S) →
      (∀ j ∈ T, GeometricCongruence M ell k
        (Subst.ab (Subst.sourceWindow w (start+j) h) - R)) →
      (N+1)/2 < T.card →
      ∃ j ∈ T, j+1 ∈ T ∧
        ∃ (hi : start+j+h < w.length) (hj : start+j < w.length),
          observedLength ell (Subst.ab (Subst.sourceWindow w (start+j) h) - R) = 0 ∧
          w[start+j+h] = w[start+j] := by
  obtain ⟨k,test⟩ := finite_envelope_geometric_alignment M deep ell faithful S
  refine ⟨k,?_⟩
  intro w start h N R T inside bound space equal large
  obtain ⟨j,hj,adjacent⟩ := two_adjacent_of_card inside large
  have hr := Finset.mem_range.mp (inside hj)
  have hi : start+j+h < w.length := by omega
  have hj' : start+j < w.length := by omega
  have first := (test _ (space j hj)).1 (equal _ hj)
  have second := (test _ (space (j+1) adjacent)).1 (equal _ adjacent)
  have next : start+(j+1) = start+j+1 := by omega
  rw [next] at second
  exact ⟨j,hj,adjacent,hi,hj',first,literal_consecutive_seams_coincide faithful w hi R first second⟩

end PisotSpec.NonunitReturnSeparation
