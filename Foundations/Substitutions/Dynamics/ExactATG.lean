import Mathlib

/-! # Exact cut rank

The cut-rank bound of arithmetic tensor geometry, stated exactly. A congruence modulo a proper
ideal replaces the divisible error, and the remaining discrepancy is an exact matrix counted by its
rank. There is no norm tolerance, no denominator parameter and no logarithmic loss. -/

namespace PisotSpec.ExactATG

open Matrix

section Rank

variable {K : Type*} [Field K] {m n : Type*} [Fintype n]

/-- **Rank is subadditive.** -/
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank K (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank K (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule K (m → K)) := Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

end Rank

section Congruence

variable {R : Type*} [CommRing R] {m n k : Type*} [Fintype k] [DecidableEq k]

/-- A matrix congruent to one with an identity block has determinant `1` on that block, modulo the
ideal. -/
theorem det_sub_one_mem (I : Ideal R) {Y Z : Matrix m n R} (cong : ∀ i j, Y i j - Z i j ∈ I)
    (e : k → m) (f : k → n) (block : Y.submatrix e f = 1) :
    (Z.submatrix e f).det - 1 ∈ I := by
  have hmap : (Z.submatrix e f).map (Ideal.Quotient.mk I) = 1 := by
    have h1 : (Y.submatrix e f).map (Ideal.Quotient.mk I) = 1 := by
      rw [block, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← h1]
    ext i j
    exact (Ideal.Quotient.eq.mpr (cong (e i) (f j))).symm
  have hdet : Ideal.Quotient.mk I (Z.submatrix e f).det = Ideal.Quotient.mk I 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one, map_one]
  exact Ideal.Quotient.eq.mp hdet

/-- Over a proper ideal that block determinant is not in the ideal. -/
theorem det_not_mem (I : Ideal R) (hI : I ≠ ⊤) {Y Z : Matrix m n R}
    (cong : ∀ i j, Y i j - Z i j ∈ I) (e : k → m) (f : k → n) (block : Y.submatrix e f = 1) :
    (Z.submatrix e f).det ∉ I := fun h => by
  have := I.sub_mem h (det_sub_one_mem I cong e f block)
  rw [sub_sub_cancel] at this
  exact hI ((Ideal.eq_top_iff_one I).mpr this)

/-- **Exact cut rank under a congruence.** If `Z ≡ Y` modulo a proper ideal and `Y` contains an
identity block of size `k`, then `Z` has rank at least `k`, read in any domain into which `R` embeds. -/
theorem cut_rank_of_congruence {S : Type*} [CommRing S] [IsDomain S] [Fintype n] (I : Ideal R)
    (hI : I ≠ ⊤) (φ : R →+* S) (hφ : Function.Injective φ) {Y Z : Matrix m n R}
    (cong : ∀ i j, Y i j - Z i j ∈ I) (e : k → m) (f : k → n) (block : Y.submatrix e f = 1) :
    Fintype.card k ≤ (Z.map φ).rank := by
  have hdet : ((Z.map φ).submatrix e f).det ≠ 0 := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    apply det_not_mem I hI cong e f block
    rw [(map_eq_zero_iff φ hφ).mp h]
    exact I.zero_mem
  calc Fintype.card k = ((Z.map φ).submatrix e f).rank := (rank_of_det_ne_zero hdet).symm
    _ ≤ (Z.map φ).rank := rank_submatrix_le _ _ _

/-- **Exact two-term cut rank.** Write `Y = Z + G + E` with `G` entrywise in a proper ideal and `E`
arbitrary. If `Y` contains an identity block of size `k`, then `k ≤ rank Z + rank E`. The
divisible term costs nothing and the other term costs exactly its rank. -/
theorem exact_cut_rank {K : Type*} [Field K] [Fintype m] [Fintype n] (I : Ideal R) (hI : I ≠ ⊤)
    (φ : R →+* K) (hφ : Function.Injective φ) {Y Z G E : Matrix m n R} (split : Y = Z + G + E)
    (div : ∀ i j, G i j ∈ I) (e : k → m) (f : k → n) (block : Y.submatrix e f = 1) :
    Fintype.card k ≤ (Z.map φ).rank + (E.map φ).rank := by
  have cong : ∀ i j, Y i j - (Z + E) i j ∈ I := fun i j => by
    rw [split]
    simpa [add_sub_cancel_right, add_assoc, add_comm, add_left_comm] using div i j
  have h := cut_rank_of_congruence I hI φ hφ cong e f block
  have hm : (Z + E).map φ = Z.map φ + E.map φ := by
    ext i j
    simp
  rw [hm] at h
  exact h.trans (rank_add_le _ _)

open Classical in
/-- The same bound with `rank E` replaced by the exact number of nonzero rows of `E`. -/
theorem exact_cut_rows {K : Type*} [Field K] [Fintype m] [Fintype n]
    (I : Ideal R) (hI : I ≠ ⊤) (φ : R →+* K) (hφ : Function.Injective φ) {Y Z G E : Matrix m n R}
    (split : Y = Z + G + E) (div : ∀ i j, G i j ∈ I) (e : k → m) (f : k → n)
    (block : Y.submatrix e f = 1) :
    Fintype.card k ≤ (Z.map φ).rank + (Finset.univ.filter fun i => E i ≠ 0).card := by
  classical
  refine (exact_cut_rank I hI φ hφ split div e f block).trans (Nat.add_le_add_left ?_ _)
  apply rank_le_card_of_support_subset
  intro i hi
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  intro h0
  apply hi
  ext j
  simp [h0]

end Congruence

section Integers

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]

/-- **Integer form.** For any non-unit integer `d` (including `0`), `Y = Z + G + E` with `d ∣ G`
entrywise and an identity block of size `k` in `Y` give `k ≤ rank Z + rank E` over `ℚ`. -/
theorem exact_cut_rank_int {d : ℤ} (hd : ¬ IsUnit d) {Y Z G E : Matrix m n ℤ}
    (split : Y = Z + G + E) (div : ∀ i j, d ∣ G i j) (e : k → m) (f : k → n)
    (block : Y.submatrix e f = 1) :
    Fintype.card k ≤ (Z.map (Int.castRingHom ℚ)).rank + (E.map (Int.castRingHom ℚ)).rank :=
  exact_cut_rank (Ideal.span {d}) (fun h => hd (Ideal.span_singleton_eq_top.mp h))
    (Int.castRingHom ℚ) (RingHom.injective_int _) split
    (fun i j => Ideal.mem_span_singleton.mpr (div i j)) e f block

omit [Fintype m] in
/-- With no remainder: an integer matrix congruent to `Y` modulo a non-unit has rank at least the
size of any identity block of `Y`. -/
theorem cut_rank_int {d : ℤ} (hd : ¬ IsUnit d) {Y Z : Matrix m n ℤ}
    (cong : ∀ i j, d ∣ Y i j - Z i j) (e : k → m) (f : k → n) (block : Y.submatrix e f = 1) :
    Fintype.card k ≤ (Z.map (Int.castRingHom ℚ)).rank :=
  cut_rank_of_congruence (Ideal.span {d}) (fun h => hd (Ideal.span_singleton_eq_top.mp h))
    (Int.castRingHom ℚ) (RingHom.injective_int _)
    (fun i j => Ideal.mem_span_singleton.mpr (cong i j)) e f block

end Integers

section SharedIndex

open scoped Kronecker

variable {R : Type*} [CommRing R] {a b : Type*} {r : Type*} [DecidableEq r]

/-- The flattening of a product of shared indices across a cut is `J ⊗ I_r`, with `r` the product of
the crossing sizes. Any entry `J a₀ b₀ = 1` exhibits the identity block of size `r`. -/
theorem kronecker_block (J : Matrix a b R) {a₀ : a} {b₀ : b} (h : J a₀ b₀ = 1) :
    (J ⊗ₖ (1 : Matrix r r R)).submatrix (fun i => (a₀, i)) (fun j => (b₀, j)) = 1 := by
  ext i j
  simp [Matrix.kroneckerMap_apply, h]

end SharedIndex

end PisotSpec.ExactATG
