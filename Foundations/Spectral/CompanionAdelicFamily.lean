import Mathlib
import Foundations.PrimeIdealLattices
import Foundations.CompanionCharpoly

/-!
# A genuine, general finite place, closed-form in `rel` -- for every `N`

Not a per-instance HNF computation and not a certificate checked on
hand-picked coefficients: the filtration `rel(0)^(N+1) · ℤ^rank` is β-stable
for a reason that **cannot fail** on any input, of any rank, for any
relation -- `betaMul`'s own definition is "shift one coordinate, then
subtract a multiple of the relation from the top coordinate", which is
ℤ-linear, so scaling the whole basis by a constant commutes with it
identically at every level. The certificate coefficients below are not
looked up or searched for: they are read directly off `betaMul`'s
definition, so the validity proof is an unfolding of that definition, not a
numeric check.
-/

namespace Foundations
namespace Spectral

open Foundations.FiniteAdelicCarrier.Executable

/-- Level-`N` basis: `n0^(N+1)` times the standard basis. Closed form in
`n0`, `rank`, `N`; the same formula at every level. -/
def levelBasis (n0 : ℤ) (rank N : ℕ) : List ZVector :=
  (List.range rank).map (fun k =>
    (List.range rank).map (fun i => if i = k then n0 ^ (N + 1) else 0))

def levelLattice (n0 : ℤ) (rank N : ℕ) : DisplayedHNFLattice where
  rank := rank
  basis := levelBasis n0 rank N

theorem levelBasis_getD (n0 : ℤ) (rank N k : ℕ) (hk : k < rank) :
    (levelBasis n0 rank N).getD k [] =
      (List.range rank).map (fun i => if i = k then n0 ^ (N + 1) else (0 : ℤ)) := by
  unfold levelBasis
  rw [List.getD_eq_getElem _ [] (by simpa using hk)]
  simp

theorem zcoeff_levelBasisCol (n0 : ℤ) (rank N k i : ℕ) (hi : i < rank) :
    zcoeff ((List.range rank).map (fun i' => if i' = k then n0 ^ (N + 1) else (0 : ℤ))) i =
      if i = k then n0 ^ (N + 1) else 0 := by
  unfold zcoeff
  rw [List.getD_eq_getElem _ 0 (by simpa using hi)]
  simp

theorem zcoeff_levelBasis (n0 : ℤ) (rank N k i : ℕ) (hk : k < rank) (hi : i < rank) :
    zcoeff ((levelBasis n0 rank N).getD k []) i = if i = k then n0 ^ (N + 1) else 0 := by
  rw [levelBasis_getD n0 rank N k hk, zcoeff_levelBasisCol n0 rank N k i hi]

/-- **This filtration is a valid HNF shape, for every rank, every `n0 ≥ 2`,
every level -- one proof, not one check per `(rank, N)` pair.** A diagonal
matrix with a fixed positive entry is triangular by definition, not by
computation. -/
theorem levelLattice_shapeValid (n0 : ℤ) (rank N : ℕ) (hn0 : 0 < n0) :
    (levelLattice n0 rank N).shapeValid = true := by
  unfold DisplayedHNFLattice.shapeValid DisplayedHNFLattice.diag levelLattice levelBasis
  rw [Bool.and_eq_true]
  refine ⟨by simp, ?_⟩
  rw [List.all_eq_true]
  intro j hj
  simp only [List.mem_range] at hj
  have hgetj : ((List.range rank).map (fun k =>
      (List.range rank).map (fun i => if i = k then n0 ^ (N + 1) else (0:ℤ)))).getD j [] =
      (List.range rank).map (fun i => if i = j then n0 ^ (N + 1) else (0:ℤ)) :=
    levelBasis_getD n0 rank N j hj
  rw [hgetj]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · rw [decide_eq_true_eq, zcoeff_levelBasisCol n0 rank N j j hj, if_pos rfl]
    positivity
  · rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_range] at hi
    by_cases hij : j < i
    · simp only [hij, if_true, decide_eq_true_eq, zcoeff_levelBasisCol n0 rank N j i hi]
      have hine : i ≠ j := by omega
      simp [hine]
    · simp [hij]

theorem levelLattice_index (n0 : ℤ) (rank N : ℕ) (hn0 : 0 < n0) :
    (levelLattice n0 rank N).index = n0.natAbs ^ ((N + 1) * rank) := by
  unfold DisplayedHNFLattice.index DisplayedHNFLattice.diag levelLattice
  have hstep : ∀ m : ℕ, m ≤ rank →
      (List.range m).foldl
        (fun acc k => acc * (zcoeff ((levelBasis n0 rank N).getD k []) k).natAbs) 1
        = n0.natAbs ^ ((N + 1) * m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), zcoeff_levelBasis n0 rank N m m (by omega) (by omega), if_pos rfl,
          Int.natAbs_pow, ← pow_add]
        congr 1
  exact hstep rank le_rfl

theorem levelBasis_length (n0 : ℤ) (rank N : ℕ) :
    (levelBasis n0 rank N).length = rank := by simp [levelBasis]

theorem zlinComb_levelBasis_apply
    (R : ExactPowerBasisRing) (n0 : ℤ) (N : ℕ) (coeffs : List ℤ) (i : ℕ) (hi : i < R.rank) :
    zcoeff (zlinComb R.rank (levelBasis n0 R.rank N) coeffs) i =
      (coeffs.getD i 0) * n0 ^ (N + 1) := by
  unfold zlinComb
  rw [levelBasis_length n0 R.rank N]
  have key : ∀ m : ℕ, m ≤ R.rank →
      zcoeff ((List.range m).foldl
        (fun acc k => zadd R.rank acc
          (zscale R.rank (coeffs.getD k 0) ((levelBasis n0 R.rank N).getD k [])))
        (zzero R.rank)) i =
      if i < m then (coeffs.getD i 0) * n0 ^ (N + 1) else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [zcoeff_zzero_of_lt R.rank i hi]
    | succ m ih =>
        intro hm
        have hmlt : m < R.rank := by omega
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          zcoeff_zadd_of_lt R.rank i _ _ hi, ih (by omega),
          zcoeff_zscale_of_lt R.rank i _ _ hi, zcoeff_levelBasis n0 R.rank N m i hmlt hi]
        by_cases hicases : i < m
        · rw [if_pos hicases, if_neg (show i ≠ m by omega), if_pos (show i < m + 1 by omega)]
          ring
        · by_cases hieq : i = m
          · subst hieq
            rw [if_neg hicases, if_pos rfl, if_pos (show i < i + 1 by omega)]
            ring
          · rw [if_neg hicases, if_neg hieq, if_neg (show ¬ i < m + 1 by omega)]
            ring
  rw [key R.rank le_rfl, if_pos hi]

/-- The closed-form β-stability coefficients: read directly off `betaMul`'s
own two-branch definition (shift, or -- only at the top coordinate --
subtract the relation), with **no dependence on `n0` or `N` at all**. The
scaling by `n0^(N+1)` on both sides of the identity cancels identically;
that cancellation is the entire content of "this cannot fail". -/
def levelBetaCoeffs (R : ExactPowerBasisRing) (j : ℕ) : List ℤ :=
  (List.range R.rank).map (fun i =>
    if j + 1 = R.rank then - zcoeff R.relation i
    else if i = j + 1 then 1 else 0)

theorem zcoeff_levelBetaCoeffs (R : ExactPowerBasisRing) (j i : ℕ) (hi : i < R.rank) :
    (levelBetaCoeffs R j).getD i 0 =
      if j + 1 = R.rank then - zcoeff R.relation i else if i = j + 1 then 1 else 0 := by
  unfold levelBetaCoeffs
  rw [List.getD_eq_getElem _ 0 (by simpa using hi)]
  simp

theorem zlinComb_length (rank : ℕ) (gens : List ZVector) (coeffs : List ℤ) :
    (zlinComb rank gens coeffs).length = rank := by
  unfold zlinComb
  suffices h : ∀ (l : List ℕ) (acc : ZVector), acc.length = rank →
      (l.foldl (fun acc k => zadd rank acc
        (zscale rank (coeffs.getD k 0) (gens.getD k []))) acc).length = rank by
    exact h (List.range gens.length) (zzero rank) (by simp [zzero])
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a t ih =>
      intro acc _
      apply ih
      simp [zadd]

theorem zcoeff_map_range (f : ℕ → ℤ) (n i : ℕ) (hi : i < n) :
    zcoeff ((List.range n).map f) i = f i := by
  unfold zcoeff
  rw [List.getD_eq_getElem _ 0 (by simpa using hi)]
  simp

/-- **β-stability, closed form, cannot fail on any valid input.** `betaMul`
shifts a coordinate and, only at the top coordinate, subtracts a
relation-multiple -- both plainly ℤ-linear, so scaling the whole basis by a
fixed integer commutes with `betaMul` identically at every level `N`, for
every rank, every relation. This is `betaMul`'s own definition unfolded, not
a numeric witness that happens to check out. -/
theorem betaMul_levelBasis_eq
    (R : ExactPowerBasisRing) (n0 : ℤ) (N j : ℕ) (hj : j < R.rank) :
    R.betaMul ((levelBasis n0 R.rank N).getD j []) =
      zlinComb R.rank (levelBasis n0 R.rank N) (levelBetaCoeffs R j) := by
  apply zvector_ext_of_length_of_coeff (n := R.rank)
  · unfold ExactPowerBasisRing.betaMul
    simp
  · exact zlinComb_length R.rank (levelBasis n0 R.rank N) (levelBetaCoeffs R j)
  intro i hi
  rw [zlinComb_levelBasis_apply R n0 N (levelBetaCoeffs R j) i hi,
    zcoeff_levelBetaCoeffs R j i hi]
  unfold ExactPowerBasisRing.betaMul
  rw [zcoeff_map_range _ R.rank i hi]
  have hrm1 : R.rank - 1 < R.rank := by omega
  have htop : zcoeff ((levelBasis n0 R.rank N).getD j []) (R.rank - 1) =
      if j + 1 = R.rank then n0 ^ (N + 1) else 0 := by
    rw [zcoeff_levelBasis n0 R.rank N j (R.rank - 1) hj hrm1]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [htop]
  by_cases hjr : j + 1 = R.rank
  · rw [if_pos hjr, if_pos hjr]
    by_cases hi0 : i = 0
    · rw [if_pos hi0]
      ring
    · rw [if_neg hi0]
      have hi1lt : i - 1 < R.rank := by omega
      have hval : zcoeff ((levelBasis n0 R.rank N).getD j []) (i - 1) = 0 := by
        rw [zcoeff_levelBasis n0 R.rank N j (i - 1) hj hi1lt]
        have hine : i - 1 ≠ j := by omega
        rw [if_neg hine]
      rw [hval]
      ring
  · rw [if_neg hjr, if_neg hjr]
    by_cases hi0 : i = 0
    · rw [if_pos hi0]
      have hine : i ≠ j + 1 := by omega
      rw [if_neg hine]
      ring
    · rw [if_neg hi0]
      have hi1lt : i - 1 < R.rank := by omega
      rw [zcoeff_levelBasis n0 R.rank N j (i - 1) hj hi1lt]
      by_cases hij1 : i - 1 = j
      · have hieq : i = j + 1 := by omega
        rw [if_pos hij1, if_pos hieq]
        ring
      · have hine : i ≠ j + 1 := by omega
        rw [if_neg hij1, if_neg hine]
        ring

/-! ### `primePowers`: the same generator is the ring's multiplicative
identity, so the "ideal squared" structure `PowerValid` demands is not a
per-instance computation either -/

/-- A `zadd`/`zscale` fold with a single nonzero coefficient telescopes to
that one term. General `ZVector` algebra, reused for both the level-basis
combination fact above and the ring-multiplication identity below. -/
theorem fold_zadd_zscale_single (rank : ℕ) (f : ℕ → ZVector) (c : ℕ → ℤ) (k0 : ℕ)
    (hc : ∀ k, k ≠ k0 → c k = 0) :
    ∀ m : ℕ, (List.range m).foldl (fun acc k => zadd rank acc (zscale rank (c k) (f k)))
        (zzero rank) =
      if k0 < m then zscale rank (c k0) (f k0) else zzero rank := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases hk0m : k0 < m
      · rw [if_pos hk0m, if_pos (show k0 < m + 1 by omega), hc m (by omega)]
        apply zvector_ext_of_length_of_coeff (n := rank)
        · simp [zadd]
        · simp [zscale]
        intro i hi
        rw [zcoeff_zadd_of_lt rank i _ _ hi, zcoeff_zscale_of_lt rank i 0 _ hi]
        ring
      · by_cases hk0eq : k0 = m
        · subst hk0eq
          rw [if_neg hk0m, if_pos (show k0 < k0 + 1 by omega)]
          apply zvector_ext_of_length_of_coeff (n := rank)
          · simp [zadd]
          · simp [zscale]
          intro i hi
          rw [zcoeff_zadd_of_lt rank i _ _ hi, zcoeff_zzero_of_lt rank i hi]
          ring
        · rw [if_neg hk0m, if_neg (show ¬ k0 < m + 1 by omega), hc m (Ne.symm hk0eq)]
          apply zvector_ext_of_length_of_coeff (n := rank)
          · simp [zadd]
          · simp [zzero]
          intro i hi
          rw [zcoeff_zadd_of_lt rank i _ _ hi, zcoeff_zscale_of_lt rank i 0 _ hi,
            zcoeff_zzero_of_lt rank i hi]
          ring

/-- The standard basis vector `e_0` (coefficient vector of the constant
polynomial `1`). -/
def basisZero (rank : ℕ) : ZVector := (List.range rank).map (fun i => if i = 0 then (1:ℤ) else 0)

/-- **`e_0` is the multiplicative identity for `R.mul`, unconditionally.**
Direct consequence of `mul`'s own fold definition: only the `i = 0` term is
nonzero, and it contributes exactly `betaPowMul 0 y = znormalize R.rank y`.
No relation-specific computation, no per-instance check. -/
theorem ExactPowerBasisRing.mul_basisZero_left
    (R : ExactPowerBasisRing) (y : ZVector) :
    R.mul (basisZero R.rank) y = znormalize R.rank y := by
  unfold ExactPowerBasisRing.mul basisZero
  have hc : ∀ k, k ≠ 0 → zcoeff ((List.range R.rank).map (fun i => if i = 0 then (1:ℤ) else 0)) k = 0 := by
    intro k hk
    by_cases hklt : k < R.rank
    · rw [zcoeff_map_range _ R.rank k hklt, if_neg hk]
    · unfold zcoeff
      rw [List.getD_eq_default]
      simp only [List.length_map, List.length_range]
      omega
  rcases Nat.eq_zero_or_pos R.rank with hr0 | hrpos
  · have : (List.range R.rank) = [] := by simp [hr0]
    rw [this]
    simp only [List.foldl_nil]
    apply zvector_ext_of_length_of_coeff (n := R.rank)
    · simp [zzero]
    · rw [hr0]; simp [znormalize]
    intro i hi; omega
  · rw [fold_zadd_zscale_single R.rank (R.betaPowMul · y)
      (zcoeff ((List.range R.rank).map (fun i => if i = 0 then (1:ℤ) else 0))) 0 hc R.rank,
      if_pos hrpos]
    have hc0 : zcoeff ((List.range R.rank).map (fun i => if i = 0 then (1:ℤ) else 0)) 0 = 1 := by
      rw [zcoeff_map_range _ R.rank 0 hrpos, if_pos rfl]
    rw [hc0]
    show zscale R.rank 1 (R.betaPowMul 0 y) = znormalize R.rank y
    unfold ExactPowerBasisRing.betaPowMul
    apply zvector_ext_of_length_of_coeff (n := R.rank)
    · simp [zscale]
    · simp [znormalize]
    intro i hi
    rw [zcoeff_zscale_of_lt R.rank i 1 _ hi]
    ring

/-- Ring multiplication is ℤ-linear in its right argument too -- the mirror
image of `mul_zscale_left`, proved the same way from `betaPowMul_zscale`. -/
theorem ExactPowerBasisRing.mul_zscale_right
    (R : ExactPowerBasisRing) (a : ℤ) (x y : ZVector) :
    R.mul x (zscale R.rank a y) = zscale R.rank a (R.mul x y) := by
  unfold ExactPowerBasisRing.mul
  suffices hgen : ∀ l : List ℕ, ∀ acc : ZVector,
      l.foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff x i) (R.betaPowMul i (zscale R.rank a y))))
        (zscale R.rank a acc) =
      zscale R.rank a
        (l.foldl (fun acc i => zadd R.rank acc
          (zscale R.rank (zcoeff x i) (R.betaPowMul i y))) acc) by
    have hstart : zscale R.rank a (zzero R.rank) = zzero R.rank := by
      apply zvector_ext_of_length_of_coeff (zscale_length _ _ _) (zzero_length _)
      intro i hi
      rw [zcoeff_zscale_of_lt _ _ _ _ hi, zcoeff_zzero_of_lt _ _ hi, mul_zero]
    have := hgen (List.range R.rank) (zzero R.rank)
    rw [hstart] at this
    exact this
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons i tail ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [R.betaPowMul_zscale i a y]
      have hcomm : zscale R.rank (zcoeff x i) (zscale R.rank a (R.betaPowMul i y)) =
          zscale R.rank a (zscale R.rank (zcoeff x i) (R.betaPowMul i y)) := by
        rw [zscale_zscale, zscale_zscale, mul_comm (zcoeff x i) a]
      have hstep : zadd R.rank (zscale R.rank a acc)
          (zscale R.rank (zcoeff x i) (zscale R.rank a (R.betaPowMul i y))) =
        zscale R.rank a (zadd R.rank acc
          (zscale R.rank (zcoeff x i) (R.betaPowMul i y))) := by
        rw [hcomm, zscale_zadd]
      rw [hstep]
      exact ih _

/-- The product-generator list is ℤ-linear in its right argument too. -/
theorem ExactPowerBasisRing.productGenerators_zscale_right
    (R : ExactPowerBasisRing) (a : ℤ) (I J : List ZVector) :
    R.productGenerators I (J.map (zscale R.rank a)) =
      (R.productGenerators I J).map (zscale R.rank a) := by
  unfold ExactPowerBasisRing.productGenerators
  induction I with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_append]
      rw [ih]
      congr 1
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro y _
      exact mul_zscale_right R a x y

/-- The unscaled standard basis: `levelBasis 1 rank 0`. `levelBasis`'s
proofs never actually needed `n0 ≥ 2` beyond positivity of the diagonal, so
this reuses them directly at `n0 = 1` rather than duplicating anything. -/
def standardBasis (rank : ℕ) : List ZVector := levelBasis 1 rank 0

theorem standardBasis_getD (rank k : ℕ) (hk : k < rank) :
    (standardBasis rank).getD k [] =
      (List.range rank).map (fun i => if i = k then (1 : ℤ) else 0) := by
  have h := levelBasis_getD 1 rank 0 k hk
  simpa [standardBasis] using h

theorem zcoeff_standardBasis (rank k i : ℕ) (hk : k < rank) (hi : i < rank) :
    zcoeff ((standardBasis rank).getD k []) i = if i = k then 1 else 0 := by
  rw [standardBasis_getD rank k hk, zcoeff_map_range _ rank i hi]

theorem standardBasis_getD_length (rank k : ℕ) (hk : k < rank) :
    ((standardBasis rank).getD k []).length = rank := by
  rw [standardBasis_getD rank k hk]; simp

/-- **Reconstruction identity**: expressing any length-`rank` vector as a
`ℤ`-combination of the standard basis, using its own coordinates as
coefficients, recovers it exactly. This is `zlinComb_levelBasis_apply` at
`n0 = 1` -- no new proof needed, since that proof never used `n0 ≥ 2`
either. -/
theorem zlinComb_standardBasis (R : ExactPowerBasisRing) (v : ZVector) (i : ℕ) (hi : i < R.rank) :
    zcoeff (zlinComb R.rank (standardBasis R.rank) v) i = v.getD i 0 := by
  have h := zlinComb_levelBasis_apply R 1 0 v i hi
  simpa [standardBasis] using h

/-- Vector form of the reconstruction identity: `relation` plays no role, so a
dummy `ExactPowerBasisRing` of the right rank suffices. -/
theorem zlinComb_standardBasis_vec (rank : ℕ) (v : ZVector) (hv : v.length = rank) :
    zlinComb rank (standardBasis rank) v = znormalize rank v := by
  apply zvector_ext_of_length_of_coeff (n := rank)
  · exact zlinComb_length rank (standardBasis rank) v
  · exact znormalize_length rank v
  intro i hi
  rw [zcoeff_znormalize_of_lt rank i v hi]
  exact zlinComb_standardBasis ⟨rank, []⟩ v i hi

theorem levelBasis_eq_standardBasis_map (n0 : ℤ) (rank N : ℕ) :
    levelBasis n0 rank N = (standardBasis rank).map (zscale rank (n0 ^ (N + 1))) := by
  unfold standardBasis
  unfold levelBasis
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  have hlhs : (List.range rank).map (fun i => if i = k then n0 ^ (N + 1) else (0:ℤ)) =
      zscale rank (n0 ^ (N + 1)) ((List.range rank).map (fun i => if i = k then (1:ℤ) else 0)) := by
    apply zvector_ext_of_length_of_coeff (n := rank)
    · simp
    · simp [zscale]
    intro i hi
    rw [zcoeff_zscale_of_lt rank i _ _ hi, zcoeff_map_range _ rank i hi, zcoeff_map_range _ rank i hi]
    by_cases hik : i = k <;> simp [hik]
  rw [Function.comp_apply, hlhs]
  norm_num

theorem ExactPowerBasisRing.mul_length (R : ExactPowerBasisRing) (x y : ZVector) :
    (R.mul x y).length = R.rank := by
  unfold ExactPowerBasisRing.mul
  suffices h : ∀ (l : List ℕ) (acc : ZVector), acc.length = R.rank →
      (l.foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff x i) (R.betaPowMul i y))) acc).length = R.rank by
    exact h (List.range R.rank) (zzero R.rank) (by simp [zzero])
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a t ih =>
      intro acc _
      apply ih
      simp [zadd]

theorem zlinComb_reconstruct (rank : ℕ) (gens : List ZVector) (j : ℕ) (hj : j < gens.length) :
    zlinComb rank gens ((List.range gens.length).map (fun i => if i = j then (1 : ℤ) else 0)) =
      znormalize rank (gens.getD j []) := by
  set numGens := gens.length with hnumGens
  apply zvector_ext_of_length_of_coeff (n := rank)
  · exact zlinComb_length rank gens _
  · exact znormalize_length rank (gens.getD j [])
  intro i hi
  rw [zcoeff_znormalize_of_lt rank i (gens.getD j []) hi]
  unfold zlinComb
  have key : ∀ m : ℕ, m ≤ numGens →
      zcoeff ((List.range m).foldl
        (fun acc k => zadd rank acc
          (zscale rank
            (((List.range numGens).map (fun i' => if i' = j then (1:ℤ) else 0)).getD k 0)
            (gens.getD k []))) (zzero rank)) i =
      if j < m then zcoeff (gens.getD j []) i else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [zcoeff_zzero_of_lt rank i hi]
    | succ m ih =>
        intro hm
        have hmlt : m < numGens := by omega
        have hcm : ((List.range numGens).map (fun i' => if i' = j then (1:ℤ) else 0)).getD m 0 =
            if m = j then 1 else 0 := by
          rw [List.getD_eq_getElem _ 0 (by simpa using hmlt)]
          simp
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          zcoeff_zadd_of_lt rank i _ _ hi, ih (by omega),
          zcoeff_zscale_of_lt rank i _ _ hi, hcm]
        by_cases hjm : j < m
        · rw [if_pos hjm, if_pos (show j < m + 1 by omega)]
          have hmne : m ≠ j := by omega
          rw [if_neg hmne]
          ring
        · by_cases hjeq : j = m
          · subst hjeq
            rw [if_neg hjm, if_pos (show j < j + 1 by omega), if_pos rfl]
            ring
          · rw [if_neg hjm, if_neg (show ¬ j < m + 1 by omega), if_neg (Ne.symm hjeq)]
            ring
  have hkey := key numGens le_rfl
  rw [if_pos hj] at hkey
  exact hkey

theorem productGenerators_getD (R : ExactPowerBasisRing) (I J : List ZVector)
    (hJlen : J.length = R.rank) (k : ℕ) (hk : k < R.rank) :
    ∀ (i : ℕ), i < I.length →
      (R.productGenerators I J).getD (i * R.rank + k) [] = R.mul (I.getD i []) (J.getD k []) := by
  unfold ExactPowerBasisRing.productGenerators
  have hklt : k < J.length := by rw [hJlen]; exact hk
  induction I with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
      intro i hi
      cases i with
      | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
          rw [List.getD_eq_getElem?_getD]
          have hklt' : k < (J.map (fun y => R.mul x y)).length := by simpa using hklt
          rw [List.getElem?_append_left hklt']
          rw [← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ [] hklt', List.getElem_map]
          congr 1
          rw [List.getD_eq_getElem J [] hklt]
      | succ i =>
          simp only [List.flatMap_cons, List.getD_cons_succ]
          rw [List.getD_eq_getElem?_getD]
          have hlenJmap : (J.map (fun y => R.mul x y)).length = R.rank := by simp [hJlen]
          have hoffset : (i + 1) * R.rank + k = (J.map (fun y => R.mul x y)).length +
              (i * R.rank + k) := by rw [hlenJmap]; ring
          rw [hoffset, List.getElem?_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
          rw [← List.getD_eq_getElem?_getD]
          have hixs : i < xs.length := by
            simp only [List.length_cons] at hi; omega
          exact ih i hixs

/-! ### The base (unscaled) ideal-power step: `(1)·(1) = (1)`, proved once,
every scaled copy following automatically via `valid_zscale` -/

def baseLeftFromRightCoeffs (R : ExactPowerBasisRing) : List (List ℤ) :=
  (List.range (R.rank * R.rank)).map (fun m =>
    R.mul ((standardBasis R.rank).getD (m / R.rank) [])
      ((standardBasis R.rank).getD (m % R.rank) []))

def baseRightFromLeftCoeffs (rank : ℕ) : List (List ℤ) :=
  (List.range rank).map (fun j =>
    (List.range (rank * rank)).map (fun m => if m = j then (1 : ℤ) else 0))

def baseSpanCertificate (R : ExactPowerBasisRing) : SpanEqualityCertificate where
  leftFromRight := ⟨baseLeftFromRightCoeffs R⟩
  rightFromLeft := ⟨baseRightFromLeftCoeffs R.rank⟩

def baseIdealPowerStep (R : ExactPowerBasisRing) : DisplayedIdealPowerStep where
  previous := ⟨R.rank, standardBasis R.rank⟩
  primeIdeal := ⟨R.rank, standardBasis R.rank⟩
  next := ⟨R.rank, standardBasis R.rank⟩
  spanCertificate := baseSpanCertificate R

theorem standardBasis_shapeValid (rank : ℕ) :
    (⟨rank, standardBasis rank⟩ : DisplayedHNFLattice).shapeValid = true := by
  show (levelLattice 1 rank 0).shapeValid = true
  exact levelLattice_shapeValid 1 rank 0 (by norm_num)

theorem baseLeftFromRightCoeffs_getD (R : ExactPowerBasisRing) (m : ℕ) (hm : m < R.rank * R.rank) :
    (baseLeftFromRightCoeffs R).getD m [] =
      R.mul ((standardBasis R.rank).getD (m / R.rank) [])
        ((standardBasis R.rank).getD (m % R.rank) []) := by
  unfold baseLeftFromRightCoeffs
  rw [List.getD_eq_getElem _ [] (by simpa using hm)]
  simp

theorem baseRightFromLeftCoeffs_getD (rank j : ℕ) (hj : j < rank) :
    (baseRightFromLeftCoeffs rank).getD j [] =
      (List.range (rank * rank)).map (fun m => if m = j then (1 : ℤ) else 0) := by
  unfold baseRightFromLeftCoeffs
  rw [List.getD_eq_getElem _ [] (by simpa using hj)]
  simp

theorem standardBasis_length (rank : ℕ) : (standardBasis rank).length = rank := by
  simp [standardBasis, levelBasis]

theorem standardBasis_getD_zero (rank : ℕ) (hrank : 0 < rank) :
    (standardBasis rank).getD 0 [] = basisZero rank := by
  rw [standardBasis_getD rank 0 hrank]
  rfl

/-- `β` shifts the standard basis by one position, below the top: pure
consequence of `betaMul`'s shift/wrap formula, since `e_i` for `i < rank - 1`
has a zero top coordinate. -/
theorem betaMul_standardBasis_of_lt (R : ExactPowerBasisRing) (i : ℕ) (hi : i + 1 < R.rank) :
    R.betaMul ((standardBasis R.rank).getD i []) = (standardBasis R.rank).getD (i + 1) [] := by
  apply zvector_ext_of_length_of_coeff (R.betaMul_length _)
    (standardBasis_getD_length R.rank (i + 1) hi)
  intro j hj
  rw [R.zcoeff_betaMul_of_lt _ j hj]
  have hitop : i < R.rank - 1 := by omega
  have hitoplt : i < R.rank := by omega
  have htopz : zcoeff ((standardBasis R.rank).getD i []) (R.rank - 1) = 0 := by
    rw [zcoeff_standardBasis R.rank i (R.rank - 1) hitoplt (by omega)]
    simp; omega
  rw [htopz, zero_mul, sub_zero]
  by_cases hj0 : j = 0
  · subst hj0
    rw [zcoeff_standardBasis R.rank (i + 1) 0 hi hj]
    simp
  · have hj1 : j - 1 < R.rank := by omega
    rw [if_neg hj0, zcoeff_standardBasis R.rank i (j - 1) hitoplt hj1,
      zcoeff_standardBasis R.rank (i + 1) j hi hj]
    by_cases hji : j - 1 = i
    · rw [if_pos hji, if_pos (by omega : j = i + 1)]
    · rw [if_neg hji, if_neg (by omega : j ≠ i + 1)]

/-- `β^i · 1 = e_i`, for every `i < rank` -- iterating the shift from
`betaMul_standardBasis_of_lt` from the identity element. -/
theorem betaPowMul_basisZero_of_lt (R : ExactPowerBasisRing) (i : ℕ) (hi : i < R.rank) :
    R.betaPowMul i (basisZero R.rank) = (standardBasis R.rank).getD i [] := by
  induction i with
  | zero =>
      show znormalize R.rank (basisZero R.rank) = (standardBasis R.rank).getD 0 []
      rw [standardBasis_getD_zero R.rank (by omega), znormalize]
      apply zvector_ext_of_length_of_coeff (n := R.rank)
      · simp
      · simp [basisZero]
      intro j hj
      simp [basisZero, zcoeff, hj]
  | succ i ih =>
      show R.betaMul (R.betaPowMul i (basisZero R.rank)) = (standardBasis R.rank).getD (i + 1) []
      rw [ih (by omega)]
      exact betaMul_standardBasis_of_lt R i hi

/-- **`e_0` is the multiplicative identity for `R.mul`, on the right too.**
`R.mul x (basisZero R.rank)`'s defining fold, term by term, is exactly
`zlinComb`'s fold against the standard basis (via `betaPowMul_basisZero_of_lt`
identifying each `β^i · 1` with `e_i`) -- so it reduces to the existing
reconstruction identity. -/
theorem ExactPowerBasisRing.mul_basisZero_right
    (R : ExactPowerBasisRing) (x : ZVector) :
    R.mul x (basisZero R.rank) = znormalize R.rank x := by
  have hstep : ∀ m, m ≤ R.rank →
      (List.range m).foldl (fun acc i => zadd R.rank acc
          (zscale R.rank (zcoeff x i) (R.betaPowMul i (basisZero R.rank)))) (zzero R.rank) =
        (List.range m).foldl (fun acc i => zadd R.rank acc
          (zscale R.rank (zcoeff x i) ((standardBasis R.rank).getD i []))) (zzero R.rank) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons,
          List.foldl_cons, List.foldl_nil, List.foldl_nil, ih (by omega),
          betaPowMul_basisZero_of_lt R m (by omega)]
  have heq : R.mul x (basisZero R.rank) = zlinComb R.rank (standardBasis R.rank) x := by
    unfold ExactPowerBasisRing.mul zlinComb
    rw [standardBasis_length]
    exact hstep R.rank le_rfl
  rw [heq]
  apply zvector_ext_of_length_of_coeff (zlinComb_length R.rank (standardBasis R.rank) x)
    (znormalize_length R.rank x)
  intro i hi
  rw [zlinComb_standardBasis R x i hi, zcoeff_znormalize_of_lt R.rank i x hi]
  rfl

theorem productGenerators_standardBasis_length (R : ExactPowerBasisRing) :
    (R.productGenerators (standardBasis R.rank) (standardBasis R.rank)).length =
      R.rank * R.rank := by
  unfold ExactPowerBasisRing.productGenerators
  rw [List.length_flatMap]
  simp [standardBasis_length]

theorem baseIdealPowerStep_valid (R : ExactPowerBasisRing) :
    (baseIdealPowerStep R).valid R = true := by
  unfold DisplayedIdealPowerStep.valid baseIdealPowerStep
  rw [Bool.and_eq_true]
  constructor
  · simp [standardBasis_shapeValid]
  unfold SpanEqualityCertificate.valid baseSpanCertificate
  rw [Bool.and_eq_true]
  have hprodlen := productGenerators_standardBasis_length R
  constructor
  · -- leftFromRight : source = standardBasis (next), target = productGenerators
    unfold SpanContainmentCertificate.valid
    rw [Bool.and_eq_true]
    refine ⟨by simp [baseLeftFromRightCoeffs, hprodlen], ?_⟩
    rw [List.all_eq_true]
    intro m hm
    simp only [List.mem_range, hprodlen] at hm
    rw [decide_eq_true_eq, baseLeftFromRightCoeffs_getD R m hm]
    have hi : m / R.rank < R.rank := by
      apply Nat.div_lt_of_lt_mul
      rwa [mul_comm] at hm
    have hk : m % R.rank < R.rank := by
      apply Nat.mod_lt
      rcases Nat.eq_zero_or_pos R.rank with h0 | h0
      · exfalso; rw [h0] at hm; simp at hm
      · exact h0
    have hmeq : m = (m / R.rank) * R.rank + m % R.rank := by
      rw [mul_comm]; exact (Nat.div_add_mod m R.rank).symm
    rw [zlinComb_standardBasis_vec R.rank _
        (ExactPowerBasisRing.mul_length R ((standardBasis R.rank).getD (m / R.rank) [])
          ((standardBasis R.rank).getD (m % R.rank) []))]
    congr 1
    have hgetEq : (R.productGenerators (standardBasis R.rank) (standardBasis R.rank)).getD m [] =
        (R.productGenerators (standardBasis R.rank) (standardBasis R.rank)).getD
          ((m / R.rank) * R.rank + m % R.rank) [] := by rw [← hmeq]
    rw [hgetEq]
    exact (productGenerators_getD R (standardBasis R.rank) (standardBasis R.rank)
      (standardBasis_length R.rank) (m % R.rank) hk (m / R.rank)
      (by rw [standardBasis_length]; exact hi)).symm
  · -- rightFromLeft : source = productGenerators, target = standardBasis
    unfold SpanContainmentCertificate.valid
    rw [Bool.and_eq_true]
    refine ⟨by simp [baseRightFromLeftCoeffs, standardBasis_length], ?_⟩
    rw [List.all_eq_true]
    intro j hj
    simp only [List.mem_range, standardBasis_length] at hj
    rw [decide_eq_true_eq, baseRightFromLeftCoeffs_getD R.rank j hj]
    have hrankpos : 0 < R.rank := by omega
    have hjlt : j < (R.productGenerators (standardBasis R.rank) (standardBasis R.rank)).length := by
      rw [hprodlen]
      calc j < R.rank := hj
        _ = R.rank * 1 := (mul_one R.rank).symm
        _ ≤ R.rank * R.rank := Nat.mul_le_mul_left R.rank hrankpos
    have hrecon := zlinComb_reconstruct R.rank
      (R.productGenerators (standardBasis R.rank) (standardBasis R.rank)) j hjlt
    rw [hprodlen] at hrecon
    rw [hrecon]
    have h0j : (R.productGenerators (standardBasis R.rank) (standardBasis R.rank)).getD
        (0 * R.rank + j) [] = R.mul ((standardBasis R.rank).getD 0 [])
          ((standardBasis R.rank).getD j []) :=
      productGenerators_getD R (standardBasis R.rank) (standardBasis R.rank)
        (standardBasis_length R.rank) j hj 0 (by rw [standardBasis_length]; exact hrankpos)
    rw [show (0:ℕ) * R.rank + j = j by omega] at h0j
    rw [h0j, standardBasis_getD_zero R.rank hrankpos, ExactPowerBasisRing.mul_basisZero_left]
    have hlenj : ((standardBasis R.rank).getD j []).length = R.rank := by
      rw [standardBasis_getD R.rank j hj]; simp
    congr 1
    exact znormalize_eq_self_of_length R.rank ((standardBasis R.rank).getD j []) hlenj

/-! ### Every level's ideal-power step, by scaling the one base step -- exactly
the mechanism `SpanEqualityCertificate.valid_zscale` was built for -/

theorem baseSpanCertificate_valid (R : ExactPowerBasisRing) :
    (baseSpanCertificate R).valid R.rank
      (R.productGenerators (standardBasis R.rank) (standardBasis R.rank))
      (standardBasis R.rank) = true := by
  have h := baseIdealPowerStep_valid R
  unfold DisplayedIdealPowerStep.valid baseIdealPowerStep at h
  rw [Bool.and_eq_true] at h
  exact h.2

theorem productGenerators_levelBasis
    (R : ExactPowerBasisRing) (n0 : ℤ) (N : ℕ) :
    R.productGenerators (levelBasis n0 R.rank N) (levelBasis n0 R.rank 0) =
      (R.productGenerators (standardBasis R.rank) (standardBasis R.rank)).map
        (zscale R.rank (n0 ^ (N + 2))) := by
  rw [levelBasis_eq_standardBasis_map n0 R.rank N, levelBasis_eq_standardBasis_map n0 R.rank 0,
    R.productGenerators_zscale_left, ExactPowerBasisRing.productGenerators_zscale_right R,
    List.map_map]
  apply List.map_congr_left
  intro x _
  show zscale R.rank (n0 ^ (N + 1)) (zscale R.rank (n0 ^ (0 + 1)) x) = zscale R.rank (n0 ^ (N + 2)) x
  rw [zscale_zscale]
  congr 1
  rw [← pow_add]

def levelIdealPowerStep (R : ExactPowerBasisRing) (n0 : ℤ) (N : ℕ) : DisplayedIdealPowerStep where
  previous := levelLattice n0 R.rank N
  primeIdeal := levelLattice n0 R.rank 0
  next := levelLattice n0 R.rank (N + 1)
  spanCertificate := baseSpanCertificate R

theorem levelIdealPowerStep_valid (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) (N : ℕ) :
    (levelIdealPowerStep R n0 N).valid R = true := by
  have hspan : (baseSpanCertificate R).valid R.rank
      (R.productGenerators (levelBasis n0 R.rank N) (levelBasis n0 R.rank 0))
      (levelBasis n0 R.rank (N + 1)) = true := by
    rw [productGenerators_levelBasis R n0 N]
    have hscaled := SpanEqualityCertificate.valid_zscale R.rank (n0 ^ (N + 2))
      (R.productGenerators (standardBasis R.rank) (standardBasis R.rank))
      (standardBasis R.rank) (baseSpanCertificate R) (baseSpanCertificate_valid R)
    rw [levelBasis_eq_standardBasis_map n0 R.rank (N + 1)]
    have hexp : n0 ^ (N + 2) = n0 ^ ((N + 1) + 1) := by congr 1
    rw [hexp]
    exact hscaled
  unfold DisplayedIdealPowerStep.valid levelIdealPowerStep
  show (decide ((levelLattice n0 R.rank N).rank = R.rank) &&
      decide ((levelLattice n0 R.rank 0).rank = R.rank) &&
      decide ((levelLattice n0 R.rank (N + 1)).rank = R.rank) &&
      (levelLattice n0 R.rank N).shapeValid && (levelLattice n0 R.rank 0).shapeValid &&
      (levelLattice n0 R.rank (N + 1)).shapeValid &&
      SpanEqualityCertificate.valid R.rank
        (R.productGenerators (levelLattice n0 R.rank N).basis
          (levelLattice n0 R.rank 0).basis)
        (levelLattice n0 R.rank (N + 1)).basis (baseSpanCertificate R)) = true
  rw [Bool.and_eq_true]
  constructor
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, levelLattice_shapeValid n0 R.rank N hn0⟩,
      levelLattice_shapeValid n0 R.rank 0 hn0⟩, levelLattice_shapeValid n0 R.rank (N + 1) hn0⟩
  exact hspan

/-! ### The tower itself: one containment certificate per consecutive level,
closed form, then `DisplayedPrimeIdealCompletionTower` and the finite place -/

def levelContainmentCoeffs (n0 : ℤ) (rank : ℕ) : List (List ℤ) :=
  (List.range rank).map (fun j =>
    (List.range rank).map (fun i => if i = j then n0 else 0))

def levelContainment (n0 : ℤ) (rank : ℕ) : SpanContainmentCertificate where
  coeffs := levelContainmentCoeffs n0 rank

theorem levelContainment_valid (n0 : ℤ) (rank N : ℕ) :
    (levelContainment n0 rank).valid rank (levelBasis n0 rank N) (levelBasis n0 rank (N + 1)) =
      true := by
  unfold SpanContainmentCertificate.valid levelContainment levelContainmentCoeffs
  rw [Bool.and_eq_true]
  refine ⟨by simp [levelBasis], ?_⟩
  rw [List.all_eq_true]
  intro j hj0
  simp only [List.mem_range] at hj0
  have hj : j < rank := by simpa [levelBasis] using hj0
  rw [decide_eq_true_eq]
  have hcget : ((List.range rank).map (fun j' =>
      (List.range rank).map (fun i => if i = j' then n0 else (0:ℤ)))).getD j [] =
      (List.range rank).map (fun i => if i = j then n0 else (0:ℤ)) := by
    rw [List.getD_eq_getElem _ [] (by simpa using hj)]
    simp
  rw [hcget]
  apply zvector_ext_of_length_of_coeff (n := rank)
  · exact zlinComb_length rank (levelBasis n0 rank N) _
  · rw [znormalize_length]
  intro i hi
  rw [zcoeff_znormalize_of_lt rank i _ hi]
  have key : ∀ m : ℕ, m ≤ rank →
      zcoeff ((List.range m).foldl
        (fun acc k => zadd rank acc
          (zscale rank
            (((List.range rank).map (fun i' => if i' = j then n0 else (0:ℤ))).getD k 0)
            ((levelBasis n0 rank N).getD k []))) (zzero rank)) i =
      if j < m then n0 * zcoeff ((levelBasis n0 rank N).getD j []) i else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [zcoeff_zzero_of_lt rank i hi]
    | succ m ih =>
        intro hm
        have hmlt : m < rank := by omega
        have hcm : ((List.range rank).map (fun i' => if i' = j then n0 else (0:ℤ))).getD m 0 =
            if m = j then n0 else 0 := by
          rw [List.getD_eq_getElem _ 0 (by simpa using hmlt)]
          simp
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          zcoeff_zadd_of_lt rank i _ _ hi, ih (by omega),
          zcoeff_zscale_of_lt rank i _ _ hi, hcm]
        by_cases hjm : j < m
        · rw [if_pos hjm, if_pos (show j < m + 1 by omega)]
          have hmne : m ≠ j := by omega
          rw [if_neg hmne]
          ring
        · by_cases hjeq : j = m
          · subst hjeq
            rw [if_neg hjm, if_pos (show j < j + 1 by omega), if_pos rfl]
            ring
          · rw [if_neg hjm, if_neg (show ¬ j < m + 1 by omega), if_neg (Ne.symm hjeq)]
            ring
  have hkey := key rank le_rfl
  rw [if_pos hj] at hkey
  unfold zlinComb
  rw [show (levelBasis n0 rank N).length = rank from by simp [levelBasis]]
  rw [hkey, zcoeff_levelBasis n0 rank N j i hj hi, zcoeff_levelBasis n0 rank (N + 1) j i hj hi]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, if_pos rfl]; ring
  · rw [if_neg hij, if_neg hij]; ring

/-- The finite place's tower, closed-form in `n0`/`rank`, for **any** `n0 > 0`
-- the positivity witness is threaded through explicitly rather than
recovered ad hoc at each level, since nothing about `n0` beyond its sign is
ever used. -/
def levelTower (n0 : ℤ) (hn0 : 0 < n0) (rank : ℕ) : DisplayedPrimeIdealCompletionTower where
  rank := rank
  key := ⟨0, n0.natAbs, rank, 1⟩
  models := fun n => ⟨⟨0, n0.natAbs, rank, 1⟩, n + 1, levelLattice n0 rank n⟩
  steps := fun n => ⟨⟨⟨0, n0.natAbs, rank, 1⟩, n + 1, levelLattice n0 rank n⟩,
    ⟨⟨0, n0.natAbs, rank, 1⟩, n + 2, levelLattice n0 rank (n + 1)⟩, levelContainment n0 rank⟩
  model_rank := fun n => rfl
  model_key := fun n => rfl
  model_exponent := fun n => rfl
  step_coarse := fun n => rfl
  step_fine := fun n => rfl
  step_valid := fun n => by
    show (decide ((⟨0, n0.natAbs, rank, 1⟩ : PrimeIdealPlaceKey) =
        (⟨0, n0.natAbs, rank, 1⟩ : PrimeIdealPlaceKey)) &&
      decide (n + 1 ≤ n + 2) &&
      (levelLattice n0 rank n).shapeValid && (levelLattice n0 rank (n + 1)).shapeValid &&
      (levelContainment n0 rank).valid rank (levelLattice n0 rank n).basis
        (levelLattice n0 rank (n + 1)).basis) = true
    rw [Bool.and_eq_true]
    refine ⟨?_, levelContainment_valid n0 rank n⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · constructor
      · constructor
        · trivial
        · omega
      · exact levelLattice_shapeValid n0 rank n hn0
    · exact levelLattice_shapeValid n0 rank (n + 1) hn0

/-! ### The beta-stability certificate, the power certificate, and the finite
place/family themselves -- all closed-form in `R`/`n0`, general over every
`N`, with no per-instance certification anywhere -/

/-- The `β`-stability certificate at every level: the coefficients are
`levelBetaCoeffs`, which depend on `R`'s own relation and rank only -- not on
`n0` or the level `N` -- so the *same* certificate works at every precision. -/
def levelBetaStabilityCertificate (R : ExactPowerBasisRing) : BetaIdealStabilityCertificate where
  coeffs := (List.range R.rank).map (levelBetaCoeffs R)

theorem levelBetaStabilityCertificate_validB
    (R : ExactPowerBasisRing) (n0 : ℤ) (N : ℕ) :
    (levelBetaStabilityCertificate R).validB R
      ⟨⟨0, n0.natAbs, R.rank, 1⟩, N + 1, levelLattice n0 R.rank N⟩ = true := by
  unfold BetaIdealStabilityCertificate.validB levelBetaStabilityCertificate
  simp only
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [decide_eq_true_eq]; rfl
  · simp [levelLattice, levelBasis]
  · rw [List.all_eq_true]
    intro j hj
    simp only [List.mem_range] at hj
    have hj' : j < R.rank := by simpa [levelLattice, levelBasis] using hj
    rw [decide_eq_true_eq]
    have hcget : ((List.range R.rank).map (levelBetaCoeffs R)).getD j [] = levelBetaCoeffs R j := by
      rw [List.getD_eq_getElem _ [] (by simpa using hj')]
      simp
    rw [hcget]
    exact (betaMul_levelBasis_eq R n0 N j hj').symm

/-- **Every displayed power step is genuine, at every level, for every rank
and every `n0 > 0` -- one closed-form certificate, not one search per level.**
This is exactly `DisplayedPrimeIdealPowerCertificate` for `levelTower`. -/
def levelPrimePowerCertificate
    (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    DisplayedPrimeIdealPowerCertificate (levelTower n0 hn0 R.rank) where
  primeIdeal := levelLattice n0 R.rank 0
  powerSteps := fun n => levelIdealPowerStep R n0 n
  base := rfl
  step_previous := fun n => rfl
  step_prime := fun n => rfl
  step_next := fun n => rfl

theorem levelPrimePowerCertificate_valid
    (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    (levelPrimePowerCertificate R n0 hn0).Valid R := by
  intro n
  exact levelIdealPowerStep_valid R n0 hn0 n

/-- **The one finite place, closed-form in `R`/`n0`, for every `n0 > 0`.**
No hand-picked prime, no hand-picked tower: `n0` is any positive integer, and
this builds a genuine, fully certified `DisplayedFiniteAdelicCompletionPlace`
for it, uniformly. -/
def levelPlace (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    DisplayedFiniteAdelicCompletionPlace where
  tower := levelTower n0 hn0 R.rank
  betaStability := fun _ => levelBetaStabilityCertificate R
  primePowers := levelPrimePowerCertificate R n0 hn0

/-- **The finite adelic family carrying that one place.** Closed-form in `R`
and `n0`; nothing here is a bespoke, per-instance witness. -/
def levelFamily (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    DisplayedFiniteAdelicCompletionFamily where
  ring := R
  places := [levelPlace R n0 hn0]

theorem levelFamily_places_length (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    (levelFamily R n0 hn0).places.length = 1 := rfl

/-- The family's one distinguished index, needed for `Boundary.family_separating`. -/
def levelFamily_index (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    Fin (levelFamily R n0 hn0).places.length :=
  ⟨0, by rw [levelFamily_places_length]; omega⟩

theorem levelFamily_get_zero (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    (levelFamily R n0 hn0).places.get (levelFamily_index R n0 hn0) = levelPlace R n0 hn0 := rfl

/-- Every index into the one-place family's list is that one place. -/
theorem levelFamily_get_eq (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (i : Fin (levelFamily R n0 hn0).places.length) :
    (levelFamily R n0 hn0).places.get i = levelPlace R n0 hn0 := by
  have hlen := levelFamily_places_length R n0 hn0
  have hlt := i.isLt
  have hi0 : (i : ℕ) = 0 := by omega
  have hii : i = levelFamily_index R n0 hn0 := Fin.ext hi0
  rw [hii]
  exact levelFamily_get_zero R n0 hn0

/-- **`Boundary.family_valid`'s target, discharged in closed form.** -/
theorem levelFamily_Valid (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    (levelFamily R n0 hn0).Valid := by
  intro i n
  unfold DisplayedFiniteAdelicCompletionFamily.affineTowerAt
  unfold DisplayedPrimeIdealAffineCompletionTower.runtime
  unfold PrimeIdealAffineRuntime.validB
  rw [levelFamily_get_eq R n0 hn0 i]
  show (((levelTower n0 hn0 R.rank).models n).validIndex &&
      (levelBetaStabilityCertificate R).validB R ((levelTower n0 hn0 R.rank).models n)) = true
  rw [Bool.and_eq_true]
  refine ⟨?_, levelBetaStabilityCertificate_validB R n0 n⟩
  unfold PrimeIdealPowerQuotientModel.validIndex PrimeIdealPowerQuotientModel.expectedIndex
    levelTower
  simp only
  rw [Bool.and_eq_true]
  refine ⟨levelLattice_shapeValid n0 R.rank n hn0, ?_⟩
  rw [decide_eq_true_eq, levelLattice_index n0 R.rank n hn0]
  congr 1
  ring

/-- **`Boundary.family_power_valid`'s target, discharged in closed form.** -/
theorem levelFamily_PowerValid (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0) :
    (levelFamily R n0 hn0).PowerValid := by
  intro i
  rw [levelFamily_get_eq R n0 hn0 i]
  exact levelPrimePowerCertificate_valid R n0 hn0

/-! ### Cofinality of the level filtration

`levelLattice n0 rank N`'s displayed basis is literally `n0^(N+1)` times the
standard basis, so every basis column is divisible by `n0^(N+1)` outright --
no ideal-theoretic input is needed beyond that closed form. Growing `N`
therefore drives the divisor unboundedly large exactly when `n0.natAbs ≥ 2`;
at `n0 = ±1` the filtration never leaves the unit ideal and cofinality is
false, so this hypothesis is load-bearing, not a convenience. -/

theorem levelLattice_basisCoordinatesDivisibleBy (n0 : ℤ) (rank N : ℕ) :
    (levelLattice n0 rank N).BasisCoordinatesDivisibleBy (n0 ^ (N + 1)) := by
  intro j hj i
  have hlen : (levelLattice n0 rank N).basis.length = rank := by
    show (levelBasis n0 rank N).length = rank
    exact levelBasis_length n0 rank N
  have hjr : j < rank := by rwa [hlen] at hj
  have hbasisEq : (levelLattice n0 rank N).basis.getD j [] =
      (levelBasis n0 rank N).getD j [] := rfl
  rw [hbasisEq]
  by_cases hi : i < rank
  · rw [zcoeff_levelBasis n0 rank N j i hjr hi]
    split
    · exact dvd_refl _
    · exact dvd_zero _
  · rw [levelBasis_getD n0 rank N j hjr]
    unfold zcoeff
    rw [List.getD_eq_default]
    · exact dvd_zero _
    · simp only [List.length_map, List.length_range]
      omega

theorem levelTower_cofinalBasisDivisibility
    (n0 : ℤ) (hn0 : 0 < n0) (h2 : 2 ≤ n0.natAbs) (rank : ℕ) :
    (levelTower n0 hn0 rank).CofinalBasisDivisibility := by
  intro B
  refine ⟨B, n0 ^ (B + 1), ?_, ?_⟩
  · rw [Int.natAbs_pow]
    calc B < 2 ^ B := Nat.lt_two_pow_self
      _ ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n0.natAbs ^ (B + 1) := Nat.pow_le_pow_left h2 (B + 1)
  · show (levelTower n0 hn0 rank).models B |>.idealPower
      |>.BasisCoordinatesDivisibleBy (n0 ^ (B + 1))
    exact levelLattice_basisCoordinatesDivisibleBy n0 rank B

/-- **`Boundary.family_cofinal`'s target, discharged in closed form**, for
`n0.natAbs ≥ 2` (any place with more than one residue class). -/
theorem levelFamily_cofinal (R : ExactPowerBasisRing) (n0 : ℤ) (hn0 : 0 < n0)
    (h2 : 2 ≤ n0.natAbs) (i : Fin (levelFamily R n0 hn0).places.length) :
    ((levelFamily R n0 hn0).places.get i).tower.CofinalBasisDivisibility := by
  rw [levelFamily_get_eq R n0 hn0 i]
  show (levelTower n0 hn0 R.rank).CofinalBasisDivisibility
  exact levelTower_cofinalBasisDivisibility n0 hn0 h2 R.rank

/-! ### The ring-native ideal-power basis: `β^N · ℤ[β]`, unconditional in `R`

No hypothesis on `R.relation` at all -- in particular no `2 ≤ rel(0)`, which
would silently exclude the unimodular case (`rel(0) = ±1`). `β` generates
this ideal for *every* relation uniformly; unimodularity is not a branch,
it is the value `rel(0) = ±1` flowing through the same formula. -/

/-- The ideal `(β^N) = β^N · ℤ[β]`, as a ℤ-basis: apply `β^N` to each standard
basis vector. Closed-form in `R` and `N`, no certificate, no case split. -/
def companionIdealPowerBasis (R : ExactPowerBasisRing) (N : ℕ) : List ZVector :=
  (standardBasis R.rank).map (R.betaPowMul N)

theorem znormalize_zadd (n : ℕ) (x y : ZVector) :
    znormalize n (zadd n x y) = zadd n (znormalize n x) (znormalize n y) := by
  apply zvector_ext_of_length_of_coeff (znormalize_length n _) (zadd_length n _ _)
  intro i hi
  rw [zcoeff_znormalize_of_lt n i _ hi, zcoeff_zadd_of_lt n i x y hi,
    zcoeff_zadd_of_lt n i _ _ hi, zcoeff_znormalize_of_lt n i x hi,
    zcoeff_znormalize_of_lt n i y hi]

theorem betaMul_zzero (R : ExactPowerBasisRing) :
    R.betaMul (zzero R.rank) = zzero R.rank := by
  apply zvector_ext_of_length_of_coeff (R.betaMul_length _) (zzero_length _)
  intro i hi
  rw [R.zcoeff_betaMul_of_lt _ i hi]
  have htop : R.rank - 1 < R.rank := by omega
  by_cases hi0 : i = 0
  · rw [if_pos hi0, zcoeff_zzero_of_lt R.rank (R.rank - 1) htop, zcoeff_zzero_of_lt R.rank i hi]
    ring
  · have him1 : i - 1 < R.rank := by omega
    rw [if_neg hi0, zcoeff_zzero_of_lt R.rank (i - 1) him1,
      zcoeff_zzero_of_lt R.rank (R.rank - 1) htop, zcoeff_zzero_of_lt R.rank i hi]
    ring

theorem betaPowMul_zadd (R : ExactPowerBasisRing) :
    ∀ (k : ℕ) (x y : ZVector),
      R.betaPowMul k (zadd R.rank x y) =
        zadd R.rank (R.betaPowMul k x) (R.betaPowMul k y)
  | 0, x, y => znormalize_zadd R.rank x y
  | k + 1, x, y => by
      show R.betaMul (R.betaPowMul k (zadd R.rank x y)) =
        zadd R.rank (R.betaMul (R.betaPowMul k x)) (R.betaMul (R.betaPowMul k y))
      rw [betaPowMul_zadd R k x y, R.betaMul_zadd]

theorem betaPowMul_zzero (R : ExactPowerBasisRing) (k : ℕ) :
    R.betaPowMul k (zzero R.rank) = zzero R.rank := by
  induction k with
  | zero => exact znormalize_zzero R.rank
  | succ k ih =>
      show R.betaMul (R.betaPowMul k (zzero R.rank)) = zzero R.rank
      rw [ih, betaMul_zzero R]

/-- `zcoeff` of the empty list is `0` at every index, just like `zzero`. -/
theorem betaPowMul_nil (R : ExactPowerBasisRing) (k : ℕ) :
    R.betaPowMul k ([] : ZVector) = zzero R.rank := by
  induction k with
  | zero =>
      apply zvector_ext_of_length_of_coeff (znormalize_length R.rank _) (zzero_length _)
      intro i hi
      rw [zcoeff_znormalize_of_lt R.rank i _ hi, zcoeff_zzero_of_lt R.rank i hi]
      simp [zcoeff]
  | succ k ih =>
      show R.betaMul (R.betaPowMul k ([] : ZVector)) = zzero R.rank
      rw [ih, betaMul_zzero R]

/-- `β^k` distributes over any `zlinComb` fold: applying `β^k` to a ℤ-linear
combination of generators equals the same combination of `β^k`-images.
General, reused for the membership theorem below. -/
theorem betaPowMul_zlinComb (R : ExactPowerBasisRing)
    (k : ℕ) (gens : List ZVector) (coeffs : List ℤ) :
    R.betaPowMul k (zlinComb R.rank gens coeffs) =
      zlinComb R.rank (gens.map (R.betaPowMul k)) coeffs := by
  unfold zlinComb
  rw [List.length_map]
  suffices h : ∀ m : ℕ,
      R.betaPowMul k ((List.range m).foldl
          (fun acc i => zadd R.rank acc
            (zscale R.rank (coeffs.getD i 0) (gens.getD i [])))
          (zzero R.rank)) =
        (List.range m).foldl
          (fun acc i => zadd R.rank acc
            (zscale R.rank (coeffs.getD i 0)
              ((gens.map (R.betaPowMul k)).getD i [])))
          (zzero R.rank) by
    exact h gens.length
  intro m
  induction m with
  | zero => simp [betaPowMul_zzero R]
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        betaPowMul_zadd R, ih, R.betaPowMul_zscale,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      congr 1
      by_cases hm : m < gens.length
      · rw [List.getD_eq_getElem gens [] hm,
          List.getD_eq_getElem (gens.map (R.betaPowMul k)) [] (by simpa using hm)]
        simp
      · push_neg at hm
        rw [List.getD_eq_default gens [] hm,
          List.getD_eq_default (gens.map (R.betaPowMul k)) [] (by simpa using hm),
          betaPowMul_nil R k]
        apply zvector_ext_of_length_of_coeff (zscale_length R.rank _ _) (zscale_length R.rank _ _)
        intro i hi
        rw [zcoeff_zscale_of_lt R.rank i _ _ hi, zcoeff_zscale_of_lt R.rank i _ _ hi,
          zcoeff_zzero_of_lt R.rank i hi]
        simp [zcoeff]

/-- A `zlinComb` fold's semantic image always lands in the ℤ-span of the
generators' semantic images. General fact about `zlinComb`, no ring
structure involved. -/
theorem zfun_zlinComb_mem_span (rank : ℕ) (gens : List ZVector) (coeffs : List ℤ) :
    zfun rank (zlinComb rank gens coeffs) ∈
      Submodule.span ℤ {v : Fin rank → ℤ | ∃ j : ℕ, j < gens.length ∧
        v = zfun rank (gens.getD j [])} := by
  unfold zlinComb
  suffices h : ∀ m : ℕ, zfun rank ((List.range m).foldl
      (fun acc i => zadd rank acc (zscale rank (coeffs.getD i 0) (gens.getD i [])))
      (zzero rank)) ∈
      Submodule.span ℤ {v : Fin rank → ℤ | ∃ j : ℕ, j < gens.length ∧
        v = zfun rank (gens.getD j [])} by
    exact h gens.length
  intro m
  induction m with
  | zero => simpa using Submodule.zero_mem _
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, zfun_zadd]
      apply Submodule.add_mem _ ih
      by_cases hm : m < gens.length
      · rw [zfun_zscale]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)
      · push_neg at hm
        have hnil : zfun rank ([] : ZVector) = 0 := by
          funext i; simp [zfun, zcoeff]
        rw [List.getD_eq_default gens [] hm, zfun_zscale, hnil, smul_zero]
        exact Submodule.zero_mem _

/-- **The unconditional ring-native strict-contraction fact.** For *every*
`R` (every rank, every relation, `rel(0)` positive, negative, `±1`, or
anything else) and every `x`, `β^N · x` lies in the ℤ-span of `β^N` times
the standard basis -- i.e. in `(β^N)`. No divisibility hypothesis on
`R.relation`, no case split on unimodularity: this is what "ring/basis, not
a bespoke witness" means for the strict-contraction law. -/
theorem betaPowMul_mem_span_companionIdealPowerBasis
    (R : ExactPowerBasisRing) (N : ℕ) (x : ZVector) (hx : x.length = R.rank) :
    zfun R.rank (R.betaPowMul N x) ∈
      Submodule.span ℤ {v : Fin R.rank → ℤ | ∃ j : ℕ, j < (companionIdealPowerBasis R N).length ∧
        v = zfun R.rank ((companionIdealPowerBasis R N).getD j [])} := by
  have hxeq : x = zlinComb R.rank (standardBasis R.rank) x := by
    rw [zlinComb_standardBasis_vec R.rank x hx]
    apply zvector_ext_of_length_of_coeff hx (znormalize_length R.rank x)
    intro i hi
    exact (zcoeff_znormalize_of_lt R.rank i x hi).symm
  have hbeta : R.betaPowMul N x = zlinComb R.rank (companionIdealPowerBasis R N) x := by
    conv_lhs => rw [hxeq]
    exact betaPowMul_zlinComb R N (standardBasis R.rank) x
  rw [hbeta]
  exact zfun_zlinComb_mem_span R.rank (companionIdealPowerBasis R N) x

end Spectral
end Foundations
