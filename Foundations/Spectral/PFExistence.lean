import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Compact
import Foundations.Spectral.PFUniqueness

/-!
# Perron existence for finite irreducible nonnegative matrices

This file contains a project-local proof of the Perron existence theorem used by
our substitution constructors.  It does not use Brouwer's fixed-point theorem.

The proof is a finite-dimensional Collatz--Wielandt argument.  We minimize `r`
over the compact set of simplex vectors satisfying `A x ≤ r x`.  Irreducibility
forces a minimizing vector to have strictly positive coordinates.  If any
coordinate inequality were strict, a finite positive polynomial in `A` would
spread that strict slack to every coordinate; after renormalization this would
produce a strictly smaller feasible scalar, contradicting minimality.
-/

namespace Foundations.Spectral

private theorem pow_nonneg_of_entrywise_nonneg
    {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (hNonneg : ∀ i j, 0 ≤ A i j) :
    ∀ k i j, 0 ≤ (A ^ k) i j := by
  intro k
  induction k with
  | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split <;> norm_num
  | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (hNonneg l j))

private theorem exists_positive_coordinate_of_mem_stdSimplex
    {W : Type*} [Fintype W] [Nonempty W]
    {x : W → ℝ} (hx : x ∈ stdSimplex ℝ W) :
    ∃ i, 0 < x i := by
  by_contra h
  push Not at h
  have hz : ∑ i, x i = 0 :=
    Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (hx.1 i))
  linarith [hz, hx.2]

private theorem zero_propagates_along_positive_powers
    {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ)
    (hNonneg : ∀ i j, 0 ≤ A i j)
    (x : W → ℝ)
    (hxnonneg : ∀ i, 0 ≤ x i)
    (r : ℝ)
    (hsub : ∀ i, A.mulVec x i ≤ r * x i) :
    ∀ k i j, 0 < (A ^ k) i j → x i = 0 → x j = 0 := by
  have hpow := pow_nonneg_of_entrywise_nonneg A hNonneg
  have hone : ∀ i, x i = 0 → ∀ j, 0 < A i j → x j = 0 := by
    intro i hi j hij
    have hAx_nonneg : 0 ≤ A.mulVec x i := by
      exact Finset.sum_nonneg (fun l _ => mul_nonneg (hNonneg i l) (hxnonneg l))
    have hAx_nonpos : A.mulVec x i ≤ 0 := by
      simpa [hi] using hsub i
    have hAx_zero : A.mulVec x i = 0 := le_antisymm hAx_nonpos hAx_nonneg
    have hterms : ∀ q ∈ (Finset.univ : Finset W), 0 ≤ A i q * x q :=
      fun q _ => mul_nonneg (hNonneg i q) (hxnonneg q)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp
      (by simpa [Matrix.mulVec, dotProduct] using hAx_zero) j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with hA | hxj
    · exact False.elim (hij.ne' hA)
    · exact hxj
  intro k
  induction k with
  | zero =>
      intro i j hk hi
      rw [pow_zero, Matrix.one_apply] at hk
      by_cases hij : i = j
      · simpa [hij] using hi
      · simp [hij] at hk
  | succ k ih =>
      intro i j hk hi
      rw [pow_succ, Matrix.mul_apply] at hk
      obtain ⟨l, hl⟩ : ∃ l, 0 < (A ^ k) i l * A l j := by
        by_contra hn
        push Not at hn
        have hs : ∑ l, (A ^ k) i l * A l j ≤ 0 :=
          Finset.sum_nonpos (fun l _ => hn l)
        linarith
      have hkpos : 0 < (A ^ k) i l := by
        rcases mul_pos_iff.mp hl with h | h
        · exact h.1
        · exact False.elim ((not_lt_of_ge (hpow k i l)) h.1)
      have hAlj : 0 < A l j := by
        rcases mul_pos_iff.mp hl with h | h
        · exact h.2
        · exact False.elim ((not_lt_of_ge (hNonneg l j)) h.2)
      exact hone l (ih i l hkpos hi) j hAlj

/-- A finite polynomial in an irreducible nonnegative matrix can be chosen with
all entries strictly positive.  We use the sum of all powers up to the sum of
chosen path lengths, avoiding any periodicity assumption. -/
private theorem exists_strictly_positive_commuting_polynomial
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (A : Matrix W W ℝ)
    (hNonneg : ∀ i j, 0 ≤ A i j)
    (hConn : ∀ i j, ∃ k, 0 < (A ^ k) i j) :
    ∃ C : Matrix W W ℝ,
      (∀ i j, 0 < C i j) ∧ A * C = C * A := by
  classical
  let κ : W → W → ℕ := fun i j => Classical.choose (hConn i j)
  have hκ : ∀ i j, 0 < (A ^ κ i j) i j := fun i j => Classical.choose_spec (hConn i j)
  let K : ℕ := ∑ i : W, ∑ j : W, κ i j
  have hκle : ∀ i j, κ i j ≤ K := by
    intro i j
    dsimp [K]
    calc
      κ i j ≤ ∑ j' : W, κ i j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ i' : W, ∑ j' : W, κ i' j' :=
        Finset.single_le_sum
          (fun i' _ => Finset.sum_nonneg (fun j' _ => Nat.zero_le (κ i' j')))
          (Finset.mem_univ i)
  let C : Matrix W W ℝ := ∑ n ∈ Finset.range (K + 1), A ^ n
  have hpow := pow_nonneg_of_entrywise_nonneg A hNonneg
  have hCpos : ∀ i j, 0 < C i j := by
    intro i j
    have hmem : κ i j ∈ Finset.range (K + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hκle i j))
    change 0 < (∑ n ∈ Finset.range (K + 1), A ^ n) i j
    simp only [Matrix.sum_apply]
    exact lt_of_lt_of_le (hκ i j)
      (Finset.single_le_sum (fun n _ => hpow n i j) hmem)
  have hcomm : A * C = C * A := by
    dsimp [C]
    calc
      A * (∑ n ∈ Finset.range (K + 1), A ^ n) =
          ∑ n ∈ Finset.range (K + 1), A * A ^ n := by
            rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.range (K + 1), A ^ n * A := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [← pow_succ', ← pow_succ]
      _ = (∑ n ∈ Finset.range (K + 1), A ^ n) * A := by
            rw [Finset.sum_mul]
  exact ⟨C, hCpos, hcomm⟩

theorem perron_exists_of_irreducible
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Nontrivial W]
    (A : Matrix W W ℝ)
    (hNonneg : ∀ i j, 0 ≤ A i j)
    (hConn : ∀ i j, ∃ k, 0 < (A ^ k) i j) :
    ∃ (v : W → ℝ) (lam : ℝ), 0 < lam ∧ (∀ i, 0 < v i) ∧
      ∀ i, ∑ x, A i x * v x = lam * v i := by
  classical
  let Δ : Set (W → ℝ) := stdSimplex ℝ W
  let u : W → ℝ := (stdSimplex.barycenter : stdSimplex ℝ W)
  have hu : u ∈ Δ := by
    exact (stdSimplex.barycenter : stdSimplex ℝ W).property
  have hu_pos : ∀ i, 0 < u i := by
    intro i
    simp only [u, stdSimplex.barycenter_apply]
    have hcard : (0 : ℝ) < (Fintype.card W : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card W)
    exact inv_pos.mpr hcard
  have hAu_nonneg : ∀ i, 0 ≤ A.mulVec u i := by
    intro i
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hNonneg i j) (hu.1 j))
  obtain ⟨imax, himax⟩ := Finite.exists_max (fun i : W => A.mulVec u i / u i)
  let r0 : ℝ := A.mulVec u imax / u imax
  have hr0_nonneg : 0 ≤ r0 := by
    exact div_nonneg (hAu_nonneg imax) (hu_pos imax).le
  have hfeas0 : ∀ i, A.mulVec u i ≤ r0 * u i := by
    intro i
    have hq := himax i
    dsimp [r0] at hq ⊢
    exact (div_le_iff₀ (hu_pos i)).mp hq
  let R : ℝ := r0 + 1
  have hr0_le_R : r0 ≤ R := by dsimp [R]; linarith
  let constraints : Set ((W → ℝ) × ℝ) :=
    {p | ∀ i, A.mulVec p.1 i ≤ p.2 * p.1 i}
  have hmul : Continuous (A.mulVec : (W → ℝ) → (W → ℝ)) := by
    have h := LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)
    convert h using 1
    funext x
    exact Matrix.mulVecLin_apply A x
  have hconstraints_closed : IsClosed constraints := by
    rw [show constraints = ⋂ i : W,
      {p : (W → ℝ) × ℝ | A.mulVec p.1 i ≤ p.2 * p.1 i} by
        ext p
        simp [constraints]]
    apply isClosed_iInter
    intro i
    exact isClosed_le
      ((continuous_apply i).comp (hmul.comp continuous_fst))
      (continuous_snd.mul ((continuous_apply i).comp continuous_fst))
  let base : Set ((W → ℝ) × ℝ) := Δ ×ˢ Set.Icc (0 : ℝ) R
  have hbase_compact : IsCompact base := by
    exact (isCompact_stdSimplex ℝ W).prod isCompact_Icc
  let K : Set ((W → ℝ) × ℝ) := base ∩ constraints
  have hK_compact : IsCompact K := by
    exact hbase_compact.inter_right hconstraints_closed
  have hK_nonempty : K.Nonempty := by
    refine ⟨(u, r0), ?_⟩
    constructor
    · exact ⟨hu, hr0_nonneg, hr0_le_R⟩
    · exact hfeas0
  obtain ⟨p, hpK, hpmin⟩ :=
    hK_compact.exists_isMinOn hK_nonempty (continuous_snd.continuousOn)
  let x : W → ℝ := p.1
  let r : ℝ := p.2
  have hx : x ∈ Δ := by
    exact hpK.1.1
  have hr_nonneg : 0 ≤ r := by
    exact hpK.1.2.1
  have hr_le_R : r ≤ R := by
    exact hpK.1.2.2
  have hsub : ∀ i, A.mulVec x i ≤ r * x i := by
    exact hpK.2
  have hx_pos : ∀ i, 0 < x i := by
    intro i
    rcases (hx.1 i).lt_or_eq with hi | hi
    · exact hi
    · exfalso
      obtain ⟨j, hj⟩ := exists_positive_coordinate_of_mem_stdSimplex hx
      obtain ⟨k, hk⟩ := hConn i j
      have hz := zero_propagates_along_positive_powers A hNonneg x hx.1 r hsub k i j hk hi.symm
      linarith
  let d : W → ℝ := fun i => r * x i - A.mulVec x i
  have hd_nonneg : ∀ i, 0 ≤ d i := by
    intro i
    dsimp [d]
    linarith [hsub i]
  have hdeq : ∀ i, d i = 0 := by
    by_contra hneq
    push Not at hneq
    obtain ⟨j0, hj0⟩ := hneq
    have hdj0 : 0 < d j0 := lt_of_le_of_ne (hd_nonneg j0) (Ne.symm hj0)
    obtain ⟨C, hCpos, hcomm⟩ :=
      exists_strictly_positive_commuting_polynomial A hNonneg hConn
    let y : W → ℝ := C.mulVec x
    have hy_pos : ∀ i, 0 < y i := by
      intro i
      obtain ⟨j, hj⟩ := exists_positive_coordinate_of_mem_stdSimplex hx
      have hterms : ∀ q ∈ (Finset.univ : Finset W), 0 ≤ C i q * x q :=
        fun q _ => mul_nonneg (hCpos i q).le (hx.1 q)
      have hsingle : 0 < C i j * x j := mul_pos (hCpos i j) hj
      exact lt_of_lt_of_le hsingle
        (Finset.single_le_sum hterms (Finset.mem_univ j))
    have hCd_pos : ∀ i, 0 < C.mulVec d i := by
      intro i
      have hterms : ∀ q ∈ (Finset.univ : Finset W), 0 ≤ C i q * d q :=
        fun q _ => mul_nonneg (hCpos i q).le (hd_nonneg q)
      have hsingle : 0 < C i j0 * d j0 := mul_pos (hCpos i j0) hdj0
      exact lt_of_lt_of_le hsingle
        (Finset.single_le_sum hterms (Finset.mem_univ j0))
    have hAy_comm : A.mulVec y = C.mulVec (A.mulVec x) := by
      dsimp [y]
      calc
        A.mulVec (C.mulVec x) = (A * C).mulVec x := by
          exact Matrix.mulVec_mulVec x A C
        _ = (C * A).mulVec x := by rw [hcomm]
        _ = C.mulVec (A.mulVec x) := by
          exact (Matrix.mulVec_mulVec x C A).symm
    have hdvec : d = r • x - A.mulVec x := by
      funext i
      simp [d]
    have hslack_y : ∀ i, 0 < r * y i - A.mulVec y i := by
      intro i
      have hCd := hCd_pos i
      have hcalc : C.mulVec d i = r * y i - A.mulVec y i := by
        rw [hdvec, Matrix.mulVec_sub, Matrix.mulVec_smul]
        rw [← hAy_comm]
        simp [y]
      rwa [hcalc] at hCd
    obtain ⟨imax2, himax2⟩ := Finite.exists_max (fun i : W => A.mulVec y i / y i)
    let r' : ℝ := A.mulVec y imax2 / y imax2
    have hr'lt : r' < r := by
      have hs := hslack_y imax2
      have hyi := hy_pos imax2
      dsimp [r']
      exact (div_lt_iff₀ hyi).2 (by linarith)
    have hsub' : ∀ i, A.mulVec y i ≤ r' * y i := by
      intro i
      have hq := himax2 i
      dsimp [r'] at hq ⊢
      exact (div_le_iff₀ (hy_pos i)).mp hq
    let sy : ℝ := ∑ i, y i
    have hsy_pos : 0 < sy := by
      dsimp [sy]
      exact Finset.sum_pos' (fun i _ => (hy_pos i).le)
        ⟨Classical.arbitrary W, Finset.mem_univ _, hy_pos _⟩
    let y' : W → ℝ := sy⁻¹ • y
    have hy'_simplex : y' ∈ Δ := by
      constructor
      · intro i
        exact mul_nonneg (inv_nonneg.mpr hsy_pos.le) (hy_pos i).le
      · dsimp [y', sy]
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [inv_mul_cancel₀ hsy_pos.ne']
    have hsub'_norm : ∀ i, A.mulVec y' i ≤ r' * y' i := by
      intro i
      have hs := hsub' i
      dsimp [y']
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hsy_pos.le)
    have hr'_nonneg : 0 ≤ r' := by
      have hAy_nonneg : 0 ≤ A.mulVec y imax2 := by
        exact Finset.sum_nonneg (fun j _ => mul_nonneg (hNonneg imax2 j) (hy_pos j).le)
      exact div_nonneg hAy_nonneg (hy_pos imax2).le
    have hr'_le_R : r' ≤ R := le_trans (le_of_lt hr'lt) hr_le_R
    have hy'K : (y', r') ∈ K := by
      constructor
      · exact ⟨hy'_simplex, hr'_nonneg, hr'_le_R⟩
      · exact hsub'_norm
    have hminle : r ≤ r' := by
      exact hpmin hy'K
    linarith
  have heig_mulVec : ∀ i, A.mulVec x i = r * x i := by
    intro i
    have hz := hdeq i
    dsimp [d] at hz
    linarith
  have hr_pos : 0 < r := by
    obtain ⟨i0⟩ := (inferInstance : Nonempty W)
    obtain ⟨j, hij⟩ : ∃ j, 0 < A i0 j := by
      obtain ⟨j0, hj0⟩ := exists_ne i0
      obtain ⟨k0, hk0⟩ := hConn i0 j0
      cases k0 with
      | zero =>
          have hi0j0 : i0 ≠ j0 := Ne.symm hj0
          have hkbad : (0 : ℝ) < 0 := by
            simpa [pow_zero, Matrix.one_apply, hi0j0] using hk0
          exact (lt_irrefl (0 : ℝ) hkbad).elim
      | succ n =>
          rw [pow_succ', Matrix.mul_apply] at hk0
          by_contra hnone
          push Not at hnone
          have hs : ∑ l, A i0 l * (A ^ n) l j0 ≤ 0 :=
            Finset.sum_nonpos (fun l _ =>
              mul_nonpos_of_nonpos_of_nonneg
                (hnone l) (pow_nonneg_of_entrywise_nonneg A hNonneg n l j0))
          linarith
    have hAxpos : 0 < A.mulVec x i0 := by
      have hterms : ∀ q ∈ (Finset.univ : Finset W), 0 ≤ A i0 q * x q :=
        fun q _ => mul_nonneg (hNonneg i0 q) (hx_pos q).le
      have hsingle : 0 < A i0 j * x j := mul_pos hij (hx_pos j)
      exact lt_of_lt_of_le hsingle
        (Finset.single_le_sum hterms (Finset.mem_univ j))
    rw [heig_mulVec i0] at hAxpos
    exact lt_of_mul_lt_mul_right (by linear_combination hAxpos) (hx_pos i0).le
  refine ⟨x, r, hr_pos, hx_pos, ?_⟩
  intro i
  simpa [Matrix.mulVec, dotProduct] using heig_mulVec i

theorem perron_right_left_eigenvalue_eq
    {W : Type*} [Fintype W] [Nonempty W]
    {A : Matrix W W ℝ} {v w : W → ℝ} {lam mu : ℝ}
    (hv : ∀ i, ∑ j, A i j * v j = lam * v i)
    (hw : ∀ j, ∑ i, w i * A i j = mu * w j)
    (hpos : ∀ i, 0 < v i) (hwpos : ∀ i, 0 < w i) :
    lam = mu := by
  have hpair : (∑ i, w i * v i) * lam =
      (∑ i, w i * v i) * mu := by
    calc
      (∑ i, w i * v i) * lam =
          ∑ i, w i * (lam * v i) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i, w i * (∑ j, A i j * v j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hv i]
      _ = ∑ j, (∑ i, w i * A i j) * v j := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ j, (mu * w j) * v j := by
            apply Finset.sum_congr rfl
            intro j hj
            congr 1
            rw [← hw j]
      _ = (∑ i, w i * v i) * mu := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring)
  have hsum : 0 < ∑ i, w i * v i :=
    Finset.sum_pos' (fun i _ => le_of_lt (mul_pos (hwpos i) (hpos i)))
      ⟨Classical.arbitrary W, Finset.mem_univ _,
        mul_pos (hwpos _) (hpos _)⟩
  exact (mul_left_cancel₀ (ne_of_gt hsum) hpair)

end Foundations.Spectral
