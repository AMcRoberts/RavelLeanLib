import Mathlib.Analysis.Convex.StdSimplex
import Foundations.harfe.FixedPointTheorems.brouwer
import Foundations.Spectral.PFUniqueness

/-!
# Constructive Perron existence for the finite matrices used by Foundations

The fixed point theorem is imported as a kernel-checked theorem from the
finite-dimensional Brouwer formalization.  Everything specific to the
nonnegative irreducible matrix, including the normalization map and the
upgrade from nonnegative to strictly positive coordinates, is proved here.
-/

namespace Foundations.Spectral

theorem perron_exists_of_irreducible
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Nontrivial W]
    (A : Matrix W W ℝ)
    (hNonneg : ∀ i j, 0 ≤ A i j)
    (hConn : ∀ i j, ∃ k, 0 < (A ^ k) i j) :
    ∃ (v : W → ℝ) (lam : ℝ), 0 < lam ∧ (∀ i, 0 < v i) ∧
      ∀ i, ∑ x, A i x * v x = lam * v i := by
  classical
  have hpow_nonneg : ∀ k i j, 0 ≤ (A ^ k) i j := by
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
  have hasIncoming : ∀ j, ∃ i, 0 < A i j := by
    intro j
    obtain ⟨i₀, hi₀⟩ := exists_ne j
    obtain ⟨k, hk⟩ := hConn i₀ j
    match k, hk with
    | 0, hk => simp [pow_zero, hi₀] at hk
    | n + 1, hk =>
        rw [pow_succ, Matrix.mul_apply] at hk
        by_contra hnone
        push Not at hnone
        have hsum : ∑ l, (A ^ n) i₀ l * A l j ≤ 0 :=
          Finset.sum_nonpos (fun l _ =>
            mul_nonpos_of_nonneg_of_nonpos (hpow_nonneg n i₀ l) (hnone l))
        linarith
  have hcolpos : ∀ j, 0 < ∑ i, A i j := by
    intro j
    obtain ⟨i, hi⟩ := hasIncoming j
    exact lt_of_lt_of_le hi
      (Finset.single_le_sum (fun k _ => hNonneg k j) (Finset.mem_univ i))
  let Δ : Set (W → ℝ) := stdSimplex ℝ W
  have hΔne : Δ.Nonempty := by
    obtain ⟨w⟩ := (inferInstance : Nonempty W)
    exact ⟨Pi.single w 1, by exact single_mem_stdSimplex ℝ w⟩
  have hden_pos : ∀ x ∈ Δ, 0 < ∑ i, A.mulVec x i := by
    intro x hx
    have hxnn : ∀ i, 0 ≤ x i := hx.1
    have hxsum : ∑ i, x i = 1 := hx.2
    have hexpand : ∑ i, A.mulVec x i = ∑ j, x j * ∑ i, A i j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
      by_contra hn
      push Not at hn
      have : ∑ j, x j = 0 := Finset.sum_eq_zero (fun j _ =>
        le_antisymm (hn j) (hxnn j))
      linarith
    rw [hexpand]
    exact lt_of_lt_of_le (mul_pos hj (hcolpos j))
      (Finset.single_le_sum (fun k _ =>
        mul_nonneg (hxnn k) (hcolpos k).le) (Finset.mem_univ j))
  let T : (W → ℝ) → (W → ℝ) := fun x i =>
    A.mulVec x i / ∑ k, A.mulVec x k
  have hmul : Continuous (A.mulVec : (W → ℝ) → (W → ℝ)) := by
    have h := LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)
    convert h using 1
    funext x
    exact Matrix.mulVecLin_apply A x
  have hnum : ∀ i, Continuous (fun x => A.mulVec x i) := by
    intro i
    exact continuous_apply i |>.comp hmul
  have hden : Continuous (fun x => ∑ k, A.mulVec x k) := by
    simpa using continuous_finsetSum Finset.univ (fun k hk => hnum k)
  have hTcont : ContinuousOn T Δ := by
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_pi
    intro i
    exact (ContinuousOn.div (hnum i).continuousOn hden.continuousOn
      (fun x hx => ne_of_gt (hden_pos x hx))).restrict
  have hTmaps : Set.MapsTo T Δ Δ := by
    intro x hx
    have hd : 0 < ∑ k, A.mulVec x k := hden_pos x hx
    constructor
    · intro i
      exact div_nonneg
        (Finset.sum_nonneg (fun j _ => mul_nonneg (hNonneg i j) (hx.1 j))) hd.le
    · simp only [T]
      rw [← Finset.sum_div, div_self hd.ne']
  let f : C(Δ, Δ) := ContinuousMap.mk
    (fun x : Δ => ⟨T x, hTmaps x.2⟩)
    (Continuous.subtype_mk
      ((continuousOn_iff_continuous_restrict).mp hTcont)
      (fun x => hTmaps x.2))
  obtain ⟨xs, hfix⟩ := Foundations.harfe.brouwer_fixed_point Δ
    (convex_stdSimplex ℝ W) (isCompact_stdSimplex ℝ W) hΔne f
  have hfix' : T xs.1 = xs.1 := by
    exact congrArg Subtype.val hfix
  let lam : ℝ := ∑ k, A.mulVec xs.1 k
  have hlampos : 0 < lam := hden_pos xs.1 xs.2
  have heig : ∀ i, ∑ x, A i x * xs.1 x = lam * xs.1 i := by
    intro i
    have hfi : A.mulVec xs.1 i / lam = xs.1 i := by
      have := congrFun hfix' i
      exact this
    have heq : A.mulVec xs.1 i = xs.1 i * lam :=
      (div_eq_iff hlampos.ne').mp hfi
    rw [show A.mulVec xs.1 i = ∑ x, A i x * xs.1 x by
      simp [Matrix.mulVec, dotProduct]] at heq
    rw [heq]
    ring
  have hstep : ∀ i, xs.1 i = 0 → ∀ j, 0 < A i j → xs.1 j = 0 := by
    intro i hi j hij
    have hzero := heig i
    rw [hi, mul_zero] at hzero
    have hterms : ∀ x ∈ (Finset.univ : Finset W),
        0 ≤ A i x * xs.1 x := fun x _ => mul_nonneg (hNonneg i x) (xs.2.1 x)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hzero j
      (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h hij.ne'
    · exact h
  have hprop : ∀ k i j, 0 < (A ^ k) i j → xs.1 i = 0 → xs.1 j = 0 := by
    intro k
    induction k with
    | zero =>
        intro i j h hi
        rw [pow_zero, Matrix.one_apply] at h
        by_cases hij : i = j
        · rwa [← hij]
        · simp [hij] at h
    | succ k ih =>
        intro i j h hi
        rw [pow_succ, Matrix.mul_apply] at h
        obtain ⟨l, hl⟩ : ∃ l, 0 < (A ^ k) i l * A l j := by
          by_contra hn
          push Not at hn
          have : ∑ l, (A ^ k) i l * A l j ≤ 0 :=
            Finset.sum_nonpos (fun l _ => hn l)
          linarith
        have hl₁ : 0 < (A ^ k) i l := by
          rcases (mul_pos_iff.mp hl) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact h₁
          · exact False.elim ((not_lt_of_ge (hpow_nonneg k i l)) h₁)
        have hl₂ : 0 < A l j := by
          rcases (mul_pos_iff.mp hl) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact h₂
          · exact False.elim ((not_lt_of_ge (hNonneg l j)) h₂)
        exact hstep l (ih i l hl₁ hi) j hl₂
  have hxspos : ∀ i, 0 < xs.1 i := by
    intro i
    rcases (xs.2.1 i).lt_or_eq with hi | hi
    · exact hi
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, 0 < xs.1 j := by
        by_contra hn
        push Not at hn
        have : ∑ j, xs.1 j = 0 := Finset.sum_eq_zero (fun j _ =>
          le_antisymm (hn j) (xs.2.1 j))
        linarith [this, xs.2.2]
      obtain ⟨k, hk⟩ := hConn i j
      have hz := hprop k i j hk hi.symm
      linarith
  exact ⟨xs.1, lam, hlampos, hxspos, heig⟩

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
