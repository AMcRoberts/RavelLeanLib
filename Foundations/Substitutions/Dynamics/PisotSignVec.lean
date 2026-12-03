import Mathlib

/-!
# Executable sign test on coefficient vectors

Elements of `ℚ(β)` are stored as coefficient vectors `w : Fin N → ℚ` meaning
`Σ w_i β^i`. Everything here is computable except the real value itself.

`sign_vec`: if `lo ≤ β ≤ hi` and `|w(lo)| > (hi - lo) · bndVec w (max |lo| |hi|)` then
`Σ w_i β^i` has the sign of `w(lo)`.
-/

namespace PisotSpec

variable {N : ℕ}

/-- `Σ w_i x^i` over a commutative ring receiving `ℚ`. -/
def evalVec (w : Fin N → ℚ) (x : ℚ) : ℚ := ∑ i, w i * x ^ (i : ℕ)

noncomputable def realVal (w : Fin N → ℚ) (x : ℝ) : ℝ := ∑ i, (w i : ℝ) * x ^ (i : ℕ)

/-- Derivative bound `Σ_i i |w_i| R^(i-1)`. -/
def bndVec (w : Fin N → ℚ) (R : ℚ) : ℚ := ∑ i : Fin N, ((i : ℕ) : ℚ) * |w i| * R ^ ((i : ℕ) - 1)

lemma realVal_rat (w : Fin N → ℚ) (q : ℚ) : realVal w (q : ℝ) = ((evalVec w q : ℚ) : ℝ) := by
  simp [realVal, evalVec]

lemma hasDerivAt_realVal (w : Fin N → ℚ) (x : ℝ) :
    HasDerivAt (realVal w) (∑ i : Fin N, (w i : ℝ) * (((i : ℕ) : ℝ) * x ^ ((i : ℕ) - 1))) x := by
  unfold realVal
  have : (fun y : ℝ => ∑ i : Fin N, (w i : ℝ) * y ^ (i : ℕ)) = ∑ i : Fin N, fun y : ℝ => (w i : ℝ) * y ^ (i : ℕ) := by
    ext y; simp
  rw [this]
  apply HasDerivAt.sum
  intro i _
  exact (hasDerivAt_pow (i : ℕ) x).const_mul _

lemma abs_deriv_le (w : Fin N → ℚ) (R : ℚ) (x : ℝ) (hx : |x| ≤ R) :
    |∑ i : Fin N, (w i : ℝ) * (((i : ℕ) : ℝ) * x ^ ((i : ℕ) - 1))| ≤ (bndVec w R : ℝ) := by
  unfold bndVec; push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have : |x| ^ ((i : ℕ) - 1) ≤ (R : ℝ) ^ ((i : ℕ) - 1) := pow_le_pow_left₀ (abs_nonneg x) hx _
  calc |(w i : ℝ)| * (((i : ℕ) : ℝ) * |x| ^ ((i : ℕ) - 1))
      ≤ |(w i : ℝ)| * (((i : ℕ) : ℝ) * (R : ℝ) ^ ((i : ℕ) - 1)) := by gcongr
    _ = ((i : ℕ) : ℝ) * |(w i : ℝ)| * (R : ℝ) ^ ((i : ℕ) - 1) := by ring

lemma sign_same_of_close (a b : ℝ) (h : |a - b| < |b|) : SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
  · rw [abs_of_neg hb0] at h
    have : a < 0 := by linarith [le_abs_self (a - b)]
    rw [sign_neg this, sign_neg hb0]
  · rw [hb0, abs_zero] at h; exact absurd (abs_nonneg _) (not_le.2 h)
  · rw [abs_of_pos hb0] at h
    have : 0 < a := by linarith [neg_abs_le (a - b)]
    rw [sign_pos this, sign_pos hb0]

/-- **Sound executable sign test.** -/
theorem sign_vec (w : Fin N → ℚ) (lo hi : ℚ) (β : ℝ) (hlo : (lo : ℝ) ≤ β) (hhi : β ≤ hi)
    (hb : (hi - lo) * bndVec w (max |lo| |hi|) < |evalVec w lo|) :
    SignType.sign (realVal w β) = SignType.sign (evalVec w lo) := by
  set R := max |lo| |hi|
  have hseg : ∀ x ∈ Set.Icc (lo : ℝ) β, |x| ≤ R := by
    intro x ⟨h1, h2⟩
    have : |x| ≤ max |(lo : ℝ)| |(hi : ℝ)| := abs_le_max_abs_abs h1 (h2.trans hhi)
    simpa [R] using this
  have hmv : ‖realVal w β - realVal w lo‖ ≤ (bndVec w R : ℝ) * ‖β - lo‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hasDerivAt_realVal w x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact abs_deriv_le w R x (hseg x hx))
      (convex_Icc _ _) (Set.left_mem_Icc.2 hlo) (Set.right_mem_Icc.2 hlo)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hlo), realVal_rat] at hmv
  have hB : (0 : ℝ) ≤ bndVec w R := by
    have : (0 : ℚ) ≤ bndVec w R := by
      unfold bndVec
      exact Finset.sum_nonneg fun i _ => by
        have : (0 : ℚ) ≤ R := le_max_of_le_left (abs_nonneg _)
        positivity
    exact_mod_cast this
  have hgap : |realVal w β - ((evalVec w lo : ℚ) : ℝ)| < |((evalVec w lo : ℚ) : ℝ)| := by
    calc _ ≤ (bndVec w R : ℝ) * (β - lo) := hmv
      _ ≤ (bndVec w R : ℝ) * (hi - lo) := mul_le_mul_of_nonneg_left (by linarith) hB
      _ = (((hi - lo) * bndVec w R : ℚ) : ℝ) := by push_cast; ring
      _ < _ := by exact_mod_cast hb
  rw [sign_same_of_close _ _ hgap]
  rcases lt_trichotomy (evalVec w lo) 0 with h | h | h
  · rw [sign_neg h, sign_neg (by exact_mod_cast h)]
  · rw [h]; simp
  · rw [sign_pos h, sign_pos (by exact_mod_cast h)]

/-- Decisive positivity from the test. -/
theorem pos_of_test (w : Fin N → ℚ) (lo hi : ℚ) (β : ℝ) (hlo : (lo : ℝ) ≤ β) (hhi : β ≤ hi)
    (hb : (hi - lo) * bndVec w (max |lo| |hi|) < |evalVec w lo|) (hp : 0 < evalVec w lo) :
    0 < realVal w β := by
  have := sign_vec w lo hi β hlo hhi hb
  rw [sign_pos hp] at this
  exact sign_eq_one_iff.1 this

theorem neg_of_test (w : Fin N → ℚ) (lo hi : ℚ) (β : ℝ) (hlo : (lo : ℝ) ≤ β) (hhi : β ≤ hi)
    (hb : (hi - lo) * bndVec w (max |lo| |hi|) < |evalVec w lo|) (hn : evalVec w lo < 0) :
    realVal w β < 0 := by
  have := sign_vec w lo hi β hlo hhi hb
  rw [sign_neg hn] at this
  exact sign_eq_neg_one_iff.1 this

end PisotSpec
