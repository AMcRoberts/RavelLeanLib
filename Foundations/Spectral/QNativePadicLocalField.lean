import Mathlib
import Foundations.Spectral.GeneralHNF
import Foundations.Spectral.QNativeLocalFieldRealization

/-!
# `QNativeLocalFieldRealization`, genuinely Q-native, no unit/non-unit split

The only prior p-adic work in this project (`PadicReturnCarrier`, in
`BargeKwapiszGeometricTheory.lean`) used `ℚ_[p]` and was never connected to
the `QNative*` framework `Boundary`/`mtData` actually consume. This file
builds an actual `QNativeLocalFieldRealization`, for *every* prime `p` and
*every* ring `R` with `0 < R.rank` and `zcoeff R.relation 0 ≠ 0` (implied by
`GreedyMethod.InternalLaw`, see `ParrySourceParam.rel0_neg_ne`; it is exactly the
condition for `β` to be invertible, so it is proof content, not a convenience) -- no ramification hypothesis, no case split on
whether `p` divides anything.

The key move: work in the *field* `ℚ_[p]`, not the ring `ℤ_[p]`. A matrix
over a field is invertible whenever its determinant is merely nonzero, not
merely a *unit* -- `det(betaCompanionMatrix R) = ±zcoeff R.relation 0 ≠ 0` is
already guaranteed unconditionally, so `β`'s affine action is *always* a
genuine homeomorphism of `Fin R.rank → ℚ_[p]`, at every prime, for every
`rel`. Separately, boundedness of `qImage` needs no contraction argument at
all: every coordinate is literally an *integer* cast into `ℚ_[p]`, and
`‖(n : ℚ_[p])‖ ≤ 1` for every `n : ℤ` unconditionally (the non-archimedean
norm never needs an inequality hypothesis the way the archimedean `‖γ‖ < 1`
bound does).
-/

open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open Matrix

namespace Foundations
namespace Spectral

theorem betaCompanionMatrix_det (R : ExactPowerBasisRing) (hn : 0 < R.rank) :
    (betaCompanionMatrix R).det = (-1) ^ R.rank * zcoeff R.relation 0 := by
  have h0 := Matrix.eval_charpoly (betaCompanionMatrix R) (0 : ℤ)
  rw [betaCompanionMatrix_charpoly] at h0
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, zero_pow hn.ne'] at h0
  have hsum : (∑ i : Fin R.rank, -zcoeff R.relation i.1 * (0 : ℤ) ^ (i : ℕ)) =
      -zcoeff R.relation 0 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin R.rank)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [zero_pow this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at h0
  simp only [zero_sub, neg_neg, map_zero, zero_sub, Matrix.det_neg, Fintype.card_fin] at h0
  have heq : (-1 : ℤ) ^ R.rank * zcoeff R.relation 0 =
      (-1) ^ R.rank * ((-1) ^ R.rank * (betaCompanionMatrix R).det) := by rw [h0]
  rw [heq, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

variable (R : ExactPowerBasisRing) (pr : ℕ) [Fact pr.Prime]

/-- `β`'s companion matrix, mapped into `ℚ_[pr]`. -/
noncomputable def padicBetaMatrix : Matrix (Fin R.rank) (Fin R.rank) ℚ_[pr] :=
  (betaCompanionMatrix R).map (Int.castRingHom ℚ_[pr])

/-- Unconditional in `pr`: `rel(0) ≠ 0` alone (implied by
`GreedyMethod.InternalLaw`) forces `β`'s companion matrix to be nonsingular over
`ℚ_[pr]`, at *every* prime -- no divisibility side-condition. -/
theorem padicBetaMatrix_det_ne_zero (hn : 0 < R.rank) (hrel0 : zcoeff R.relation 0 ≠ 0) :
    (padicBetaMatrix R pr).det ≠ 0 := by
  unfold padicBetaMatrix
  have hmap : (Int.castRingHom ℚ_[pr]).mapMatrix (betaCompanionMatrix R) =
      (betaCompanionMatrix R).map (Int.castRingHom ℚ_[pr]) := rfl
  rw [← hmap, ← RingHom.map_det, betaCompanionMatrix_det R hn]
  intro h
  rw [Int.coe_castRingHom] at h
  have hz : (((-1 : ℤ) ^ R.rank * zcoeff R.relation 0 : ℤ) : ℚ_[pr]) = 0 := h
  have hz2 : ((-1 : ℤ) ^ R.rank * zcoeff R.relation 0 : ℤ) = 0 := by exact_mod_cast hz
  rcases mul_eq_zero.mp hz2 with h1 | h1
  · exact absurd h1 (pow_ne_zero _ (by norm_num))
  · exact hrel0 h1

/-- `β`'s action on `Fin R.rank → ℚ_[pr]`, as a genuine homeomorphism --
possible over the *field* `ℚ_[pr]` (nonzero determinant suffices) where it
is not possible over the ring `ℤ_[pr]` (which needs a *unit* determinant). -/
noncomputable def padicBetaHomeomorph (hn : 0 < R.rank) (hrel0 : zcoeff R.relation 0 ≠ 0) :
    (Fin R.rank → ℚ_[pr]) ≃ₜ (Fin R.rank → ℚ_[pr]) := by
  have hMu : IsUnit (padicBetaMatrix R pr) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (padicBetaMatrix_det_ne_zero R pr hn hrel0))
  set U := hMu.unit
  refine
  { toFun := (U : Matrix (Fin R.rank) (Fin R.rank) ℚ_[pr]).mulVec
    invFun := (↑U⁻¹ : Matrix (Fin R.rank) (Fin R.rank) ℚ_[pr]).mulVec
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro x; rw [Matrix.mulVec_mulVec]; simp
  · intro x; rw [Matrix.mulVec_mulVec]; simp
  · exact Continuous.matrix_mulVec continuous_const continuous_id
  · exact Continuous.matrix_mulVec continuous_const continuous_id

/-- A `ZVector`'s coordinates, cast into `ℚ_[pr]`. -/
noncomputable def padicPoint : ZVector → (Fin R.rank → ℚ_[pr]) :=
  fun v i => ((zcoeff v i.1 : ℤ) : ℚ_[pr])

theorem padicBetaHomeomorph_mulVec (hn : 0 < R.rank) (hrel0 : zcoeff R.relation 0 ≠ 0)
    (x : Fin R.rank → ℚ_[pr]) :
    padicBetaHomeomorph R pr hn hrel0 x = (padicBetaMatrix R pr).mulVec x := by
  show (padicBetaMatrix R pr).mulVec x = _
  rfl

theorem padicPoint_zadd (x y : ZVector) :
    padicPoint R pr (zadd R.rank x y) = padicPoint R pr x + padicPoint R pr y := by
  funext i
  show ((zcoeff (zadd R.rank x y) i.1 : ℤ) : ℚ_[pr]) = _
  rw [zcoeff_zadd_of_lt R.rank i.1 x y i.isLt]
  push_cast
  rfl

theorem padicPoint_betaMul (hn : 0 < R.rank) (x : ZVector) :
    padicPoint R pr (R.betaMul x) = (padicBetaMatrix R pr).mulVec (padicPoint R pr x) := by
  funext i
  have h1 := zcoeff_betaMul_eq_companion_mulVec R x i
  have h2 := congrArg (fun z : ℤ => (z : ℚ_[pr])) h1
  have h3 := RingHom.map_mulVec (Int.castRingHom ℚ_[pr]) (betaCompanionMatrix R)
    (fun j : Fin R.rank => zcoeff x j.1) i
  simp only [Int.coe_castRingHom] at h2 h3
  show ((zcoeff (R.betaMul x) i.1 : ℤ) : ℚ_[pr]) = _
  rw [h2, h3]
  rfl

/-- The full affine step `digit + β·(-)`, as a homeomorphism depending only
on `digit`. -/
noncomputable def padicAffineHomeomorph (hn : 0 < R.rank) (hrel0 : zcoeff R.relation 0 ≠ 0)
    (digit : ZVector) : (Fin R.rank → ℚ_[pr]) ≃ₜ (Fin R.rank → ℚ_[pr]) :=
  (padicBetaHomeomorph R pr hn hrel0).trans (Homeomorph.addLeft (padicPoint R pr digit))

theorem padicAffine_pointOfVector (hn : 0 < R.rank) (hrel0 : zcoeff R.relation 0 ≠ 0)
    (digit x : ZVector) :
    padicAffineHomeomorph R pr hn hrel0 digit (padicPoint R pr x) =
      padicPoint R pr (zadd R.rank digit (R.betaMul x)) := by
  show padicPoint R pr digit + padicBetaHomeomorph R pr hn hrel0 (padicPoint R pr x) = _
  rw [padicBetaHomeomorph_mulVec, ← padicPoint_betaMul R pr hn, padicPoint_zadd]

/-- **The genuine `QNativeLocalFieldRealization`, for every ring `R` with
`0 < R.rank` and `zcoeff R.relation 0 ≠ 0`, at every prime `pr` -- no
ramification hypothesis on `pr`, no unit/non-unit split.** -/
noncomputable def padicLocalFieldRealization (F : DisplayedFiniteAdelicCompletionFamily)
    (hFR : F.ring = R) (hn : 0 < R.rank) (hrel0 : zcoeff R.relation 0 ≠ 0) :
    QNativeLocalFieldRealization F (Fin R.rank → ℚ_[pr]) where
  point := padicPoint R pr
  affineHomeomorph := padicAffineHomeomorph R pr hn hrel0
  affine_pointOfVector := by
    rw [hFR]
    intro digit x
    exact padicAffine_pointOfVector R pr hn hrel0 digit x

theorem padicPoint_norm_le_one (v : ZVector) (i : Fin R.rank) :
    ‖padicPoint R pr v i‖ ≤ 1 :=
  Padic.norm_int_le_one _

/-- **`qImage_bounded`'s local-field half, unconditionally.** Every point in
the image is the cast of an integer vector, and non-archimedean norms of
integers are always `≤ 1` -- no contraction/geometric-series argument is
needed the way the archimedean factor needs `‖γ‖ < 1`. -/
theorem padicPoint_bounded_image (S : Set ZVector) :
    Bornology.IsBounded (padicPoint R pr '' S) := by
  apply Metric.isBounded_iff.mpr
  refine ⟨2, ?_⟩
  rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩
  rw [dist_pi_le_iff (by norm_num)]
  intro i
  calc dist (padicPoint R pr v i) (padicPoint R pr w i) ≤
        ‖padicPoint R pr v i‖ + ‖padicPoint R pr w i‖ := by
        rw [dist_eq_norm]; exact norm_sub_le _ _
    _ ≤ 2 := by linarith [padicPoint_norm_le_one R pr v i, padicPoint_norm_le_one R pr w i]

end Spectral
end Foundations
