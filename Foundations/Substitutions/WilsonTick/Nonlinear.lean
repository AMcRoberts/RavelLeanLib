import Foundations.Substitutions.WilsonTick.Toron
import Foundations.Substitutions.WilsonTick.Linear

/-! The actual SU(2) face action, split into the oriented linear coboundary and the nonabelian
remainder.

For a vendor SU(2) configuration `U`, lift every link to a unit quaternion (`lift`, via
`Bridge.Φ_surj`) and write the factor read by step `k` of face `p` as `1 + x_k` (`x_k = q_k - 1`,
with `q_k` the link quaternion or its conjugate on backward steps).

* `face_price`: `2 · price (faceValue U p) = ‖q₀ q₁ q₂ q₃ - 1‖²` (exact).
* `lin_im`: the linear term `ℓ_p = ∑ₖ x_k` has imaginary components exactly
  `d₁ A^a p` (`a = i, j, k`), where `A^a e` is the `a`-component of the link quaternion: the same
  oriented coboundary as in `Linear`.
* `lin_re`: its real part is `-(1/2) ∑ₖ ‖x_k‖²` (second order).
* `face_split`: `‖(q₀ q₁ q₂ q₃ - 1) - ℓ_p‖ ≤ ∏ₖ (1 + ‖x_k‖) - 1 - ∑ₖ ‖x_k‖ =: r_p`.
* `quad_le_action`: `∑_a Q(A^a) ≤ 4 · energy U + 2 ∑_p r_p²`, so the quadratic form of the
  `Linear` Schur analysis is controlled by the actual Wilson action plus the nonlinear remainder.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.SU2 (φ φ_mul φ_star φ_trace)
open scoped Quaternion

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The unit-quaternion lift of an SU(2) element. -/
def lift (g : SUtwo.El) : S3 := (Φ_surj g).choose

lemma Φ_lift (g : SUtwo.El) : Φ (lift g) = g := (Φ_surj g).choose_spec

lemma lift_norm (g : SUtwo.El) : ‖(lift g : ℍ[ℝ])‖ = 1 := by simpa using (lift g).2

/-- The quaternion read by step `k` of face `p`. -/
def qread (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℍ[ℝ] :=
  if (fsteps p k).neg then star (lift (U (flink p k)) : ℍ[ℝ]) else lift (U (flink p k))

lemma qread_norm (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ‖qread U p k‖ = 1 := by
  unfold qread; split_ifs <;> simp

lemma Xm_q (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : Xm U p k = φ (qread U p k) := by
  have hl : SUtwo.mat (U (flink p k)) = φ (lift (U (flink p k))) := by
    rw [← mat_Φ, Φ_lift]
  unfold Xm qread Step.read
  change SUtwo.mat (if (fsteps p k).neg then (U (flink p k))⁻¹ else U (flink p k)) = _
  split_ifs
  · rw [SUtwo.mat_inv, hl]; exact (φ_star _).symm
  · exact hl

/-- The face quaternion. -/
def fq (U : Config SUtwo n) (p : Face (Per n)) : ℍ[ℝ] :=
  qread U p 0 * qread U p 1 * qread U p 2 * qread U p 3

lemma fq_norm (U : Config SUtwo n) (p : Face (Per n)) : ‖fq U p‖ = 1 := by
  simp [fq, norm_mul, qread_norm]

lemma mat_face (U : Config SUtwo n) (p : Face (Per n)) :
    SUtwo.mat (faceValue U p) = φ (fq U p) := by
  rw [face_mat, Xm_q, Xm_q, Xm_q, Xm_q]
  unfold fq; rw [φ_mul, φ_mul, φ_mul]; rfl

/-- **Exact face action**: `2 · price = ‖q₀ q₁ q₂ q₃ - 1‖²`. -/
theorem face_price (U : Config SUtwo n) (p : Face (Per n)) :
    2 * SUtwo.price (faceValue U p) = ‖fq U p - 1‖ ^ 2 := by
  have htr : (SUtwo.mat (faceValue U p)).trace.re = 2 * (fq U p).re := by
    rw [mat_face]; exact φ_trace _
  unfold Gauge.price
  rw [htr, repDim_two, norm_sub_sq_real, fq_norm, Quaternion.inner_def]
  simp; ring

/-- Link deviations `x_k = q_k - 1`. -/
def xdev (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℍ[ℝ] := qread U p k - 1

/-- The linear term. -/
def lin (U : Config SUtwo n) (p : Face (Per n)) : ℍ[ℝ] := ∑ k, xdev U p k

lemma sum_re (f : Fin 4 → ℍ[ℝ]) : (∑ k, f k).re = ∑ k, (f k).re := by simp [Fin.sum_univ_four]
lemma sum_imI (f : Fin 4 → ℍ[ℝ]) : (∑ k, f k).imI = ∑ k, (f k).imI := by simp [Fin.sum_univ_four]
lemma sum_imJ (f : Fin 4 → ℍ[ℝ]) : (∑ k, f k).imJ = ∑ k, (f k).imJ := by simp [Fin.sum_univ_four]
lemma sum_imK (f : Fin 4 → ℍ[ℝ]) : (∑ k, f k).imK = ∑ k, (f k).imK := by simp [Fin.sum_univ_four]

/-- Link components. -/
def comp (U : Config SUtwo n) (a : Fin 3) (e : Edge (Site n)) : ℝ :=
  match a with
  | 0 => (lift (U e) : ℍ[ℝ]).imI
  | 1 => (lift (U e) : ℍ[ℝ]).imJ
  | 2 => (lift (U e) : ℍ[ℝ]).imK

/-- **The linear term is the oriented coboundary** (imaginary components). -/
theorem lin_im (U : Config SUtwo n) (p : Face (Per n)) :
    (lin U p).imI = d1 (comp U 0) p ∧ (lin U p).imJ = d1 (comp U 1) p ∧
      (lin U p).imK = d1 (comp U 2) p := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold lin d1 xdev qread sgn comp
    simp only [sum_imI, sum_imJ, sum_imK]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp

lemma norm_sub_one_sq (q : ℍ[ℝ]) (hq : ‖q‖ = 1) : ‖q - 1‖ ^ 2 = 2 - 2 * q.re := by
  rw [norm_sub_sq_real, hq, Quaternion.inner_def]; simp; ring

/-- The real part of the linear term is second order. -/
theorem lin_re (U : Config SUtwo n) (p : Face (Per n)) :
    (lin U p).re = -(1 / 2) * ∑ k, ‖xdev U p k‖ ^ 2 := by
  unfold lin xdev
  rw [sum_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_sub_one_sq _ (qread_norm U p k)]; simp; ring

/-- The nonlinear remainder bound. -/
def rem (U : Config SUtwo n) (p : Face (Per n)) : ℝ :=
  (1 + ‖xdev U p 0‖) * (1 + ‖xdev U p 1‖) * (1 + ‖xdev U p 2‖) * (1 + ‖xdev U p 3‖) - 1 -
    (‖xdev U p 0‖ + ‖xdev U p 1‖ + ‖xdev U p 2‖ + ‖xdev U p 3‖)

/-- **Face split**: `‖(q₀q₁q₂q₃ - 1) - ℓ_p‖ ≤ r_p`. -/
theorem face_split (U : Config SUtwo n) (p : Face (Per n)) :
    ‖(fq U p - 1) - lin U p‖ ≤ rem U p := by
  have h := SU2.prod_remainder [xdev U p 0, xdev U p 1, xdev U p 2, xdev U p 3]
  have e1 : ([xdev U p 0, xdev U p 1, xdev U p 2, xdev U p 3].map (1 + ·)).prod = fq U p := by
    simp [xdev, fq, mul_assoc]
  have e2 : [xdev U p 0, xdev U p 1, xdev U p 2, xdev U p 3].sum = lin U p := by
    simp [lin, Fin.sum_univ_four, add_assoc]
  rw [e1, e2] at h
  refine h.trans (le_of_eq ?_)
  simp [rem]; ring

lemma rem_nonneg (U : Config SUtwo n) (p : Face (Per n)) : 0 ≤ rem U p := by
  have := face_split U p; linarith [norm_nonneg ((fq U p - 1) - lin U p)]

/-- **Quadratic form controlled by the action**: `∑_a Q(A^a) ≤ 4 · energy + 2 ∑_p r_p²`. -/
theorem quad_le_action (U : Config SUtwo n) :
    Q (comp U 0) + Q (comp U 1) + Q (comp U 2) ≤ 4 * energy U + 2 * ∑ p, rem U p ^ 2 := by
  unfold Q energy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨hI, hJ, hK⟩ := lin_im U p
  have hnorm : ‖lin U p‖ ^ 2 = (lin U p).re ^ 2 + (lin U p).imI ^ 2 + (lin U p).imJ ^ 2 +
      (lin U p).imK ^ 2 := SU2.norm_sq_eq _
  have hl : ‖lin U p‖ ≤ ‖fq U p - 1‖ + rem U p := by
    have := face_split U p
    have t := norm_sub_norm_le (fq U p - 1) (lin U p)
    have t' := norm_sub_le (fq U p - 1) ((fq U p - 1) - lin U p)
    rw [sub_sub_cancel] at t'
    linarith
  have hp := face_price U p
  have hsq : ‖lin U p‖ ^ 2 ≤ 2 * ‖fq U p - 1‖ ^ 2 + 2 * rem U p ^ 2 := by
    have h0 : 0 ≤ ‖lin U p‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖fq U p - 1‖ - rem U p)]
  rw [← hI, ← hJ, ← hK]
  nlinarith [sq_nonneg (lin U p).re]

end

end Foundations.Substitutions.WilsonTick.Orient
