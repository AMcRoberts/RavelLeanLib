import Foundations.Substitutions.WilsonTick.Aligned

/-! The background Hessian of the Wilson action: the weight `‖s‖` and the curvature cross term.

`Frame`/`Aligned` reduce the paired block, in the gauge quotient, to the covariant Jacobi step of
the background `U`. Its rate is set by the background Hessian of the Wilson action.

**Exact local split (nonlinear, no expansion).**
* `local_quad`: for unit `x` and `s ≠ 0`, `‖s‖ - ⟨x, s*⟩ = (‖s‖/2) ‖x - c‖²`, `c = ‖s‖⁻¹ s*`.
* `energy_split`: the actual Wilson energy with link `e` set to `Φ x` is
  `E_out + (D_e - ‖s‖) + (‖s‖/2) ‖x - c‖²`; with `Frame.deficit_eq`,
  `D_e - ‖s‖ = ½ Σ_{p ∋ e} ‖W_p - ŝ‖²`. The diagonal weight of the background Hessian at `e` is `‖s‖`, not
  the flat coefficient `D_e`.
* `heat_energy`: after the heat-bath draw `x = c y`, the local energy is `E_out + (D_e - ‖s‖) + ‖s‖ v(y)`.

**The curvature cross term (exact).**
* `re_cyc`, `plaq_mixed`: perturbing two consecutive links of a plaquette, `A ↦ A(1 + X)`,
  `A(1+X)(1+Y) B W` has real part `Re P + Re(X P̃) + Re(Y P̃) + Re(X Y P̃)` exactly, `P̃ = B W A` the holonomy
  based at the junction.
* `mixed_curv`: for pure imaginary `X, Y` and `P̃ = p₀ + F`:
  `Re(X Y P̃) = -p₀ (X·Y) - (X × Y)·F`. The second piece is the curvature (commutator) term.
* `mixed_indef`: for `X = i`, `Y = ±j`, `F = f k`: the mixed term is `∓ f`: indefinite, of size `|F|`.
* `F_le`: `|F|² ≤ 2 (1 - Re P̃)` for a unit holonomy.

Consequence. The covariant Jacobi operator of the gauge quotient is the flat-type form with weights
`‖s_e‖`, plus a cross-link term linear in the plaquette field strengths `F_p` and indefinite. Per
plaquette `|F_p| ≤ (2(1 - Re P_p))^{1/2}`, which is `O(β^{-1/2})` in the weak-coupling regime, while the
slow-mode rate is `O(m⁻²)`. At running coupling `β ∼ log m`, `β^{-1/2} ≫ m⁻²`: only a signed
cancellation of `Σ_p (X_p × Y_p)·F_p` over the support of the slow mode can keep the covariant
operator positive at the slow scale. That sum is the term that prevents a fixed-physical-time
estimate.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### Exact local split of the Wilson energy -/

theorem local_quad {x s : ℍ[ℝ]} (hx : ‖x‖ = 1) (hs : s ≠ 0) :
    ‖s‖ - inner ℝ x (star s) = ‖s‖ / 2 * ‖x - ‖s‖⁻¹ • star s‖ ^ 2 := by
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hc : ‖‖s‖⁻¹ • star s‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, _root_.norm_star, inv_mul_cancel₀ hn.ne']
  rw [norm_sub_sq_real, hx, hc, inner_smul_right]
  field_simp
  ring

/-- **Exact local split of the actual Wilson energy.** -/
theorem energy_split (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (x : S3) :
    energy (Function.update U e (Φ x)) =
      Eout U e + (D e - ‖sq U e‖) + ‖sq U e‖ / 2 * ‖(x : ℍ[ℝ]) - cq e U‖ ^ 2 := by
  rw [energy_update hn, pairing_Φ x (sq U e) _ (stapleSum_q U e), D_through hn]
  have h := local_quad (unit_of x) hs
  unfold cq
  linarith

/-- **After the heat-bath draw** `x = c y`: local energy `E_out + (D_e - ‖s‖) + ‖s‖ v(y)`. -/
theorem heat_energy (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (y : S3) :
    energy (Function.update U e (Φ (lmul (cq e U) (cq_norm e U hs) y))) =
      Eout U e + (D e - ‖sq U e‖) + ‖sq U e‖ * vr y := by
  rw [energy_split hn U e hs]
  have hxy : ((lmul (cq e U) (cq_norm e U hs) y : S3) : ℍ[ℝ]) = cq e U * y := rfl
  rw [hxy, show cq e U * (y : ℍ[ℝ]) - cq e U = cq e U * ((y : ℍ[ℝ]) - 1) by noncomm_ring,
    norm_mul, cq_norm e U hs, one_mul]
  have h := norm_sub_sq_real (y : ℍ[ℝ]) 1
  rw [unit_of y, norm_one, inner_def] at h
  simp only [star_one, mul_one] at h
  rw [h]; unfold vr; ring

/-! ### The curvature cross term -/

lemma re_cyc (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

/-- **Exact two-link expansion of a plaquette.** -/
theorem plaq_mixed (A B W X Y : ℍ[ℝ]) :
    (A * (1 + X) * (1 + Y) * B * W).re =
      (A * B * W).re + (X * (B * W * A)).re + (Y * (B * W * A)).re + (X * Y * (B * W * A)).re := by
  rw [show A * (1 + X) * (1 + Y) * B * W =
      A * B * W + A * (X * B * W) + A * (Y * B * W) + A * (X * Y * B * W) by noncomm_ring]
  simp only [Quaternion.re_add]
  rw [re_cyc A (X * B * W), re_cyc A (Y * B * W), re_cyc A (X * Y * B * W)]
  simp only [mul_assoc]

/-- **Curvature term**: `Re(X Y (p₀ + F)) = -p₀ (X·Y) - (X × Y)·F` for pure imaginary `X, Y, F`. -/
theorem mixed_curv (X Y F : ℍ[ℝ]) (hX : X.re = 0) (hY : Y.re = 0) (hF : F.re = 0) (p0 : ℝ) :
    (X * Y * ((p0 : ℍ[ℝ]) + F)).re =
      -p0 * (X.imI * Y.imI + X.imJ * Y.imJ + X.imK * Y.imK) -
        ((X.imJ * Y.imK - X.imK * Y.imJ) * F.imI + (X.imK * Y.imI - X.imI * Y.imK) * F.imJ +
          (X.imI * Y.imJ - X.imJ * Y.imI) * F.imK) := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, hX, hY, hF]
  ring

/-- **Indefinite**: `X = i`, `Y = ± j`, `F = f k` give mixed term `∓ f`. -/
theorem mixed_indef (p0 f : ℝ) (σ : ℝ) :
    (mkq 0 1 0 0 * mkq 0 0 σ 0 * ((p0 : ℍ[ℝ]) + mkq 0 0 0 f)).re = -(σ * f) := by
  rw [mixed_curv _ _ _ rfl rfl rfl p0]
  simp only [mkq_imI, mkq_imJ, mkq_imK]
  ring

/-- `|F|² ≤ 2 (1 - Re P)` for a unit holonomy `P`. -/
theorem F_le (P : S3) :
    (P : ℍ[ℝ]).imI ^ 2 + (P : ℍ[ℝ]).imJ ^ 2 + (P : ℍ[ℝ]).imK ^ 2 ≤ 2 * (1 - (P : ℍ[ℝ]).re) :=
  im_sq_le P

end

end Foundations.Substitutions.WilsonTick.Orient
