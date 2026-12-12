import Foundations.Substitutions.WilsonTick.Inject

/-! The frame-covariant coupling and the exact covariant Jacobi mismatch.

`Inject` shows that the shared-noise update rotates a Cartan mismatch into the other colors with
variance `Θ(|J|²/β)` and charges the curl energy accordingly. This file identifies that term exactly.

* `matched_isometry`, `matched_center`: the matched update is an isometry of the link mismatch,
  `‖(c - c') y‖ = ‖c - c'‖ = (J_re² + Σ J_a²)^{1/2}` for every draw `y`. The "injection" is a pure rotation
  of the mismatch quaternion by the independent per-link noise; total mismatch is conserved.
* The shared frame is not gauge covariant: a pure-gauge pair `c' = a c b*` is sent to `c' y`, which is
  not `a (c y) b*`. Frame-covariant coupling: draw `y' = b y b*` for the second replica.
  `conjIso`, `conj_re`: conjugation by a unit is an isometry fixing `Re`, so `y'` has the same centered
  law (`frame_law`, from `Inject.iso_inv`). `gauge_pair`: if `c' = a c b*`, the coupled new links satisfy
  `N' = a N b*` exactly (pure-gauge pairs stay gauge related; no injection in the gauge quotient).
  `frame_rel`: in general `‖N - a* N' b‖ = ‖c - a* c' b‖` for every draw: the frame-relative mismatch is
  deterministic.
* `tangent_identity`, `center_tangent`, `cq_tangent`: for the actual centers `c = ‖s‖⁻¹ s*`,
  `‖c - c'‖² - ‖c - c'‖⁴/4 = ‖P⊥_{c'}(s* - s'*)‖² / ‖s‖²`, where `s - s' = Σ_{p ∋ e} (oriented staple_p(U) -
  oriented staple_p(U'))`. No flat coefficient `D_e`, no noise: the update is the covariant Jacobi step
  with weight `1/‖s‖` on the tangential part of the grouped oriented staple difference.
* `frame_tangent`: the same for the frame-relative mismatch, with the staple of the second replica
  rotated by the frame `(a, b)`.

Consequence. Decomposing against the flat center with coefficient `D_e` (as in `Jacobi`/`GaugeFree`)
puts `(D_e - ‖s‖) · center / ‖s‖ = O(|D|/β)` into `ε_det`; this coefficient defect, and the matching part
of the nonlinear face remainder `ρ - ρ'`, are artifacts of that comparison. In the frame-covariant
comparison the update is deterministic and the only remaining quantity is the covariant Jacobi
defect `‖s‖ δ_e - P⊥(s - ŝ')`: the covariant Laplacian of the mismatch in the background `U`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### The matched update is an isometry of the mismatch -/

theorem matched_isometry (w y : ℍ[ℝ]) (hy : ‖y‖ = 1) : ‖w * y‖ = ‖w‖ := by
  rw [norm_mul, hy, mul_one]

/-- For every draw, the squared mismatch of the matched new links is `J_re² + Σ_a J_a²`. -/
theorem matched_center (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n))
    (hs : 0 < ‖sq U e‖) (y : S3) :
    ‖cq e U * y - cq e U' * y‖ ^ 2 = Jre U U' e ^ 2 + ∑ a : Fin 3, Jc U U' e a ^ 2 := by
  rw [← sub_mul, matched_isometry _ _ (unit_of y), center_exact hn U U' e hs]

/-! ### Conjugation by a unit -/

lemma mul_star_unit {b : ℍ[ℝ]} (hb : ‖b‖ = 1) : b * star b = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hb]; norm_num

lemma star_mul_unit {b : ℍ[ℝ]} (hb : ‖b‖ = 1) : star b * b = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hb]; norm_num

/-- `Re (b q b*) = Re q` for unit `b`. -/
lemma conj_re {b : ℍ[ℝ]} (hb : ‖b‖ = 1) (q : ℍ[ℝ]) : (b * q * star b).re = q.re := by
  have h := SU2.norm_sq_eq b
  rw [hb] at h
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination (-q.re) * h

/-- Conjugation by a unit as a linear isometry. -/
def conjIso (b : ℍ[ℝ]) (hb : ‖b‖ = 1) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun q := b * q * star b
  invFun q := star b * q * b
  map_add' p q := by noncomm_ring
  map_smul' c q := by
    simp only [RingHom.id_apply]; rw [mul_smul_comm, smul_mul_assoc]
  left_inv q := by
    show star b * (b * q * star b) * b = q
    rw [show star b * (b * q * star b) * b = (star b * b) * q * (star b * b) by noncomm_ring,
      star_mul_unit hb, one_mul, mul_one]
  right_inv q := by
    show b * (star b * q * b) * star b = q
    rw [show b * (star b * q * b) * star b = (b * star b) * q * (b * star b) by noncomm_ring,
      mul_star_unit hb, one_mul, mul_one]
  norm_map' q := by
    show ‖b * q * star b‖ = ‖q‖
    rw [norm_mul, norm_mul, _root_.norm_star, hb]; ring

/-- **The frame-covariant draw has the same law**: `∫ G(b y b*) f_κ = ∫ G(y) f_κ`. -/
theorem frame_law {b : ℍ[ℝ]} (hb : ‖b‖ = 1) (κ : ℝ) (G : ℍ[ℝ] → ℝ) :
    ∫ y, G (b * (y : ℍ[ℝ]) * star b) * fc κ y ∂σ = ∫ y, G (y : ℍ[ℝ]) * fc κ y ∂σ :=
  iso_inv (conjIso b hb) (conj_re hb) κ G

/-- **Pure-gauge pairs stay gauge related**: if `c' = a c b*`, then `c' (b y b*) = a (c y) b*`. -/
theorem gauge_pair {a b c y : ℍ[ℝ]} (hb : ‖b‖ = 1) :
    (a * c * star b) * (b * y * star b) = a * (c * y) * star b := by
  rw [show a * c * star b * (b * y * star b) = a * c * (star b * b) * y * star b by noncomm_ring,
    star_mul_unit hb, mul_one]; noncomm_ring

/-- **Frame-relative mismatch is deterministic**: `a* (c' (b y b*)) b = (a* c' b) y`, hence
`‖c y - a* (c' (b y b*)) b‖ = ‖c - a* c' b‖` for unit `y`. -/
theorem frame_rel {a b c c' y : ℍ[ℝ]} (hb : ‖b‖ = 1) (hy : ‖y‖ = 1) :
    ‖c * y - star a * (c' * (b * y * star b)) * b‖ = ‖c - star a * c' * b‖ := by
  rw [show star a * (c' * (b * y * star b)) * b = star a * c' * b * y * (star b * b) by noncomm_ring,
    star_mul_unit hb, mul_one, ← sub_mul, matched_isometry _ _ hy]

/-! ### The exact covariant Jacobi mismatch -/

/-- Tangential projection off a unit `v`. -/
def perp (v x : ℍ[ℝ]) : ℍ[ℝ] := x - inner ℝ x v • v

lemma perp_sq {v : ℍ[ℝ]} (hv : ‖v‖ = 1) (x : ℍ[ℝ]) :
    ‖perp v x‖ ^ 2 = ‖x‖ ^ 2 - inner ℝ x v ^ 2 := by
  unfold perp
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- For unit `u, v`: `‖u - v‖² - ‖u - v‖⁴/4 = ‖P⊥_v (u - v)‖²`. -/
theorem tangent_identity {u v : ℍ[ℝ]} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 - ‖u - v‖ ^ 4 / 4 = ‖perp v (u - v)‖ ^ 2 := by
  rw [perp_sq hv, inner_sub_left, real_inner_self_eq_norm_sq, hv]
  have h := norm_sub_sq_real u v
  rw [hu, hv] at h
  have e4 : ‖u - v‖ ^ 4 = (‖u - v‖ ^ 2) ^ 2 := by ring
  rw [e4, h]
  ring

lemma perp_linear (v x y : ℍ[ℝ]) : perp v (x - y) = perp v x - perp v y := by
  unfold perp; rw [inner_sub_left, sub_smul]; abel

lemma perp_smul (v x : ℍ[ℝ]) (t : ℝ) : perp v (t • x) = t • perp v x := by
  unfold perp; rw [inner_smul_left, smul_sub, smul_smul]; simp

lemma perp_self {v : ℍ[ℝ]} (hv : ‖v‖ = 1) : perp v v = 0 := by
  unfold perp; rw [real_inner_self_eq_norm_sq, hv]; simp

/-- **Covariant center mismatch**: for nonzero `s, s'` with `u = s/‖s‖`, `v = s'/‖s'‖`,
`‖u - v‖² - ‖u - v‖⁴/4 = ‖P⊥_v (s - s')‖² / ‖s‖²`. -/
theorem center_tangent {s s' : ℍ[ℝ]} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    ‖‖s‖⁻¹ • s - ‖s'‖⁻¹ • s'‖ ^ 2 - ‖‖s‖⁻¹ • s - ‖s'‖⁻¹ • s'‖ ^ 4 / 4 =
      ‖perp (‖s'‖⁻¹ • s') (s - s')‖ ^ 2 / ‖s‖ ^ 2 := by
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hn' : 0 < ‖s'‖ := norm_pos_iff.mpr hs'
  have hu : ‖‖s‖⁻¹ • s‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hv : ‖‖s'‖⁻¹ • s'‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn'.ne']
  rw [tangent_identity hu hv]
  set v := ‖s'‖⁻¹ • s'
  have hs'v : s' = ‖s'‖ • v := by
    simp only [v, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]
  have hp : perp v (‖s‖⁻¹ • s - v) = ‖s‖⁻¹ • perp v (s - s') := by
    rw [perp_linear, perp_self hv, sub_zero, perp_smul, perp_linear, hs'v, perp_smul,
      perp_self hv, smul_zero, sub_zero]
  rw [hp, norm_smul, mul_pow, norm_inv, norm_norm, inv_pow]
  field_simp

/-- **The actual centers**: `‖c - c'‖² - ‖c - c'‖⁴/4 = ‖P⊥_{c'} (s* - s'*)‖² / ‖s‖²`, with
`s = Σ_{p ∋ e}` oriented staples (`OneLink.sq`). -/
theorem cq_tangent (U U' : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0)
    (hs' : sq U' e ≠ 0) :
    ‖cq e U - cq e U'‖ ^ 2 - ‖cq e U - cq e U'‖ ^ 4 / 4 =
      ‖perp (cq e U') (star (sq U e) - star (sq U' e))‖ ^ 2 / ‖sq U e‖ ^ 2 := by
  have h := center_tangent (star_ne_zero.mpr hs) (star_ne_zero.mpr hs')
  simp only [_root_.norm_star] at h
  exact h

/-- **Frame-covariant block step, exact**: for unit frames `a, b` and unit draw `y`, with
`N = c y`, `N' = c' (b y b*)`, the frame-relative mismatch `w = N - a* N' b` satisfies
`‖w‖² - ‖w‖⁴/4 = ‖P⊥_{ĉ'}(s* - ŝ'*)‖² / ‖s‖²`, where `ŝ' = b* s' a` is the frame-rotated staple
and `ĉ' = ‖ŝ'‖⁻¹ ŝ'* = a* c' b`. Deterministic in `y`. -/
theorem frame_tangent (U U' : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0)
    (hs' : sq U' e ≠ 0) {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (y : S3) :
    let w := cq e U * y - star a * (cq e U' * (b * y * star b)) * b
    let sh := star b * sq U' e * a
    ‖w‖ ^ 2 - ‖w‖ ^ 4 / 4 =
      ‖perp (‖sh‖⁻¹ • star sh) (star (sq U e) - star sh)‖ ^ 2 / ‖sq U e‖ ^ 2 := by
  intro w sh
  have hsh_norm : ‖sh‖ = ‖sq U' e‖ := by
    simp only [sh]; rw [norm_mul, norm_mul, _root_.norm_star, hb, ha]; ring
  have hsh : sh ≠ 0 := by
    rw [← norm_pos_iff, hsh_norm]; exact norm_pos_iff.mpr hs'
  have hc' : star a * cq e U' * b = ‖sh‖⁻¹ • star sh := by
    rw [hsh_norm]
    simp only [sh, cq, star_mul, star_star, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hw : ‖w‖ = ‖cq e U - ‖sh‖⁻¹ • star sh‖ := by
    simp only [w]; rw [frame_rel hb (unit_of y), hc']
  rw [hw]
  have h := center_tangent (star_ne_zero.mpr hs) (star_ne_zero.mpr hsh)
  simp only [_root_.norm_star] at h
  exact h

/-! ### The background staple disorder -/

/-- **Exact staple disorder**: `D_e - ‖s‖ = ½ Σ_{p ∋ e} ‖W_p - ŝ‖²`, `ŝ = s/‖s‖`, `W_p` the oriented
staples. This is the coefficient defect of the flat comparison; it vanishes iff all staples agree. -/
theorem deficit_eq (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0) :
    D e - ‖sq U e‖ =
      (1 / 2) * ∑ p ∈ through e, ‖squat U p (pos e p) - ‖sq U e‖⁻¹ • sq U e‖ ^ 2 := by
  have hn0 : 0 < ‖sq U e‖ := norm_pos_iff.mpr hs
  set u := ‖sq U e‖⁻¹ • sq U e with hu_def
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  have hterm : ∀ p ∈ through e, ‖squat U p (pos e p) - u‖ ^ 2 =
      2 - 2 * inner ℝ (squat U p (pos e p)) u := fun p _ => by
    rw [norm_sub_sq_real, squat_norm, hu]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner]
  have hsum : (∑ p ∈ through e, squat U p (pos e p)) = sq U e := rfl
  have hsu : inner ℝ (sq U e) u = ‖sq U e‖ := by
    rw [hu_def, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  rw [hsum, hsu, Finset.sum_const, nsmul_eq_mul, D_through hn]
  ring

/-- **Unsigned diagnostic**: dropping the tangential projection and the signs,
`‖w‖² - ‖w‖⁴/4 ≤ (Σ_{p ∋ e} ‖W_p - b* W'_p a‖)² / ‖s‖²`. Since `‖s‖ = D_e - ½ Σ ‖W_p - ŝ‖²`
(`deficit_eq`), the unsigned bound carries the expansion factor `D_e/‖s‖ = 1 + Θ(disorder)`. -/
theorem frame_unsigned (U U' : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0)
    (hs' : sq U' e ≠ 0) {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (y : S3) :
    ‖cq e U * y - star a * (cq e U' * (b * y * star b)) * b‖ ^ 2 -
        ‖cq e U * y - star a * (cq e U' * (b * y * star b)) * b‖ ^ 4 / 4 ≤
      (∑ p ∈ through e, ‖squat U p (pos e p) - star b * squat U' p (pos e p) * a‖) ^ 2 /
        ‖sq U e‖ ^ 2 := by
  have h := frame_tangent U U' e hs hs' ha hb y
  simp only at h
  rw [h]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  set sh := star b * sq U' e * a with hsh_def
  have hsh_norm : ‖sh‖ = ‖sq U' e‖ := by
    rw [hsh_def, norm_mul, norm_mul, _root_.norm_star, hb, ha]; ring
  have hn' : 0 < ‖sh‖ := by rw [hsh_norm]; exact norm_pos_iff.mpr hs'
  have hv : ‖‖sh‖⁻¹ • star sh‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, _root_.norm_star, inv_mul_cancel₀ hn'.ne']
  have hp := perp_sq hv (star (sq U e) - star sh)
  have h1 : ‖perp (‖sh‖⁻¹ • star sh) (star (sq U e) - star sh)‖ ≤ ‖star (sq U e) - star sh‖ := by
    nlinarith [norm_nonneg (perp (‖sh‖⁻¹ • star sh) (star (sq U e) - star sh)),
      norm_nonneg (star (sq U e) - star sh),
      sq_nonneg (inner ℝ (star (sq U e) - star sh) (‖sh‖⁻¹ • star sh))]
  have h2 : ‖star (sq U e) - star sh‖ = ‖sq U e - sh‖ := by rw [← star_sub, _root_.norm_star]
  have h3 : sh = ∑ p ∈ through e, star b * squat U' p (pos e p) * a := by
    rw [hsh_def]; unfold sq; rw [Finset.mul_sum, Finset.sum_mul]
  have h4 : ‖sq U e - sh‖ ≤ ∑ p ∈ through e, ‖squat U p (pos e p) - star b * squat U' p (pos e p) * a‖ := by
    rw [h3]; unfold sq; rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
  exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans (h2 ▸ h4)) 2

end

end Foundations.Substitutions.WilsonTick.Orient
