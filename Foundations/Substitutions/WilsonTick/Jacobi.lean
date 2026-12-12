import Foundations.Substitutions.WilsonTick.Refined

/-! The paired coupling with the signed center mismatch.

`Refined.pair_refined` bounds the center term by the unsigned `‖c - c'‖ ≤ 2 ‖s - s'‖ / θ`. Here the
center term is replaced by the signed Jacobi image of the replica difference.

* `dIm_exact`: for each color `a`, exactly
  `‖s‖ (Im_a c - Im_a c') = D_e · center(A^a - A'^a)_e - (ρ^a - ρ'^a) - (‖s‖ - ‖s'‖) Im_a c'`
  (`Signed.signed_mismatch`), with `center h = h - D⁻¹ d₁ᵀ d₁ h` the signed Jacobi map, `ρ` the
  nonlinear face remainders (`|ρ| ≤ Σ_{p ∋ e} r_p`, `Signed.rho_le`), and the last term the radial
  tilt (radial mismatch times the center's own imaginary part, small near the flat background).
* `center_close`: in a common local gauge where `Re c + Re c' ≥ 1`,
  `‖c - c'‖² ≤ 5 Σ_a (Im_a c - Im_a c')²` (the real part is controlled by the imaginary parts).
* `pair_refined_gen`: `pair_refined` with any bound `‖c - c'‖² ≤ C`.
* `pair_signed`: on the actual paired block with both staples `≥ θ`, in that gauge, the shared-noise
  coupling of the two actual conditional updates satisfies
  `β E ‖x - x'‖² ≤ (1 + 2d) · 5 β Σ_a J_a² + (12/θ)(t d + (2 + t) e^{-t/2} K)`,
  `J_a = (D_e center(A^a - A'^a)_e - (ρ^a - ρ'^a) - (‖s‖ - ‖s'‖) Im_a c') / ‖s‖`, `d = 8K‖s - s'‖/θ`.
  Common-exterior links enter `center(A - A')` with coefficient `0` (`Signed.center_local`).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Quaternion ENNReal Finset
open Foundations.Substitutions.WilsonTick.Bridge (S3)
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real

noncomputable section

set_option autoImplicit false

/-! ### Unit quaternions near the identity: the real part follows the imaginary parts -/

lemma imsum (c c' : ℍ[ℝ]) : ∑ a : Fin 3, (imL a c - imL a c') ^ 2 =
    (c.imI - c'.imI) ^ 2 + (c.imJ - c'.imJ) ^ 2 + (c.imK - c'.imK) ^ 2 := by
  simp [Fin.sum_univ_three, imL]

lemma norm_split (c c' : ℍ[ℝ]) :
    ‖c - c'‖ ^ 2 = (c.re - c'.re) ^ 2 + ∑ a : Fin 3, (imL a c - imL a c') ^ 2 := by
  rw [imsum, SU2.norm_sq_eq]; simp; ring

lemma re_diff_sq (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) (hS : 1 ≤ c.re + c'.re) :
    (c.re - c'.re) ^ 2 ≤ 4 * ∑ a : Fin 3, (imL a c - imL a c') ^ 2 := by
  rw [imsum]
  have n1 := SU2.norm_sq_eq c
  have n2 := SU2.norm_sq_eq c'
  rw [hc] at n1; rw [hc'] at n2
  set x1 := c'.imI - c.imI; set x2 := c'.imJ - c.imJ; set x3 := c'.imK - c.imK
  set y1 := c'.imI + c.imI; set y2 := c'.imJ + c.imJ; set y3 := c'.imK + c.imK
  have hprod : (c.re - c'.re) * (c.re + c'.re) = x1 * y1 + x2 * y2 + x3 * y3 := by
    simp only [x1, x2, x3, y1, y2, y3]; nlinarith
  have hcs : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
    nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1), sq_nonneg (x2 * y3 - x3 * y2)]
  have hy : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ 4 := by
    simp only [y1, y2, y3]
    nlinarith [sq_nonneg (c'.imI - c.imI), sq_nonneg (c'.imJ - c.imJ), sq_nonneg (c'.imK - c.imK),
      sq_nonneg c.re, sq_nonneg c'.re]
  have hx : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = (c.imI - c'.imI) ^ 2 + (c.imJ - c'.imJ) ^ 2 + (c.imK - c'.imK) ^ 2 := by
    simp only [x1, x2, x3]; ring
  have hS2 : (c.re - c'.re) ^ 2 ≤ ((c.re - c'.re) * (c.re + c'.re)) ^ 2 := by
    rw [mul_pow]
    have : 1 ≤ (c.re + c'.re) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (c.re - c'.re)]
  rw [← hx]
  calc (c.re - c'.re) ^ 2 ≤ ((c.re - c'.re) * (c.re + c'.re)) ^ 2 := hS2
    _ = (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 := by rw [hprod]
    _ ≤ (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := hcs
    _ ≤ (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * 4 := by gcongr
    _ = _ := by ring

/-- **Centers near the identity**: `‖c - c'‖² ≤ 5 Σ_a (Im_a c - Im_a c')²`. -/
theorem center_close (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) (hS : 1 ≤ c.re + c'.re) :
    ‖c - c'‖ ^ 2 ≤ 5 * ∑ a : Fin 3, (imL a c - imL a c') ^ 2 := by
  rw [norm_split]; have := re_diff_sq c c' hc hc' hS; linarith

variable {n : YM.Lattice.Side}

/-- The signed center-mismatch component. -/
def Jc (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n) (e : YM.Lattice.Edge (YM.Lattice.Site n))
    (a : Fin 3) : ℝ :=
  (D e * center (comp U a - comp U' a) e - (rho U e a - rho U' e a) -
    (‖sq U e‖ - ‖sq U' e‖) * imL a (cq e U')) / ‖sq U e‖

/-- **Exact signed center mismatch**: `Im_a c - Im_a c' = J_a`. -/
theorem dIm_exact (hn : 2 ≤ (n : ℕ)) (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n)
    (e : YM.Lattice.Edge (YM.Lattice.Site n)) (a : Fin 3) (hD : D e ≠ 0) (hs : 0 < ‖sq U e‖) :
    imL a (cq e U) - imL a (cq e U') = Jc U U' e a := by
  have h := signed_mismatch hn U U' e a hD
  unfold Jc
  rw [eq_div_iff hs.ne']
  linarith

/-- The size of `J_a`: `|J_a| ≤ (D_e |center(A^a - A'^a)_e| + Σ r + Σ r' + |‖s‖ - ‖s'‖| |Im_a c'|) / ‖s‖`. -/
theorem Jc_bound (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n)
    (e : YM.Lattice.Edge (YM.Lattice.Site n)) (a : Fin 3) (hs : 0 < ‖sq U e‖) (hD0 : 0 ≤ D e) :
    |Jc U U' e a| ≤ (D e * |center (comp U a - comp U' a) e| + ∑ p ∈ through e, r3 U p (pos e p) +
      ∑ p ∈ through e, r3 U' p (pos e p) + |‖sq U e‖ - ‖sq U' e‖| * |imL a (cq e U')|) / ‖sq U e‖ := by
  unfold Jc
  rw [abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  have h1 := rho_le U e a
  have h2 := rho_le U' e a
  calc |D e * center (comp U a - comp U' a) e - (rho U e a - rho U' e a) -
        (‖sq U e‖ - ‖sq U' e‖) * imL a (cq e U')|
      ≤ |D e * center (comp U a - comp U' a) e| + |rho U e a| + |rho U' e a| +
          |(‖sq U e‖ - ‖sq U' e‖) * imL a (cq e U')| := by
        have := abs_sub (D e * center (comp U a - comp U' a) e - (rho U e a - rho U' e a))
          ((‖sq U e‖ - ‖sq U' e‖) * imL a (cq e U'))
        have := abs_sub (D e * center (comp U a - comp U' a) e) (rho U e a - rho U' e a)
        have := abs_sub (rho U e a) (rho U' e a)
        linarith
    _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hD0]
        linarith

/-! ### The coupling with a general center bound -/

/-- `pair_refined` with any center bound `‖c - c'‖² ≤ C`. -/
theorem pair_refined_gen (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n)
    (e : YM.Lattice.Edge (YM.Lattice.Site n)) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖) {t : ℝ} (ht : 0 ≤ t) {C : ℝ}
    (hC : ‖cq e U - cq e U'‖ ^ 2 ≤ C) :
    ∃ γ : Measure (S3 × S3),
      γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U (norm_pos_iff.mp (by linarith))) ∧
      γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' (norm_pos_iff.mp (by linarith))) ∧
      ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (β * C * (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
          12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K)) := by
  have hs0 : 0 < ‖sq U e‖ := by linarith
  have hs0' : 0 < ‖sq U' e‖ := by linarith
  have hκ : 1 ≤ β * ‖sq U e‖ := hβθ.trans (by gcongr)
  have hκ' : 1 ≤ β * ‖sq U' e‖ := hβθ.trans (by gcongr)
  refine ⟨cpl _ _ _ _ _ _, cpl_fst hκ hκ' _ _ _ _, cpl_snd hκ hκ' _ _ _ _, ?_⟩
  have hmeas : Measurable fun q : S3 × S3 => ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) := by
    apply ENNReal.measurable_ofReal.comp
    exact (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2).measurable
  simp_rw [ENNReal.ofReal_mul hβ.le]
  rw [lintegral_const_mul _ hmeas]
  refine (mul_le_mul' le_rfl (cpl_cost_refined hκ hκ' _ _ _ _ ht)).trans ?_
  rw [← ENNReal.ofReal_mul hβ.le]
  apply ENNReal.ofReal_le_ofReal
  set B := ‖sq U e - sq U' e‖
  set M := Mm (β * ‖sq U e‖) (β * ‖sq U' e‖)
  have hM := Mm_le hκ hκ'
  have hM0 := Mm_nonneg hκ hκ'
  have hK : 16 ≤ K := K_ge
  have hd := defect_le_abs hκ hκ'
  rw [show β * ‖sq U' e‖ / (β * ‖sq U e‖) = ‖sq U' e‖ / ‖sq U e‖ by field_simp] at hd
  have hl := log_ratio hθ hs hs'
  have hn : |‖sq U' e‖ - ‖sq U e‖| ≤ B := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
  have hδ : 1 - M ≤ 8 * K * B / θ := by
    have := hd.trans (mul_le_mul_of_nonneg_left (hl.trans (div_le_div_of_nonneg_right hn hθ.le))
      (by linarith))
    rw [mul_div_assoc]; exact this
  have hw : β * (6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖)) ≤ 12 / θ := by
    have e1 : β * (6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖)) = 6 / ‖sq U e‖ + 6 / ‖sq U' e‖ := by
      field_simp
    rw [e1]
    have a1 : 6 / ‖sq U e‖ ≤ 6 / θ := div_le_div_of_nonneg_left (by norm_num) hθ hs
    have a2 : 6 / ‖sq U' e‖ ≤ 6 / θ := div_le_div_of_nonneg_left (by norm_num) hθ hs'
    have : 12 / θ = 6 / θ + 6 / θ := by ring
    linarith
  set d := 8 * K * B / θ
  set E := Real.exp (-(t / 2))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hX : t * (1 - M) + (2 + t) * E * K ≤ t * d + (2 + t) * E * K := by
    have := mul_le_mul_of_nonneg_left hδ ht; linarith
  have hX0 : 0 ≤ t * (1 - M) + (2 + t) * E * K :=
    add_nonneg (mul_nonneg ht (by linarith)) (mul_nonneg (mul_nonneg (by linarith) hE) (by linarith))
  have t1 : β * (‖cq e U - cq e U'‖ ^ 2 * (M + 3 * (1 - M))) ≤ β * C * (1 + 2 * d) := by
    have hm : M + 3 * (1 - M) ≤ 1 + 2 * d := by linarith
    have hm0 : 0 ≤ M + 3 * (1 - M) := by linarith
    have hC0 : 0 ≤ C := (sq_nonneg _).trans hC
    calc β * (‖cq e U - cq e U'‖ ^ 2 * (M + 3 * (1 - M))) ≤ β * (C * (1 + 2 * d)) := by gcongr
      _ = _ := by ring
  have t2 : β * ((6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖)) * (t * (1 - M) + (2 + t) * E * K)) ≤
      12 / θ * (t * d + (2 + t) * E * K) := by
    calc β * ((6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖)) * (t * (1 - M) + (2 + t) * E * K))
        = (β * (6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖))) * (t * (1 - M) + (2 + t) * E * K) := by ring
      _ ≤ 12 / θ * (t * d + (2 + t) * E * K) :=
          mul_le_mul hw hX hX0 (div_nonneg (by norm_num) hθ.le)
  rw [mul_add]
  linarith

/-- **Paired coupling with the signed center mismatch**: on the actual block, with both staples
`≥ θ` and both centers in a common local gauge (`Re c + Re c' ≥ 1`),
`β E ‖x - x'‖² ≤ (1 + 2d) · 5 β Σ_a J_a² + (12/θ)(t d + (2 + t) e^{-t/2} K)`. -/
theorem pair_signed (hn : 2 ≤ (n : ℕ)) (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n)
    (e : YM.Lattice.Edge (YM.Lattice.Site n)) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖) (hD : D e ≠ 0)
    (hgauge : 1 ≤ (cq e U).re + (cq e U').re) {t : ℝ} (ht : 0 ≤ t) :
    ∃ γ : Measure (S3 × S3),
      γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U (norm_pos_iff.mp (by linarith))) ∧
      γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' (norm_pos_iff.mp (by linarith))) ∧
      ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (β * (5 * ∑ a : Fin 3, Jc U U' e a ^ 2) *
            (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
          12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K)) := by
  have hs0 : 0 < ‖sq U e‖ := by linarith
  have hs0' : 0 < ‖sq U' e‖ := by linarith
  have hC : ‖cq e U - cq e U'‖ ^ 2 ≤ 5 * ∑ a : Fin 3, Jc U U' e a ^ 2 := by
    have h := center_close (cq e U) (cq e U') (cq_norm e U (norm_pos_iff.mp hs0))
      (cq_norm e U' (norm_pos_iff.mp hs0')) hgauge
    have : ∀ a : Fin 3, (imL a (cq e U) - imL a (cq e U')) ^ 2 = Jc U U' e a ^ 2 := fun a => by
      rw [dIm_exact hn U U' e a hD hs0]
    simp_rw [this] at h
    exact h
  exact pair_refined_gen U U' e hβ hθ hβθ hs hs' ht hC

/-! ### Every link lies in a face -/

lemma through_nonempty (e : YM.Lattice.Edge (YM.Lattice.Site n)) : (through e).Nonempty := by
  classical
  obtain ⟨x, μ⟩ := e
  by_cases h : μ = 0
  · subst h
    refine ⟨(x, ⟨(0, 1), by decide⟩), ?_⟩
    simp only [through, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, (flink_vals _).1⟩
  · have hlt : (0 : Fin 4) < μ := Fin.pos_iff_ne_zero.mpr h
    refine ⟨(x, ⟨(0, μ), hlt⟩), ?_⟩
    simp only [through, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨3, (flink_vals _).2.2.2⟩

/-- `D_e ≠ 0` for every link (`n ≥ 2`). -/
lemma D_ne (hn : 2 ≤ (n : ℕ)) (e : YM.Lattice.Edge (YM.Lattice.Site n)) : D e ≠ 0 := by
  rw [D_through hn]
  exact_mod_cast (through_nonempty e).card_pos.ne'

/-- `pair_signed` without the `D_e ≠ 0` hypothesis. -/
theorem pair_signed' (hn : 2 ≤ (n : ℕ)) (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n)
    (e : YM.Lattice.Edge (YM.Lattice.Site n)) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖)
    (hgauge : 1 ≤ (cq e U).re + (cq e U').re) {t : ℝ} (ht : 0 ≤ t) :
    ∃ γ : Measure (S3 × S3),
      γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U (norm_pos_iff.mp (by linarith))) ∧
      γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' (norm_pos_iff.mp (by linarith))) ∧
      ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (β * (5 * ∑ a : Fin 3, Jc U U' e a ^ 2) *
            (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
          12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K)) :=
  pair_signed hn U U' e hβ hθ hβθ hs hs' (D_ne hn e) hgauge ht

end

end Foundations.Substitutions.WilsonTick.Orient
