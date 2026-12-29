import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelModularLift

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

open Matrix Complex Real Topology Filter
open scoped Matrix.Norms.Elementwise UpperHalfPlane Classical

noncomputable section

/-! ### 1. Definition & Positive-Definite Sylvester Lower Bound -/

/-- Quadratic form `nᵀ Z n` for `Z : Plane` and `n : Fin 2 → ℤ`. -/
def quadForm (Z : Plane) (n : Fin 2 → ℤ) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (n i : ℂ) * Z i j * (n j : ℂ)

/-- Single summand `exp (π i nᵀ Z n)` of the genus-2 Siegel theta series. -/
def siegelThetaTerm (Z : Plane) (n : Fin 2 → ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * quadForm Z n)

/-- The genus-2 Siegel theta nullwert `θ(Z) = ∑_{n ∈ ℤ²} exp (π i nᵀ Z n)`. -/
def siegelTheta (Z : Plane) : ℂ :=
  ∑' n : Fin 2 → ℤ, siegelThetaTerm Z n

/-- Weight-2 fourth power `Θ_{I₄}(Z) = θ(Z)⁴`. -/
def siegelTheta4 (Z : Plane) : ℂ :=
  siegelTheta Z ^ 4

/-- Euclidean squared norm `n₀² + n₁²` of an integer vector `n : Fin 2 → ℤ`. -/
def intNormSq (n : Fin 2 → ℤ) : ℝ :=
  (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2

theorem intNormSq_nonneg (n : Fin 2 → ℤ) : 0 ≤ intNormSq n := by
  unfold intNormSq; positivity

theorem quadForm_add (Z H : Plane) (n : Fin 2 → ℤ) :
    quadForm (Z + H) n = quadForm Z n + quadForm H n := by
  simp only [quadForm, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem quadForm_smul (c : ℂ) (Z : Plane) (n : Fin 2 → ℤ) :
    quadForm (c • Z) n = c * quadForm Z n := by
  simp only [quadForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_quadForm_le (H : Plane) (n : Fin 2 → ℤ) :
    ‖quadForm H n‖ ≤ 2 * ‖H‖ * intNormSq n := by
  have hterm (i j : Fin 2) : ‖(n i : ℂ) * H i j * (n j : ℂ)‖ ≤
      ‖H‖ * (|(n i : ℝ)| * |(n j : ℝ)|) := by
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    have hH : ‖H i j‖ ≤ ‖H‖ := norm_entry_le_entrywise_sup_norm H
    have hni : 0 ≤ |(n i : ℝ)| := abs_nonneg _
    have hnj : 0 ≤ |(n j : ℝ)| := abs_nonneg _
    calc |(n i : ℝ)| * ‖H i j‖ * |(n j : ℝ)|
        = ‖H i j‖ * (|(n i : ℝ)| * |(n j : ℝ)|) := by ring
      _ ≤ ‖H‖ * (|(n i : ℝ)| * |(n j : ℝ)|) :=
          mul_le_mul_of_nonneg_right hH (mul_nonneg hni hnj)
  have hsum : ‖quadForm H n‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖H‖ * (|(n i : ℝ)| * |(n j : ℝ)|) := by
    unfold quadForm
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j))
  have hsq : ∑ i : Fin 2, ∑ j : Fin 2, |(n i : ℝ)| * |(n j : ℝ)| ≤ 2 * intNormSq n := by
    simp only [Fin.sum_univ_two, intNormSq]
    apply sub_nonneg.mp
    have pos := sq_nonneg (|(n 0 : ℝ)| - |(n 1 : ℝ)|)
    rw [sub_sq, sq_abs, sq_abs] at pos
    exact pos.trans_eq (by ring_nf; rw [sq_abs,sq_abs]; ring)
  calc ‖quadForm H n‖
      ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖H‖ * (|(n i : ℝ)| * |(n j : ℝ)|) := hsum
    _ = ‖H‖ * ∑ i : Fin 2, ∑ j : Fin 2, |(n i : ℝ)| * |(n j : ℝ)| := by
          simp only [Finset.mul_sum]
    _ ≤ ‖H‖ * (2 * intNormSq n) := mul_le_mul_of_nonneg_left hsq (norm_nonneg H)
    _ = 2 * ‖H‖ * intNormSq n := by ring

theorem norm_siegelThetaTerm (Z : Plane) (n : Fin 2 → ℤ) :
    ‖siegelThetaTerm Z n‖ =
      Real.exp (-Real.pi * ∑ i : Fin 2, ∑ j : Fin 2, (n i : ℝ) * (Z i j).im * (n j : ℝ)) := by
  unfold siegelThetaTerm quadForm
  rw [Complex.norm_exp]
  congr 1
  have hre : ((Real.pi : ℂ) * Complex.I *
      ∑ i : Fin 2, ∑ j : Fin 2, (n i : ℂ) * Z i j * (n j : ℂ)).re =
      -Real.pi * ∑ i : Fin 2, ∑ j : Fin 2, (n i : ℝ) * (Z i j).im * (n j : ℝ) := by
    simp only [Fin.sum_univ_two, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_im, Complex.add_im]
    ring
  exact hre

/-- Pure algebraic Sylvester positive-definite lower bound for every `Z ∈ SiegelHalf`. -/
theorem siegelHalf_eigen_lower {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 2 → ℝ,
      c * (w 0 ^ 2 + w 1 ^ 2) ≤ ∑ i : Fin 2, ∑ j : Fin 2, w i * (Z i j).im * w j := by
  obtain ⟨hsym, hpos⟩ := hZ
  let a := (Z 0 0).im
  let b := (Z 0 1).im
  let d := (Z 1 1).im
  have hsym_im : (Z 1 0).im = b := by
    have := congrArg Complex.im (congrFun (congrFun hsym 0) 1)
    exact this
  have ha : 0 < a := by
    have := hpos ![1, 0] (fun h => one_ne_zero (congrFun h 0))
    simpa [Fin.sum_univ_two, a] using this
  have hd : 0 < d := by
    have := hpos ![0, 1] (fun h => one_ne_zero (congrFun h 1))
    simpa [Fin.sum_univ_two, d] using this
  have hdet : 0 < a * d - b ^ 2 := by
    have hne : (![-b, a] : Fin 2 → ℝ) ≠ 0 := fun h => ha.ne' (congrFun h 1)
    have hval := hpos ![-b, a] hne
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsym_im] at hval
    change 0 < -b * a * -b + -b * b * a + (a * b * -b + a * d * a) at hval
    have hfac : a * (a * d - b ^ 2) = -b * a * -b + -b * b * a + (a * b * -b + a * d * a) := by
      ring
    rw [← hfac] at hval
    exact pos_of_mul_pos_right hval ha.le
  let c : ℝ := (a * d - b ^ 2) / (a + d)
  have hc_pos : 0 < c := div_pos hdet (add_pos ha hd)
  refine ⟨c, hc_pos, fun w => ?_⟩
  simp only [Fin.sum_univ_two, hsym_im]
  change c * (w 0 ^ 2 + w 1 ^ 2) ≤
    w 0 * a * w 0 + w 0 * b * w 1 + (w 1 * b * w 0 + w 1 * d * w 1)
  have hac : 0 < a - c := by
    dsimp only [c]
    have h1 : a - (a * d - b ^ 2) / (a + d) = (a ^ 2 + b ^ 2) / (a + d) := by
      field_simp [(add_pos ha hd).ne']
      ring
    rw [h1]
    exact div_pos (add_pos_of_pos_of_nonneg (pow_pos ha _) (sq_nonneg _)) (add_pos ha hd)
  have hdisc : (a - c) * (d - c) - b ^ 2 = c ^ 2 := by
    dsimp only [c]
    field_simp [(add_pos ha hd).ne']
    ring
  have hsq : 0 ≤ ((a - c) * w 0 + b * w 1) ^ 2 + c ^ 2 * w 1 ^ 2 := by positivity
  have hid : (a - c) * (w 0 * a * w 0 + w 0 * b * w 1 + (w 1 * b * w 0 + w 1 * d * w 1) -
      c * (w 0 ^ 2 + w 1 ^ 2)) =
      ((a - c) * w 0 + b * w 1) ^ 2 + ((a - c) * (d - c) - b ^ 2) * w 1 ^ 2 := by ring
  rw [hdisc] at hid
  rw [← hid] at hsq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsq hac)

/-! ### 2. Summability & Non-Vanishing at `i • I₂` -/

theorem summable_exp_neg_int_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℤ => Real.exp (-α * (k : ℝ) ^ 2)) := by
  let r : ℝ := Real.exp (-α)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hgeom : Summable (fun k : ℤ => r ^ k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · simpa using summable_geometric_of_lt_one hr0 hr1
    · have h1 : (fun n : ℕ => r ^ (-(n : ℤ)).natAbs) = fun n : ℕ => r ^ n := by
        funext n; simp
      rw [h1]
      exact summable_geometric_of_lt_one hr0 hr1
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hgeom
  have hle : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [hk]
    have hnat : k.natAbs ≤ k.natAbs ^ 2 := by
      rw [sq]; exact Nat.le_mul_self k.natAbs
    exact_mod_cast hnat
  calc Real.exp (-α * (k : ℝ) ^ 2)
      ≤ Real.exp (-α * (k.natAbs : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hα.le))
    _ = r ^ k.natAbs := by
        rw [← Real.exp_nat_mul]
        congr 1; ring

theorem summable_exp_neg_intNormSq {α : ℝ} (hα : 0 < α) :
    Summable (fun n : Fin 2 → ℤ => Real.exp (-α * intNormSq n)) := by
  have h1 := summable_exp_neg_int_sq hα
  have hprod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-α * (p.1 : ℝ) ^ 2) * Real.exp (-α * (p.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have heq : (fun n : Fin 2 → ℤ => Real.exp (-α * intNormSq n)) =
      (fun p : ℤ × ℤ => Real.exp (-α * (p.1 : ℝ) ^ 2) * Real.exp (-α * (p.2 : ℝ) ^ 2)) ∘
        (finTwoArrowEquiv ℤ) := by
    funext n
    change Real.exp (-α * intNormSq n) =
      Real.exp (-α * (n 0 : ℝ)^2) * Real.exp (-α * (n 1 : ℝ)^2)
    rw [← Real.exp_add,intNormSq]
    congr 1; ring
  rw [heq]
  exact hprod.comp_injective (finTwoArrowEquiv ℤ).injective

theorem siegelTheta_summable_norm {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    Summable (fun n : Fin 2 → ℤ => ‖siegelThetaTerm Z n‖) := by
  obtain ⟨c, hc, hlow⟩ := siegelHalf_eigen_lower hZ
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_exp_neg_intNormSq (mul_pos Real.pi_pos hc))
  rw [norm_siegelThetaTerm]
  apply Real.exp_le_exp.mpr
  have hbound := hlow (fun i => (n i : ℝ))
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← neg_mul,mul_assoc (-Real.pi)]
  exact mul_le_mul_of_nonpos_left hbound (neg_nonpos.mpr hpi.le)

theorem siegelTheta_summable {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    Summable (fun n : Fin 2 → ℤ => siegelThetaTerm Z n) :=
  (siegelTheta_summable_norm hZ).of_norm

/-- `i • I₂` lies in `SiegelHalf`. -/
theorem I_smul_one_mem_siegelHalf : (Complex.I • (1 : Plane)) ∈ SiegelHalf := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun w hw => ?_⟩
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, w i * ((Complex.I • (1 : Plane)) i j).im * w j) =
      w 0 ^ 2 + w 1 ^ 2 := by
    simp [Fin.sum_univ_two, Matrix.one_apply]
    ring
  rw [hsum]
  by_contra hle
  push Not at hle
  have h0 : w 0 = 0 := by
    by_contra ne
    exact hle.not_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ne) (sq_nonneg _))
  have h1 : w 1 = 0 := by
    by_contra ne
    exact hle.not_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ne))
  apply hw
  funext i; fin_cases i <;> assumption

/-- Explicit non-vanishing: `(siegelTheta (i • I₂)).re ≥ 1`. -/
theorem siegelTheta_I_re_ge_one : 1 ≤ (siegelTheta (Complex.I • (1 : Plane))).re := by
  have hterm (n : Fin 2 → ℤ) :
      siegelThetaTerm (Complex.I • (1 : Plane)) n =
        ((Real.exp (-Real.pi * intNormSq n) : ℝ) : ℂ) := by
    unfold siegelThetaTerm quadForm intNormSq
    rw [Complex.ofReal_exp]
    congr 1
    simp [Fin.sum_univ_two, Matrix.one_apply]
    calc (Real.pi : ℂ) * Complex.I *
          ((n 0 : ℂ) * Complex.I * (n 0 : ℂ) + (n 1 : ℂ) * Complex.I * (n 1 : ℂ))
        = (Real.pi : ℂ) * (Complex.I * Complex.I) * ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2) := by ring
      _ = -((Real.pi : ℂ) * ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2)) := by rw [Complex.I_mul_I]; ring
  have hsum : Summable (fun n : Fin 2 → ℤ => Real.exp (-Real.pi * intNormSq n)) :=
    summable_exp_neg_intNormSq Real.pi_pos
  have heq : siegelTheta (Complex.I • (1 : Plane)) =
      ((∑' n : Fin 2 → ℤ, Real.exp (-Real.pi * intNormSq n) : ℝ) : ℂ) := by
    unfold siegelTheta
    simp_rw [hterm]
    rw [Complex.ofReal_tsum]
  rw [heq, Complex.ofReal_re]
  have h0 : Real.exp (-Real.pi * intNormSq (0 : Fin 2 → ℤ)) = 1 := by
    simp [intNormSq]
  rw [← h0]
  exact hsum.le_tsum (0 : Fin 2 → ℤ) (fun _ _ => (Real.exp_pos _).le)

theorem siegelTheta_I_ne_zero : siegelTheta (Complex.I • (1 : Plane)) ≠ 0 := by
  intro h0
  have h := siegelTheta_I_re_ge_one
  rw [h0, Complex.zero_re] at h
  exact one_pos.not_ge h

theorem siegelTheta4_I_ne_zero : siegelTheta4 (Complex.I • (1 : Plane)) ≠ 0 :=
  pow_ne_zero 4 siegelTheta_I_ne_zero

/-! Translations, changes of basis and diagonal factorization -/

/-- Exact invariance of `siegelTheta` under translation by any symmetric integer matrix `B`
with even diagonal entries (`2 ∣ B 0 0` and `2 ∣ B 1 1`). -/
theorem siegelTheta_add_evenSymm (Z : Plane) (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : Bᵀ = B) (heven : ∀ i : Fin 2, Even (B i i)) :
    siegelTheta (Z + B.map (Int.castRingHom ℂ)) = siegelTheta Z := by
  unfold siegelTheta
  refine tsum_congr fun n => ?_
  unfold siegelThetaTerm
  rw [quadForm_add, mul_add, Complex.exp_add]
  suffices Complex.exp ((Real.pi : ℂ) * Complex.I * quadForm (B.map (Int.castRingHom ℂ)) n) = 1 by
    rw [this, mul_one]
  have hB10 : B 1 0 = B 0 1 := congrFun (congrFun hsym 0) 1
  obtain ⟨k0, hk0⟩ := heven 0
  obtain ⟨k1, hk1⟩ := heven 1
  let m : ℤ := k0 * n 0 ^ 2 + B 0 1 * n 0 * n 1 + k1 * n 1 ^ 2
  have hquad : quadForm (B.map (Int.castRingHom ℂ)) n = (2 * m : ℤ) := by
    simp only [quadForm, Fin.sum_univ_two, Matrix.map_apply, eq_intCast, hB10, hk0, hk1, m]
    push_cast
    ring
  rw [hquad]
  have hexp_eq : (Real.pi : ℂ) * Complex.I * ((2 * m : ℤ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp_eq]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- Exact invariance of `siegelTheta` under `Z ↦ U * Z * Uᵀ` for any unimodular `U ∈ GL₂(ℤ)`. -/
theorem siegelTheta_levi (Z : Plane) (U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    siegelTheta (U.val.map (Int.castRingHom ℂ) * Z * (U.val.map (Int.castRingHom ℂ))ᵀ) =
      siegelTheta Z := by
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun n => U.valᵀ *ᵥ n
      invFun := fun n => (U⁻¹).valᵀ *ᵥ n
      left_inv := fun n => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
          Matrix.one_mulVec]
      right_inv := fun n => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
          Matrix.one_mulVec] }
  unfold siegelTheta
  rw [← e.tsum_eq (fun m => siegelThetaTerm Z m)]
  refine tsum_congr fun n => ?_
  unfold siegelThetaTerm
  congr 2
  simp only [quadForm, e, Equiv.coe_fn_mk, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, eq_intCast, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  push_cast
  ring

/-- On diagonal matrices `diag(τ₁, τ₂)`, `siegelTheta` factors as `jacobiTheta τ₁ * jacobiTheta τ₂`! -/
theorem siegelTheta_diag (τ₁ τ₂ : ℂ) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    siegelTheta (Matrix.diagonal ![τ₁, τ₂]) = jacobiTheta τ₁ * jacobiTheta τ₂ := by
  have h1 : Summable (fun k : ℤ => Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ₁)) := by
    have h := hasSum_jacobiTheta₂_term 0 h₁
    simpa [jacobiTheta₂_term] using h.summable
  have h2 : Summable (fun k : ℤ => Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ₂)) := by
    have h := hasSum_jacobiTheta₂_term 0 h₂
    simpa [jacobiTheta₂_term] using h.summable
  have hnorm1 : Summable (fun k : ℤ => ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ₁)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_exp_mul_sq_le h₁ k) ?_
    have hr0 : 0 ≤ Real.exp (-Real.pi * τ₁.im) := (Real.exp_pos _).le
    have hr1 : Real.exp (-Real.pi * τ₁.im) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) h₁)
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one hr0 hr1,
      by simpa using summable_geometric_of_lt_one hr0 hr1⟩
  have hnorm2 : Summable (fun k : ℤ => ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ₂)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_exp_mul_sq_le h₂ k) ?_
    have hr0 : 0 ≤ Real.exp (-Real.pi * τ₂.im) := (Real.exp_pos _).le
    have hr1 : Real.exp (-Real.pi * τ₂.im) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) h₂)
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one hr0 hr1,
      by simpa using summable_geometric_of_lt_one hr0 hr1⟩
  have hterm (n : Fin 2 → ℤ) :
      siegelThetaTerm (Matrix.diagonal ![τ₁, τ₂]) n =
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n 0 : ℂ) ^ 2 * τ₁) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n 1 : ℂ) ^ 2 * τ₂) := by
    unfold siegelThetaTerm quadForm
    rw [← Complex.exp_add]
    congr 1
    simp [Fin.sum_univ_two, Matrix.diagonal]
    ring
  unfold siegelTheta jacobiTheta
  simp_rw [hterm]
  refine ((finTwoArrowEquiv ℤ).tsum_eq
    (fun p : ℤ × ℤ => Complex.exp ((Real.pi : ℂ) * Complex.I * (p.1 : ℂ) ^ 2 * τ₁) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (p.2 : ℂ) ^ 2 * τ₂))).trans ?_
  exact (tsum_mul_tsum_of_summable_norm hnorm1 hnorm2).symm

#print axioms siegelHalf_eigen_lower
#print axioms siegelTheta_summable
#print axioms siegelTheta_I_re_ge_one
#print axioms siegelTheta4_I_ne_zero
#print axioms siegelTheta_add_evenSymm
#print axioms siegelTheta_levi
#print axioms siegelTheta_diag

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
