import Mathlib

/-! Doeblin contraction for a kernel bounded between `δ > 0` and `1` on a probability space.

`step k g x = (∫ k x y * g y) / (∫ k x y)` is the row-normalized kernel operator. If the values of
`g` lie in an interval of length `D`, the values of `step k g` lie in an interval of length
`(1 - δ) * D`; after `j` steps the length is `(1 - δ) ^ j * D`. No spectral input is used. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory

noncomputable section

set_option linter.unusedSectionVars false

variable {X : Type*} [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Row-normalized kernel operator. -/
def step (k : X → X → ℝ) (g : X → ℝ) (x : X) : ℝ := (∫ y, k x y * g y ∂μ) / ∫ y, k x y ∂μ

/-- The kernel is jointly measurable and takes values in `[δ, 1]` with `δ > 0`. -/
structure Bounds (k : X → X → ℝ) (δ : ℝ) : Prop where
  meas : StronglyMeasurable (Function.uncurry k)
  pos : 0 < δ
  low : ∀ x y, δ ≤ k x y
  high : ∀ x y, k x y ≤ 1

variable {μ} {k : X → X → ℝ} {δ : ℝ}

lemma Bounds.row_meas (hk : Bounds k δ) (x : X) : StronglyMeasurable (k x) :=
  hk.meas.comp_measurable measurable_prodMk_left

lemma Bounds.row_int (hk : Bounds k δ) (x : X) : Integrable (k x) μ :=
  Integrable.of_bound (hk.row_meas x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hk.low x y, hk.pos], hk.high x y⟩)

lemma Bounds.mass_low (hk : Bounds k δ) (x : X) : δ ≤ ∫ y, k x y ∂μ := by
  have h := integral_mono (integrable_const (μ := μ) δ) (hk.row_int x) (hk.low x)
  simpa using h

lemma Bounds.mass_high (hk : Bounds k δ) (x : X) : ∫ y, k x y ∂μ ≤ 1 := by
  have h := integral_mono (hk.row_int x) (integrable_const (μ := μ) (1 : ℝ)) (hk.high x)
  simpa using h

lemma Bounds.mass_pos (hk : Bounds k δ) (x : X) : 0 < ∫ y, k x y ∂μ :=
  lt_of_lt_of_le hk.pos (hk.mass_low x)

lemma Bounds.prod_int (hk : Bounds k δ) (x : X) {h : X → ℝ} (hm : Measurable h) {B : ℝ}
    (hb : ∀ y, |h y| ≤ B) : Integrable (fun y => k x y * h y) μ := by
  refine Integrable.of_bound ((hk.row_meas x).mul hm.stronglyMeasurable).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |k x y| ≤ 1 := abs_le.mpr ⟨by linarith [hk.low x y, hk.pos], hk.high x y⟩
  calc |k x y| * |h y| ≤ 1 * B := mul_le_mul h1 (hb y) (abs_nonneg _) zero_le_one
    _ = B := one_mul B

/-- The normalized row, with `δ` taken off, integrates `h ≥ 0` to a value in `[0, (1-δ) D]`. -/
lemma Bounds.excess (hk : Bounds k δ) (x : X) {h : X → ℝ} (hm : Measurable h) {D : ℝ}
    (h0 : ∀ y, 0 ≤ h y) (hD : ∀ y, h y ≤ D) :
    0 ≤ ∫ y, (k x y / ∫ z, k x z ∂μ - δ) * h y ∂μ ∧
      ∫ y, (k x y / ∫ z, k x z ∂μ - δ) * h y ∂μ ≤ (1 - δ) * D := by
  set H := ∫ z, k x z ∂μ
  have hH := hk.mass_pos (μ := μ) x
  have hH1 := hk.mass_high (μ := μ) x
  have hp (y : X) : 0 ≤ k x y / H - δ := by
    rw [sub_nonneg, le_div_iff₀ hH]
    calc δ * H ≤ δ * 1 := mul_le_mul_of_nonneg_left hH1 hk.pos.le
      _ = δ := mul_one δ
      _ ≤ k x y := hk.low x y
  have hb : ∀ y, |h y| ≤ D := fun y => by rw [abs_of_nonneg (h0 y)]; exact hD y
  have hD0 : 0 ≤ D := le_trans (h0 (Classical.arbitrary X)) (hD _)
  have i1 : Integrable (fun y => k x y * h y) μ := hk.prod_int x hm hb
  have hint : Integrable (fun y => (k x y / H - δ) * h y) μ := by
    have : (fun y => (k x y / H - δ) * h y) = fun y => (k x y * h y) / H - δ * h y := by
      funext y; ring
    rw [this]
    exact (i1.div_const H).sub ((Integrable.of_bound hm.aestronglyMeasurable D
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)).const_mul δ)
  refine ⟨integral_nonneg fun y => mul_nonneg (hp y) (h0 y), ?_⟩
  have hup : ∫ y, (k x y / H - δ) * h y ∂μ ≤ ∫ y, (k x y / H - δ) * D ∂μ :=
    integral_mono hint (((hk.row_int x).div_const H).sub (integrable_const δ) |>.mul_const D)
      fun y => mul_le_mul_of_nonneg_left (hD y) (hp y)
  have hval : ∫ y, (k x y / H - δ) * D ∂μ = (1 - δ) * D := by
    rw [integral_mul_const, integral_sub ((hk.row_int x).div_const H) (integrable_const δ),
      integral_div, integral_const]
    simp only [probReal_univ, one_smul]
    rw [div_self hH.ne']
  linarith

/-- `step` written as the lower value `c` plus the excess integral. -/
lemma Bounds.step_eq (hk : Bounds k δ) (x : X) {g : X → ℝ} (hm : Measurable g) {c D : ℝ}
    (hlo : ∀ y, c ≤ g y) (hhi : ∀ y, g y ≤ c + D) :
    step μ k g x = c + δ * ∫ y, (g y - c) ∂μ +
      ∫ y, (k x y / ∫ z, k x z ∂μ - δ) * (g y - c) ∂μ := by
  set H := ∫ z, k x z ∂μ with hHdef
  have hH := hk.mass_pos (μ := μ) x
  have hb : ∀ y, |g y - c| ≤ D := fun y => by
    rw [abs_of_nonneg (by linarith [hlo y])]; linarith [hhi y]
  have hm' : Measurable fun y => g y - c := hm.sub_const c
  have hgb : ∀ y, |g y| ≤ |c| + D := fun y => by
    have := hb y
    calc |g y| = |(g y - c) + c| := by ring_nf
      _ ≤ |g y - c| + |c| := abs_add_le _ _
      _ ≤ |c| + D := by linarith
  have ig : Integrable (fun y => g y - c) μ := Integrable.of_bound hm'.aestronglyMeasurable D
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have i1 : Integrable (fun y => k x y * g y) μ := hk.prod_int x hm hgb
  have i2 : Integrable (fun y => k x y * (g y - c)) μ := hk.prod_int x hm' hb
  have hsplit : ∫ y, (k x y / H - δ) * (g y - c) ∂μ =
      (∫ y, k x y * (g y - c) ∂μ) / H - δ * ∫ y, (g y - c) ∂μ := by
    have : (fun y => (k x y / H - δ) * (g y - c)) =
        fun y => (k x y * (g y - c)) / H - δ * (g y - c) := by funext y; ring
    rw [this, integral_sub (i2.div_const H) (ig.const_mul δ), integral_div, integral_const_mul]
  have hnum : ∫ y, k x y * (g y - c) ∂μ = (∫ y, k x y * g y ∂μ) - c * H := by
    have : (fun y => k x y * (g y - c)) = fun y => k x y * g y - c * k x y := by funext y; ring
    rw [this, integral_sub i1 ((hk.row_int x).const_mul c), integral_const_mul]
  rw [hsplit, hnum, step, <- hHdef]
  have hH' : H ≠ 0 := hH.ne'
  field_simp
  ring

/-- One Doeblin step: the values of `step g` at two points differ by at most `(1-δ) D`. -/
theorem Bounds.pair (hk : Bounds k δ) {g : X → ℝ} (hm : Measurable g) {c D : ℝ}
    (hlo : ∀ y, c ≤ g y) (hhi : ∀ y, g y ≤ c + D) (x x' : X) :
    step μ k g x - step μ k g x' ≤ (1 - δ) * D := by
  have hm' : Measurable fun y => g y - c := hm.sub_const c
  have h0 : ∀ y, 0 ≤ g y - c := fun y => by linarith [hlo y]
  have hD : ∀ y, g y - c ≤ D := fun y => by linarith [hhi y]
  rw [hk.step_eq x hm hlo hhi, hk.step_eq x' hm hlo hhi]
  have e1 := hk.excess (μ := μ) x hm' h0 hD
  have e2 := hk.excess (μ := μ) x' hm' h0 hD
  linarith [e1.2, e2.1]

/-- `step g` stays in the same interval as `g`. -/
theorem Bounds.stays (hk : Bounds k δ) {g : X → ℝ} (hm : Measurable g) {c D : ℝ}
    (hlo : ∀ y, c ≤ g y) (hhi : ∀ y, g y ≤ c + D) (x : X) :
    c ≤ step μ k g x ∧ step μ k g x ≤ c + D := by
  have hm' : Measurable fun y => g y - c := hm.sub_const c
  have h0 : ∀ y, 0 ≤ g y - c := fun y => by linarith [hlo y]
  have hD : ∀ y, g y - c ≤ D := fun y => by linarith [hhi y]
  have hD0 : 0 ≤ D := by linarith [h0 (Classical.arbitrary X), hD (Classical.arbitrary X)]
  have e := hk.excess (μ := μ) x hm' h0 hD
  have hi0 : 0 ≤ ∫ y, (g y - c) ∂μ := integral_nonneg h0
  have hiD : ∫ y, (g y - c) ∂μ ≤ D := by
    have := integral_mono (Integrable.of_bound hm'.aestronglyMeasurable D
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact hD y)) (integrable_const (μ := μ) D) hD
    simpa using this
  rw [hk.step_eq x hm hlo hhi]
  have hδ1 : δ ≤ 1 := le_trans (hk.low (Classical.arbitrary X) (Classical.arbitrary X))
    (hk.high _ _)
  constructor
  · nlinarith [hk.pos]
  · nlinarith [hk.pos]

theorem Bounds.step_meas (hk : Bounds k δ) {g : X → ℝ} (hm : Measurable g) :
    Measurable (step μ k g) := by
  have hn : StronglyMeasurable fun x => ∫ y, k x y * g y ∂μ :=
    (hk.meas.mul (hm.comp measurable_snd).stronglyMeasurable).integral_prod_right'
  have hd : StronglyMeasurable fun x => ∫ y, k x y ∂μ := hk.meas.integral_prod_right'
  exact hn.measurable.div hd.measurable

/-- Doeblin contraction after `j` steps. -/
theorem Bounds.contract (hk : Bounds k δ) (j : ℕ) :
    ∀ (g : X → ℝ), Measurable g → ∀ c D, (∀ y, c ≤ g y) → (∀ y, g y ≤ c + D) →
      ∀ x x', (step μ k)^[j] g x - (step μ k)^[j] g x' ≤ (1 - δ) ^ j * D := by
  induction j with
  | zero =>
    intro g _ c D hlo hhi x x'
    simp only [Function.iterate_zero, id, pow_zero, one_mul]
    linarith [hhi x, hlo x']
  | succ j ih =>
    intro g hm c D hlo hhi x x'
    simp only [Function.iterate_succ_apply]
    set f := step μ k g
    have hbdd : BddBelow (Set.range f) :=
      ⟨c, by rintro _ ⟨y, rfl⟩; exact (hk.stays hm hlo hhi y).1⟩
    have hlo' : ∀ y, (⨅ z, f z) ≤ f y := fun y => ciInf_le hbdd y
    have hhi' : ∀ y, f y ≤ (⨅ z, f z) + (1 - δ) * D := fun y => by
      have : f y - (1 - δ) * D ≤ ⨅ z, f z :=
        le_ciInf fun z => by linarith [hk.pair (μ := μ) hm hlo hhi y z]
      linarith
    have := ih f (hk.step_meas hm) _ _ hlo' hhi' x x'
    rw [pow_succ]
    linarith

end

end Foundations.Substitutions.WilsonTick.Doeblin
