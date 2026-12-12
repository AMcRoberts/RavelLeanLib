import Foundations.Substitutions.WilsonTick.Vacuum

/-! Dirichlet form of the vacuum-normalized transfer.

For a symmetric kernel `k` with top eigenfunction `h` (eigenvalue `l`) and bounded `f`:

`l ∫ h² f² - ∫ (f h) · op (f h) = ½ ∫∫ (f x - f y)² h x k x y h y`  (`Ground.dirichlet`).

The left side is `l (∫ h²) · (⟨f, f⟩_π - ⟨f, P f⟩_π)` with `π = h² μ / ∫ h²`. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter

noncomputable section

set_option linter.unusedSectionVars false

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
  {k : X → X → ℝ} {δ : ℝ}

lemma Bounds.abs_le_one (hk : Bounds k δ) (x y : X) : |k x y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hk.low x y, hk.pos], hk.high x y⟩

lemma Bounds.op_bm (hk : Bounds k δ) {f : X → ℝ} (hf : BM f) : BM (op μ k f) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨hk.op_meas hf.1, C, fun x => ?_⟩
  have hb : ∀ y, ‖k x y * f y‖ ≤ C := fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    calc |k x y| * |f y| ≤ 1 * C := mul_le_mul (hk.abs_le_one x y) (hC y) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hb)
  simpa [op, Real.norm_eq_abs] using this

/-- Symmetry of the kernel operator in the pairing `∫ g · op φ`. -/
theorem Bounds.op_symm_pair (hk : Bounds k δ) (hsym : ∀ x y, k x y = k y x) {g φ : X → ℝ}
    (hg : BM g) (hφ : BM φ) : ∫ x, g x * op μ k φ x ∂μ = ∫ x, φ x * op μ k g x ∂μ := by
  obtain ⟨Cg, hCg⟩ := hg.2
  obtain ⟨Cφ, hCφ⟩ := hφ.2
  set F : X → X → ℝ := fun x y => g x * (k x y * φ y)
  have e1 : ∀ x, g x * op μ k φ x = ∫ y, F x y ∂μ := fun x => by
    simp only [F, op]; rw [integral_const_mul]
  have hFm : Measurable (Function.uncurry F) :=
    (hg.1.comp measurable_fst).mul (hk.meas.measurable.mul (hφ.1.comp measurable_snd))
  have hFb : ∀ x y, |F x y| ≤ Cg * (1 * Cφ) := fun x y => by
    simp only [F, abs_mul]
    have h0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg x)
    exact mul_le_mul (hCg x) (mul_le_mul (hk.abs_le_one x y) (hCφ y) (abs_nonneg _) zero_le_one)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h0
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (bm_prod_int hFm hFb)
  have e2 : ∀ y, ∫ x, F x y ∂μ = φ y * op μ k g y := fun y => by
    simp only [F, op]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      show g x * (k x y * φ y) = φ y * (k y x * g x)
      rw [hsym x y]; ring)
  simp_rw [e1]
  rw [hswap]
  simp_rw [e2]

/-- Dirichlet form of the vacuum-normalized transfer. -/
theorem Ground.dirichlet (hk : Bounds k δ) {l : ℝ} {h : X → ℝ} (hG : Ground μ k l h)
    (hsym : ∀ x y, k x y = k y x) {f : X → ℝ} (hf : BM f) :
    l * ∫ x, h x ^ 2 * f x ^ 2 ∂μ - ∫ x, f x * h x * op μ k (fun y => f y * h y) x ∂μ =
      (1 / 2) * ∫ x, ∫ y, (f x - f y) ^ 2 * (h x * k x y * h y) ∂μ ∂μ := by
  have hfh : BM fun y => f y * h y := hf.mul hG.bm
  have hf2h : BM fun y => f y ^ 2 * h y := by
    have := (hf.mul hf).mul hG.bm
    simpa [sq] using this
  have inner : ∀ x, ∫ y, (f x - f y) ^ 2 * (h x * k x y * h y) ∂μ =
      f x ^ 2 * h x * op μ k h x - 2 * (f x * h x * op μ k (fun y => f y * h y) x) +
        h x * op μ k (fun y => f y ^ 2 * h y) x := by
    intro x
    have i1 : Integrable (fun y => k x y * h y) μ := ((hk.row_bm x).mul hG.bm).int
    have i2 : Integrable (fun y => k x y * (f y * h y)) μ := ((hk.row_bm x).mul hfh).int
    have i3 : Integrable (fun y => k x y * (f y ^ 2 * h y)) μ := ((hk.row_bm x).mul hf2h).int
    have : (fun y => (f x - f y) ^ 2 * (h x * k x y * h y)) = fun y =>
        (f x ^ 2 * h x) * (k x y * h y) - (2 * f x * h x) * (k x y * (f y * h y)) +
          h x * (k x y * (f y ^ 2 * h y)) := by funext y; ring
    have j1 : Integrable (fun y => (f x ^ 2 * h x) * (k x y * h y) -
        (2 * f x * h x) * (k x y * (f y * h y))) μ := (i1.const_mul _).sub (i2.const_mul _)
    rw [this, integral_add j1 (i3.const_mul _),
      integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
    simp only [op]; ring
  simp_rw [inner]
  have b1 : BM fun x => f x ^ 2 * h x * op μ k h x := (hf2h.mul (hk.op_bm hG.bm))
  have b2 : BM fun x => f x * h x * op μ k (fun y => f y * h y) x := (hfh.mul (hk.op_bm hfh))
  have b3 : BM fun x => h x * op μ k (fun y => f y ^ 2 * h y) x := hG.bm.mul (hk.op_bm hf2h)
  have j2 : Integrable (fun x => f x ^ 2 * h x * op μ k h x -
      2 * (f x * h x * op μ k (fun y => f y * h y) x)) μ := b1.int.sub (b2.int.const_mul 2)
  rw [integral_add j2 b3.int, integral_sub b1.int (b2.int.const_mul 2), integral_const_mul]
  have e1 : ∫ x, f x ^ 2 * h x * op μ k h x ∂μ = l * ∫ x, h x ^ 2 * f x ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      show f x ^ 2 * h x * op μ k h x = l * (h x ^ 2 * f x ^ 2)
      rw [hG.eigen x]; ring)
  have e3 : ∫ x, h x * op μ k (fun y => f y ^ 2 * h y) x ∂μ = l * ∫ x, h x ^ 2 * f x ^ 2 ∂μ := by
    rw [hk.op_symm_pair hsym hG.bm hf2h, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      show f x ^ 2 * h x * op μ k h x = l * (h x ^ 2 * f x ^ 2)
      rw [hG.eigen x]; ring)
  rw [e1, e3]
  ring

end

end Foundations.Substitutions.WilsonTick.Doeblin
