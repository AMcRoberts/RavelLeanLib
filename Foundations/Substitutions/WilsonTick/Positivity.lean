import Mathlib

/-! Reflection positivity on a product: shared variables, one half, and its mirror image.

If the weight is `h(s,a) h(s,b)` and `F` reads only `(s,a)`, then the pairing of `F` with its mirror
is the integral over `s` of a squared modulus. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] (σ : Measure S) (α : Measure A)
  [IsFiniteMeasure σ] [IsFiniteMeasure α]

/-- Swap the half and its mirror. -/
def mirror (z : S × A × A) : S × A × A := (z.1,z.2.2,z.2.1)

theorem mirror_preserving : MeasurePreserving mirror (σ.prod (α.prod α)) (σ.prod (α.prod α)) :=
  (MeasurePreserving.id σ).prod Measure.measurePreserving_swap

/-- The pairing of a function of one half with its mirror image is a squared modulus. -/
theorem pairing_square (f : S → A → ℂ) (h : S → A → ℝ) (mf : Measurable (Function.uncurry f)) (mh : Measurable (Function.uncurry h))
    (Cf Ch : ℝ) (bf : ∀ s a, ‖f s a‖ ≤ Cf) (bh : ∀ s a, |h s a| ≤ Ch) :
    ∫ z, (starRingEnd ℂ) (f z.1 z.2.2) * f z.1 z.2.1 * ((h z.1 z.2.1 * h z.1 z.2.2 : ℝ) : ℂ) ∂(σ.prod (α.prod α)) =
      ∫ s, ((‖∫ a, f s a * h s a ∂α‖^2 : ℝ) : ℂ) ∂σ := by
  let G : S → A → ℂ := fun s a => f s a * h s a
  have mG : Measurable (Function.uncurry G) := mf.mul (Complex.measurable_ofReal.comp mh)
  have bG : ∀ s a, ‖G s a‖ ≤ Cf * Ch := fun s a => by
    simp only [G,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (bf s a) (bh s a) (abs_nonneg _) ((norm_nonneg _).trans (bf s a))
  have e : ∀ z : S × A × A, (starRingEnd ℂ) (f z.1 z.2.2) * f z.1 z.2.1 * ((h z.1 z.2.1 * h z.1 z.2.2 : ℝ) : ℂ) =
      G z.1 z.2.1 * (starRingEnd ℂ) (G z.1 z.2.2) := by
    intro z
    simp only [G,map_mul,Complex.conj_ofReal]
    push_cast
    ring
  simp only [e]
  have int : Integrable (fun z : S × A × A => G z.1 z.2.1 * (starRingEnd ℂ) (G z.1 z.2.2)) (σ.prod (α.prod α)) := by
    refine Integrable.of_bound (C := (Cf*Ch)*(Cf*Ch)) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · have m1 : Measurable fun z : S × A × A => G z.1 z.2.1 := mG.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have m2 : Measurable fun z : S × A × A => G z.1 z.2.2 := mG.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact (m1.mul (Complex.continuous_conj.measurable.comp m2)).aestronglyMeasurable
    · rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (bG _ _) (bG _ _) (norm_nonneg _) ((norm_nonneg _).trans (bG z.1 z.2.1))
  rw [integral_prod _ int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [integral_prod_mul (fun a => G s a) (fun b => (starRingEnd ℂ) (G s b)),integral_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- So the pairing is a nonnegative real number. -/
theorem pairing_nonneg (f : S → A → ℂ) (h : S → A → ℝ) (mf : Measurable (Function.uncurry f)) (mh : Measurable (Function.uncurry h))
    (Cf Ch : ℝ) (bf : ∀ s a, ‖f s a‖ ≤ Cf) (bh : ∀ s a, |h s a| ≤ Ch) :
    ∃ r : ℝ, 0 ≤ r ∧ ∫ z, (starRingEnd ℂ) (f z.1 z.2.2) * f z.1 z.2.1 * ((h z.1 z.2.1 * h z.1 z.2.2 : ℝ) : ℂ) ∂(σ.prod (α.prod α)) = r := by
  rw [pairing_square σ α f h mf mh Cf Ch bf bh,integral_complex_ofReal]
  exact ⟨_,integral_nonneg fun s => sq_nonneg _,rfl⟩

end Foundations.Substitutions.WilsonTick
