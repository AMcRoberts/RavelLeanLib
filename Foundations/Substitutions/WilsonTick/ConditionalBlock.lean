import Foundations.Substitutions.WilsonTick.GaugeAlignment
import Foundations.Substitutions.WilsonTick.Energy

/-! The fixed-exterior energy tail and the signed comparison of closed strips. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Quaternion

noncomputable section

set_option autoImplicit false

/-- A fixed-exterior Gibbs tilt pays only for energy above the chosen minimum.
The reference measure in a Wilson block is Haar on the links left free. -/
theorem conditional_excess_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {V : Ω → ℝ} (mV : Measurable V) (hV : ∀ U, 0 ≤ V U)
    {β δ s : ℝ} (hβ : 0 < β)
    (hball : 0 < (μ {U | V U ≤ δ}).toReal) :
    (∫ U in {U | s ≤ V U}, Real.exp (-β * V U) ∂μ) /
      (∫ U, Real.exp (-β * V U) ∂μ) ≤
        Real.exp (-β * (s - δ)) / (μ {U | V U ≤ δ}).toReal := by
  let w : Ω → ℝ := fun U => Real.exp (-β * V U)
  have mw : Measurable w := (mV.const_mul (-β)).exp
  have pos (U : Ω) : 0 < w U := Real.exp_pos _
  have bnd (U : Ω) : |w U| ≤ 1 := by
    rw [abs_of_pos (pos U), ← Real.exp_zero]
    exact Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (hV U))
  have iw : Integrable w μ := Integrable.of_bound mw.aestronglyMeasurable 1
    (Filter.Eventually.of_forall bnd)
  have mb : MeasurableSet {U | V U ≤ δ} := measurableSet_le mV measurable_const
  have mt : MeasurableSet {U | s ≤ V U} := measurableSet_le measurable_const mV
  have lower : (μ {U | V U ≤ δ}).toReal * Real.exp (-β * δ) ≤ ∫ U, w U ∂μ := by
    calc
      _ = ∫ U in {U | V U ≤ δ}, Real.exp (-β * δ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ∫ U in {U | V U ≤ δ}, w U ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) iw.integrableOn mb
          (fun _ h => Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hβ.le)))
      _ ≤ _ := setIntegral_le_integral iw (Filter.Eventually.of_forall fun U => (pos U).le)
  have upper : (∫ U in {U | s ≤ V U}, w U ∂μ) ≤ Real.exp (-β * s) := by
    calc
      _ ≤ ∫ U in {U | s ≤ V U}, Real.exp (-β * s) ∂μ :=
        setIntegral_mono_on iw.integrableOn (integrableOn_const (measure_ne_top _ _)) mt
          (fun _ h => Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hβ.le)))
      _ ≤ ∫ _ : Ω, Real.exp (-β * s) ∂μ :=
        setIntegral_le_integral (integrable_const _) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ = _ := by simp
  have hlow : 0 < (μ {U | V U ≤ δ}).toReal * Real.exp (-β * δ) := by positivity
  change (∫ U in {U | s ≤ V U}, w U ∂μ) / (∫ U, w U ∂μ) ≤ _
  calc
    _ ≤ Real.exp (-β * s) / (∫ U, w U ∂μ) := div_le_div_of_nonneg_right upper (hlow.le.trans lower)
    _ ≤ Real.exp (-β * s) / ((μ {U | V U ≤ δ}).toReal * Real.exp (-β * δ)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hlow lower
    _ = _ := by
      rw [mul_comm ((μ {U | V U ≤ δ}).toReal) (Real.exp (-β * δ)), ← div_div, ← Real.exp_sub]
      congr 2
      ring

namespace SU2

/-- Swapping two adjacent coordinate steps in a path records exactly one
plaquette in the prefix frame. The common suffix disappears. -/
theorem strip_square (initial final a b c d : ℍ[ℝ]) (hs : ‖final‖ = 1) :
    (initial * (a * b) * final) * star (initial * (c * d) * final) =
      transport initial (a * b * star (c * d)) := by
  have h : final * star final = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hs]
    norm_num
  rw [star_mul, star_mul initial (c * d), transport]
  calc
    _ = initial * (a * b * (final * star final) * star (c * d)) * star initial := by
      noncomm_ring
    _ = _ := by rw [h, mul_one]

private lemma unit_prod (xs : List (ℍ[ℝ])) (h : ∀ x ∈ xs, ‖x‖ = 1) : ‖xs.prod‖ = 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.prod_cons, norm_mul, h x List.mem_cons_self,
        ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), one_mul]

/-- The discrepancy of two ordered fillings is bounded by their paired local
discrepancies. These can be plaquette holonomies transported to a common root. -/
theorem strip_product_gap (xs : List (ℍ[ℝ] × ℍ[ℝ]))
    (h : ∀ p ∈ xs, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1) :
    ‖(xs.map Prod.fst).prod - (xs.map Prod.snd).prod‖ ≤
      (xs.map fun p => ‖p.1 - p.2‖).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
      rcases p with ⟨a, b⟩
      have hb := (h (a, b) List.mem_cons_self).2
      have ht : ∀ q ∈ xs, ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 := fun q hq => h q (List.mem_cons_of_mem _ hq)
      set A := (xs.map Prod.fst).prod
      set B := (xs.map Prod.snd).prod
      have hA : ‖A‖ = 1 := unit_prod _ (by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (ht p hp).1)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have split : a * A - b * B = (a - b) * A + b * (A - B) := by
        simp only [sub_mul, mul_sub]; abel
      rw [split]
      calc
        _ ≤ ‖(a - b) * A‖ + ‖b * (A - B)‖ := norm_add_le _ _
        _ = ‖a - b‖ + ‖A - B‖ := by rw [norm_mul, norm_mul, hA, hb, mul_one, one_mul]
        _ ≤ _ := add_le_add le_rfl (ih ht)

end SU2

end

end Foundations.Substitutions.WilsonTick
