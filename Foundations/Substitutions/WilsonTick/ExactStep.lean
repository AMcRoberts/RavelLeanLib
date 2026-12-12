import Mathlib

/-! A reversible step with no random numbers that keeps a Gibbs law exactly.

Start from any measure-preserving map that undoes itself, and any energy. Add one number `h ≥ 0`.
The step moves the state when the energy change can be paid out of `h`, and otherwise leaves it alone.
The step undoes itself and keeps the law with density `exp (-(energy + h))` exactly. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set

variable {Z : Type*} [MeasurableSpace Z]

/-- Move and settle the energy change in the extra number. -/
def exchange (i : Z → Z) (H : Z → ℝ) (p : Z × ℝ) : Z × ℝ := (i p.1,H p.1 - H (i p.1) + p.2)

/-- Both the old and the new extra number are allowed. -/
def allowed (i : Z → Z) (H : Z → ℝ) : Set (Z × ℝ) := {p | 0 ≤ p.2 ∧ 0 ≤ (exchange i H p).2}

open Classical in
/-- The step. -/
noncomputable def exactStep (i : Z → Z) (H : Z → ℝ) (p : Z × ℝ) : Z × ℝ :=
  if p ∈ allowed i H then exchange i H p else p

variable {i : Z → Z} {H : Z → ℝ}

theorem exchange_twice (inv : ∀ z, i (i z) = z) (p : Z × ℝ) : exchange i H (exchange i H p) = p := by
  refine Prod.ext (inv p.1) ?_
  simp only [exchange,inv]
  ring

theorem allowed_exchange (inv : ∀ z, i (i z) = z) (p : Z × ℝ) : exchange i H p ∈ allowed i H ↔ p ∈ allowed i H := by
  simp only [allowed,mem_setOf_eq,exchange_twice inv]
  exact and_comm

/-- The step undoes itself. -/
theorem exactStep_twice (inv : ∀ z, i (i z) = z) (p : Z × ℝ) : exactStep i H (exactStep i H p) = p := by
  by_cases h : p ∈ allowed i H
  · have h' := (allowed_exchange inv p).mpr h
    rw [exactStep,exactStep,if_pos h,if_pos h',exchange_twice inv]
  · rw [exactStep,exactStep,if_neg h,if_neg h]

variable {μ : Measure Z} [SFinite μ]

theorem exchange_measurable (hi : Measurable i) (hH : Measurable H) : Measurable (exchange i H) :=
  (hi.comp measurable_fst).prodMk (((hH.comp measurable_fst).sub (hH.comp (hi.comp measurable_fst))).add measurable_snd)

theorem allowed_measurable (hi : Measurable i) (hH : Measurable H) : MeasurableSet (allowed i H) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_const (measurable_snd.comp (exchange_measurable hi hH)))

theorem exactStep_measurable (hi : Measurable i) (hH : Measurable H) : Measurable (exactStep i H) :=
  Measurable.ite (allowed_measurable hi hH) (exchange_measurable hi hH) measurable_id

theorem exchange_preserving (pres : MeasurePreserving i μ μ) (hH : Measurable H) :
    MeasurePreserving (exchange i H) (μ.prod volume) (μ.prod volume) := by
  refine pres.skew_product (g := fun z h => H z - H (i z) + h) ?_ ?_
  · exact ((hH.comp measurable_fst).sub (hH.comp (pres.measurable.comp measurable_fst))).add measurable_snd
  · exact Filter.Eventually.of_forall fun z => (measurePreserving_add_left volume (H z - H (i z))).map_eq

/-- The step keeps the flat measure. -/
theorem exactStep_flat (inv : ∀ z, i (i z) = z) (pres : MeasurePreserving i μ μ) (hH : Measurable H) :
    MeasurePreserving (exactStep i H) (μ.prod volume) (μ.prod volume) := by
  have m := exactStep_measurable pres.measurable hH
  refine ⟨m,Measure.ext fun s hs => ?_⟩
  have A := allowed_measurable pres.measurable hH
  rw [Measure.map_apply m hs]
  have e : exactStep i H ⁻¹' s = exchange i H ⁻¹' (s ∩ allowed i H) ∪ (s \ allowed i H) := by
    ext p
    simp only [mem_preimage,mem_union,mem_inter_iff,mem_diff,allowed_exchange inv]
    by_cases h : p ∈ allowed i H
    · simp [exactStep,h]
    · simp [exactStep,h]
  have dis : Disjoint (exchange i H ⁻¹' (s ∩ allowed i H)) (s \ allowed i H) := by
    rw [Set.disjoint_left]
    rintro p ⟨_,h⟩ ⟨_,h'⟩
    exact h' ((allowed_exchange inv p).mp h)
  rw [e,measure_union dis (hs.diff A),(exchange_preserving pres hH).measure_preimage (hs.inter A).nullMeasurableSet,
    measure_inter_add_diff s A]

open Classical in
/-- The weight of a state with its extra number. -/
noncomputable def weight (H : Z → ℝ) (p : Z × ℝ) : ENNReal := if 0 ≤ p.2 then ENNReal.ofReal (Real.exp (-(H p.1 + p.2))) else 0

theorem weight_measurable (hH : Measurable H) : Measurable (weight H) :=
  Measurable.ite (measurableSet_le measurable_const measurable_snd)
    ((((hH.comp measurable_fst).add measurable_snd).neg.exp).ennreal_ofReal) measurable_const

theorem weight_step (p : Z × ℝ) : weight H (exactStep i H p) = weight H p := by
  by_cases h : p ∈ allowed i H
  · rw [exactStep,if_pos h,weight,weight,if_pos h.1,if_pos h.2]
    congr 3
    simp only [exchange]
    ring
  · rw [exactStep,if_neg h]

/-- The law of the state with its extra number. -/
noncomputable def extendedLaw (μ : Measure Z) (H : Z → ℝ) : Measure (Z × ℝ) := (μ.prod volume).withDensity (weight H)

/-- The step keeps the law exactly. -/
theorem exactStep_law (inv : ∀ z, i (i z) = z) (pres : MeasurePreserving i μ μ) (hH : Measurable H) :
    MeasurePreserving (exactStep i H) (extendedLaw μ H) (extendedLaw μ H) := by
  have f := exactStep_flat (H := H) inv pres hH
  refine ⟨f.measurable,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply f.measurable hs,extendedLaw,withDensity_apply _ (f.measurable hs),withDensity_apply _ hs]
  have e : ∫⁻ p in exactStep i H ⁻¹' s, weight H p ∂(μ.prod volume) =
      ∫⁻ p in exactStep i H ⁻¹' s, weight H (exactStep i H p) ∂(μ.prod volume) := by simp only [weight_step]
  rw [e]
  exact f.setLIntegral_comp_preimage hs (weight_measurable hH)

/-- Forgetting the extra number leaves the Gibbs law. -/
theorem extendedLaw_fst (hH : Measurable H) :
    (extendedLaw μ H).map Prod.fst = μ.withDensity fun z => ENNReal.ofReal (Real.exp (-H z)) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_fst hs,extendedLaw,withDensity_apply _ (measurable_fst hs),withDensity_apply _ hs]
  have r : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext; simp
  rw [r,← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ (weight_measurable hH).aemeasurable]
  refine lintegral_congr fun z => ?_
  have e : ∀ h : ℝ, weight H (z,h) = ENNReal.ofReal (Real.exp (-H z)) * (Ici (0:ℝ)).indicator (fun h => ENNReal.ofReal (Real.exp (-h))) h := by
    intro h
    by_cases p : 0 ≤ h
    · rw [weight,if_pos p,indicator_of_mem (mem_Ici.mpr p),← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 2
      ring
    · rw [weight,if_neg p,indicator_of_notMem (fun q => p (mem_Ici.mp q)),mul_zero]
  simp only [e]
  rw [lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_Ici),lintegral_indicator measurableSet_Ici,
    setLIntegral_congr Ioi_ae_eq_Ici.symm,← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_exp_neg_Ioi_zero,ENNReal.ofReal_one,mul_one]
  · exact integrableOn_exp_neg_Ioi 0
  · exact Filter.Eventually.of_forall fun h => (Real.exp_pos _).le

end Foundations.Substitutions.WilsonTick
