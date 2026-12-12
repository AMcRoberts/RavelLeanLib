import Mathlib

/-!
# Spectral measures of vectors for a self-adjoint contraction

Mathlib has continuous functional calculus and the Riesz–Markov–Kakutani theorem but no
projection-valued spectral measure. For a self-adjoint contraction `T` on a complex Hilbert space
and a vector `G`, the functional `f ↦ Re ⟪G, f(T) G⟫` on `C([-1,1])` is positive, so RMK gives a
measure `μ_G` on `[-1,1]` with

  `∫ x^n dμ_G = Re ⟪G, T^n G⟫`   for every `n`.

For the transfer operator of the reconstructed theory this is the Källén–Lehmann measure of `G`
in lattice units; the counting law of `RavelSpectralCount.stieltjes_log_law` is a statement about
it.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set CompactlySupported CompactlySupportedContinuousMap
open scoped InnerProductSpace

noncomputable section

/-- The interval `[-1, 1]`. -/
abbrev Sym1 := Icc (-1 : ℝ) 1

/-- Extend a function on `[-1,1]` to `ℝ` by clamping. -/
def extIcc (f : Sym1 → ℝ) : ℝ → ℝ := fun x => f (projIcc (-1) 1 (by norm_num) x)

theorem extIcc_continuous {f : Sym1 → ℝ} (hf : Continuous f) : Continuous (extIcc f) :=
  hf.comp continuous_projIcc

theorem extIcc_of_mem (f : Sym1 → ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    extIcc f x = f ⟨x, hx⟩ := by
  simp only [extIcc, projIcc_of_mem _ hx]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H)

theorem spectrum_Icc (hT1 : ‖T‖ ≤ 1) : ∀ x ∈ spectrum ℝ T, x ∈ Icc (-1 : ℝ) 1 := by
  intro x hx
  rcases subsingleton_or_nontrivial H with hs | hn
  · exfalso
    rw [spectrum.of_subsingleton] at hx
    exact hx
  · have := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at this
    exact abs_le.mp (this.trans hT1)

variable (hT : IsSelfAdjoint T) (hT1 : ‖T‖ ≤ 1) (G : H)

/-- The spectral functional of `G`. -/
def specFun (f : C_c(Sym1, ℝ)) : ℝ := RCLike.re ⟪G, cfc (extIcc f) T G⟫_ℂ

include hT in
theorem specFun_add (f g : C_c(Sym1, ℝ)) :
    specFun T G (f + g) = specFun T G f + specFun T G g := by
  unfold specFun
  have : extIcc ⇑(f + g) = fun x => extIcc f x + extIcc g x := rfl
  rw [this, cfc_add (a := T) (f := extIcc f) (g := extIcc g)
    (hf := (extIcc_continuous f.continuous).continuousOn)
    (hg := (extIcc_continuous g.continuous).continuousOn)]
  simp [inner_add_right]

include hT in
theorem specFun_smul (c : ℝ) (f : C_c(Sym1, ℝ)) :
    specFun T G (c • f) = c * specFun T G f := by
  unfold specFun
  have : extIcc ⇑(c • f) = fun x => c • extIcc f x := rfl
  rw [this, cfc_smul (a := T) (s := c) (f := extIcc f)
    (hf := (extIcc_continuous f.continuous).continuousOn)]
  rw [ContinuousLinearMap.smul_apply, ← Complex.coe_smul, inner_smul_right]
  simp

include hT hT1 in
theorem specFun_nonneg (f : C_c(Sym1, ℝ)) (hf : 0 ≤ f) : 0 ≤ specFun T G f := by
  unfold specFun
  have hpos : 0 ≤ cfc (extIcc f) T := cfc_nonneg fun x hx => by
    rw [extIcc_of_mem f (spectrum_Icc T hT1 x hx)]
    exact hf _
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hpos).re_inner_nonneg_right G

/-- The spectral functional as a positive linear map. -/
def specPos : C_c(Sym1, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := specFun T G
      map_add' := specFun_add T hT G
      map_smul' := fun c f => by rw [specFun_smul T hT G c f]; rfl }
    (fun f hf => specFun_nonneg T hT hT1 G f hf)

/-- The monomial `x^n` on `[-1,1]`. -/
def monoC (n : ℕ) : C_c(Sym1, ℝ) where
  toFun x := (x : ℝ) ^ n
  continuous_toFun := (continuous_subtype_val.pow n)
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

/-- The spectral measure of `G`. -/
def specMeasure : Measure Sym1 := RealRMK.rieszMeasure (specPos T hT hT1 G)

/-- **Moments of the spectral measure.** -/
theorem specMeasure_moments (n : ℕ) :
    ∫ x, (x : ℝ) ^ n ∂(specMeasure T hT hT1 G) = RCLike.re ⟪G, (T ^ n) G⟫_ℂ := by
  have h := RealRMK.integral_rieszMeasure (specPos T hT hT1 G) (monoC n)
  unfold specMeasure
  rw [show (fun x : Sym1 => (x : ℝ) ^ n) = ⇑(monoC n) from rfl, h]
  show specFun T G (monoC n) = _
  unfold specFun
  congr 3
  rw [← cfc_pow_id (R := ℝ) T n]
  refine cfc_congr fun x hx => ?_
  rw [extIcc_of_mem _ (spectrum_Icc T hT1 x hx)]
  rfl



/-! ## Physical units -/

/-- Energy of a spectral value at mesh `a`: `λ = e^{-a E}`. -/
def energyOf (a : ℝ) (x : Sym1) : ℝ := -Real.log |(x : ℝ)| / a

theorem energyOf_measurable (a : ℝ) : Measurable (energyOf a) :=
  ((Real.measurable_log.comp (continuous_subtype_val.abs.measurable)).neg).div_const a

/-- The energy (Källén–Lehmann) measure at mesh `a`, off the infinite-energy atom `λ = 0`. -/
def energyMeasure (a : ℝ) (μ : Measure Sym1) : Measure ℝ :=
  (μ.restrict {x : Sym1 | (x : ℝ) ≠ 0}).map (energyOf a)

theorem energyOf_nonneg {a : ℝ} (ha : 0 < a) (x : Sym1) : 0 ≤ energyOf a x := by
  unfold energyOf
  apply div_nonneg _ ha.le
  have h1 : |(x : ℝ)| ≤ 1 := abs_le.mpr x.2
  rcases eq_or_ne (x : ℝ) 0 with h | h
  · simp [h]
  · have := Real.log_nonpos (abs_nonneg _) h1
    linarith

/-- **Even-time moments are Laplace transforms of the energy measure.** -/
theorem moment_energy {a : ℝ} (ha : 0 < a) (μ : Measure Sym1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, (x : ℝ) ^ (2 * n) ∂μ = ∫ E, Real.exp (-(2 * n * a) * E) ∂(energyMeasure a μ) := by
  unfold energyMeasure
  rw [integral_map (energyOf_measurable a).aemeasurable
    (by fun_prop : Continuous fun E : ℝ => Real.exp (-(2 * n * a) * E)).aestronglyMeasurable]
  have hS : MeasurableSet {x : Sym1 | (x : ℝ) ≠ 0} :=
    (measurableSet_singleton (0:ℝ)).compl.preimage continuous_subtype_val.measurable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x : Sym1 | (x : ℝ) ≠ 0})
    (fun x hx => by
      simp only [mem_setOf_eq, not_not] at hx
      rw [hx]; exact zero_pow (by omega))]
  refine setIntegral_congr_fun hS fun x hx => ?_
  simp only [mem_setOf_eq] at hx
  simp only [energyOf]
  have hpos : 0 < |(x : ℝ)| := abs_pos.mpr hx
  rw [show -(2 * n * a) * (-Real.log |(x : ℝ)| / a) = ((2 * n : ℕ) : ℝ) * Real.log |(x : ℝ)| by
    push_cast; field_simp]
  rw [Real.exp_nat_mul, Real.exp_log hpos, Even.pow_abs ⟨n, by ring⟩]

/-- **The even-time two-point function in physical units.** -/
theorem two_point_energy {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    RCLike.re ⟪G, (T ^ (2 * n)) G⟫_ℂ =
      ∫ E, Real.exp (-(2 * n * a) * E) ∂(energyMeasure a (specMeasure T hT hT1 G)) := by
  rw [← specMeasure_moments T hT hT1 G (2 * n), moment_energy ha _ hn]

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.two_point_energy
