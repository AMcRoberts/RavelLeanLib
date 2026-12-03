import Mathlib

/-! A bounded-Hilbert-space Heisenberg speed bound. The observable and
time normalization are explicit model inputs, not universal constants. -/
namespace Foundations.Substitutions.Model

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def informationVelocity (H X : E →L[ℂ] E) : E →L[ℂ] E :=
  Complex.I • (H.comp X-X.comp H)

noncomputable def informationSpeed (H X : E →L[ℂ] E) (hbar : ℝ) : ℝ :=
  ‖informationVelocity H X‖/hbar

theorem normalized_expectation_bound (A : E →L[ℂ] E) (x : E) (normalized : ‖x‖=1) :
    |(inner ℂ x (A x)).re| ≤ ‖A‖ := by
  calc
    _ ≤ ‖inner ℂ x (A x)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖*‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(‖A‖*‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ := by rw [normalized]; ring

/-- Algebraic Ehrenfest identity for a Schrödinger tangent vector. -/
theorem schrodinger_expectation_identity (H X : E →L[ℂ] E) (symmetric : IsSelfAdjoint H)
    (hbar : ℝ) (x : E) :
    inner ℂ x (X ((-Complex.I/(hbar:ℂ)) • H x))+
      inner ℂ ((-Complex.I/(hbar:ℂ)) • H x) (X x)=
      (inner ℂ x (informationVelocity H X x))/(hbar:ℂ) := by
  have symmetry := symmetric.isSymmetric x (X x)
  change inner ℂ (H x) (X x)=inner ℂ x (H (X x)) at symmetry
  simp only [informationVelocity,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_smul,
    inner_smul_right,inner_smul_left,inner_sub_right]
  rw [symmetry]
  simp only [map_div₀,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  ring

theorem heisenberg_hasDerivAt (H X : E →L[ℂ] E) (symmetric : IsSelfAdjoint H)
    (hbar : ℝ) (state : ℝ → E) (t : ℝ)
    (evolution : HasDerivAt state ((-Complex.I/(hbar:ℂ)) • H (state t)) t) :
    HasDerivAt (fun s => (inner ℂ (state s) (X (state s))).re)
      ((inner ℂ (state t) (informationVelocity H X (state t)))/(hbar:ℂ)).re t := by
  have position := ((X.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t evolution
  have expectation := evolution.inner ℂ position
  have realExpectation := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t expectation
  change HasDerivAt (fun s => (inner ℂ (state s) (X (state s))).re)
    (inner ℂ (state t) (X ((-Complex.I/(hbar:ℂ)) • H (state t)))+
      inner ℂ ((-Complex.I/(hbar:ℂ)) • H (state t)) (X (state t))).re t at realExpectation
  rw [schrodinger_expectation_identity H X symmetric] at realExpectation
  exact realExpectation

/-- Actual derivative bound, conditional only on the declared Schrödinger
equation at this time and state normalization. -/
theorem signed_position_speed_bound (H X : E →L[ℂ] E) (symmetric : IsSelfAdjoint H)
    (hbar : ℝ) (positive : 0 < hbar) (state : ℝ → E) (t : ℝ)
    (normalized : ‖state t‖=1)
    (evolution : HasDerivAt state ((-Complex.I/(hbar:ℂ)) • H (state t)) t) :
    |deriv (fun s => (inner ℂ (state s) (X (state s))).re) t| ≤ informationSpeed H X hbar := by
  rw [(heisenberg_hasDerivAt H X symmetric hbar state t evolution).deriv]
  simp only [Complex.div_ofReal_re,abs_div,abs_of_pos positive]
  exact div_le_div_of_nonneg_right (normalized_expectation_bound _ _ normalized) positive.le

noncomputable def unitaryTransport (U : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem unitaryTransport_norm (U : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E) :
    ‖unitaryTransport U A‖=‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa [unitaryTransport] using A.le_opNorm (U.symm x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa [unitaryTransport] using (unitaryTransport U A).le_opNorm (U x)

theorem informationVelocity_unitary (U : E ≃ₗᵢ[ℂ] E) (H X : E →L[ℂ] E) :
    informationVelocity (unitaryTransport U H) (unitaryTransport U X)=
      unitaryTransport U (informationVelocity H X) := by
  ext x
  simp [unitaryTransport,informationVelocity,map_sub,map_smul]

/-- Declared dimensionless response. Construction requires nonzero information
velocity. An actual charge-sector license must supply `chargeExcess` upstream. -/
noncomputable def speedChargeRatio (chargeExcess referenceLength : ℝ)
    (velocity : E →L[ℂ] E) (_nonzero : velocity≠0) : ℝ :=
  chargeExcess*referenceLength/‖velocity‖

theorem speedChargeRatio_unitary (U : E ≃ₗᵢ[ℂ] E)
    (chargeExcess referenceLength : ℝ) (velocity : E →L[ℂ] E)
    (nonzero : velocity≠0) (transportNonzero : unitaryTransport U velocity≠0) :
    speedChargeRatio chargeExcess referenceLength (unitaryTransport U velocity) transportNonzero=
      speedChargeRatio chargeExcess referenceLength velocity nonzero := by
  unfold speedChargeRatio
  rw [unitaryTransport_norm]

/-- Simultaneous changes of the energy and length units cancel exactly. -/
theorem speedChargeRatio_rescale (chargeExcess referenceLength energyScale lengthScale : ℝ)
    (energyPositive : 0 < energyScale) (lengthPositive : 0 < lengthScale)
    (velocity : E →L[ℂ] E) (nonzero : velocity≠0)
    (scaledNonzero : ((energyScale*lengthScale:ℝ):ℂ) • velocity≠0) :
    speedChargeRatio (energyScale*chargeExcess) (lengthScale*referenceLength)
      (((energyScale*lengthScale:ℝ):ℂ) • velocity) scaledNonzero=
      speedChargeRatio chargeExcess referenceLength velocity nonzero := by
  simp only [speedChargeRatio,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos energyPositive lengthPositive)]
  field_simp
  <;> ring

theorem informationVelocity_rescale (H X : E →L[ℂ] E) (energyScale lengthScale : ℝ) :
    informationVelocity ((energyScale:ℂ) • H) ((lengthScale:ℂ) • X)=
      ((energyScale*lengthScale:ℝ):ℂ) • informationVelocity H X := by
  ext x
  simp [informationVelocity,map_smul,smul_sub,smul_smul,Complex.ofReal_mul]
  module

theorem schrodinger_energy_stationary (H : E →L[ℂ] E) (symmetric : IsSelfAdjoint H)
    (hbar : ℝ) (state : ℝ → E) (t : ℝ)
    (evolution : HasDerivAt state ((-Complex.I/(hbar:ℂ)) • H (state t)) t) :
    HasDerivAt (fun s => (inner ℂ (state s) (H (state s))).re) 0 t := by
  have derivative := heisenberg_hasDerivAt H H symmetric hbar state t evolution
  simpa [informationVelocity] using derivative

theorem schrodinger_probability_stationary (H : E →L[ℂ] E) (symmetric : IsSelfAdjoint H)
    (hbar : ℝ) (state : ℝ → E) (t : ℝ)
    (evolution : HasDerivAt state ((-Complex.I/(hbar:ℂ)) • H (state t)) t) :
    HasDerivAt (fun s => (inner ℂ (state s) (state s)).re) 0 t := by
  have derivative := heisenberg_hasDerivAt H (1 : E →L[ℂ] E) symmetric hbar state t evolution
  simpa [informationVelocity] using derivative

end Foundations.Substitutions.Model
