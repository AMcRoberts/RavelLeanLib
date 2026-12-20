/- Ravel Project, various models
An exact energy balance for every translate of both unipotent orbits.
The variance is calculated before restriction to a.e. classes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ConstantTerms
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Betti
open scoped RealInnerProductSpace
noncomputable section

section Probability
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem energy_identity (f : X → ℂ) (h : Continuous f) (z : ℂ) :
    (∫ x, ‖f x - z‖^2 ∂μ) =
      (∫ x, ‖f x‖^2 ∂μ) - 2 * ⟪z, ∫ x, f x ∂μ⟫ + ‖z‖^2 := by
  have hf := compact_integrable (μ := μ) h
  have hn : Integrable (fun x => ‖f x‖^2) μ := (h.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ci : Continuous (fun x => ⟪z,f x⟫) := continuous_const.inner h
  have hi : Integrable (fun x => ⟪z,f x⟫) μ := ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have point (x) : ‖f x - z‖^2 = ‖f x‖^2 - 2 * ⟪z,f x⟫ + ‖z‖^2 := by
    rw [norm_sub_sq_real,real_inner_comm]
  simp_rw [point]
  have hm : Integrable (fun x => ‖f x‖^2 - 2 * ⟪z,f x⟫) μ := hn.sub (hi.const_mul 2)
  rw [integral_add hm (integrable_const _),
    integral_sub hn (hi.const_mul 2),integral_const_mul,integral_inner hf z]
  simp

theorem average_balance (f : X → ℂ) (h : Continuous f) :
    ‖∫ x, f x ∂μ‖^2 + (∫ x, ‖f x - (∫ t, f t ∂μ)‖^2 ∂μ) =
      ∫ x, ‖f x‖^2 ∂μ := by
  rw [energy_identity μ f h,real_inner_self_eq_norm_sq]
  ring

theorem average_le (f : X → ℂ) (h : Continuous f) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  conv_rhs => rw [← average_balance μ f h]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem average_eq_iff [μ.IsOpenPosMeasure] (f : X → ℂ) (h : Continuous f) :
    ‖∫ x, f x ∂μ‖^2 = (∫ x, ‖f x‖^2 ∂μ) ↔ ∀ x, f x = ∫ t, f t ∂μ := by
  have e := average_balance μ f h
  let g (x) := ‖f x - (∫ t, f t ∂μ)‖^2
  have cg : Continuous g := (h.sub continuous_const).norm.pow 2
  constructor
  · intro eq
    have v : (∫ x, g x ∂μ) = 0 := by unfold g; linarith
    have ae : g =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp v
    have zero := Measure.eq_of_ae_eq ae cg continuous_const
    intro x
    have h0 : g x = 0 := congrFun zero x
    simpa [g,sub_eq_zero] using h0
  · intro eq
    have z : (∫ x, g x ∂μ) = 0 := by
      have zero : g = 0 := funext fun x => by simp only [g,eq x,sub_self,norm_zero,zero_pow,
        ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,Pi.zero_apply]
      rw [zero]; simp
    unfold g at z
    rwa [z,add_zero] at e
end Probability

variable {F : Type} [Field F] [NumberField F]
    [∀ p, MeasurableSpace (Orbit F p)] [∀ p, BorelSpace (Orbit F p)]
    [∀ p, CompactSpace (Orbit F p)] (ν : ∀ p, Measure (Orbit F p)) [∀ p, IsProbabilityMeasure (ν p)]

theorem period_balance (f : Ambient F → ℂ) (hf : Continuous f)
    (p : Parabolic) (g : Global F) :
    ‖constantTerm ν f p g‖^2 +
      (∫ x, ‖f (g • embed F p x) - constantTerm ν f p g‖^2 ∂ν p) =
      ∫ x, ‖f (g • embed F p x)‖^2 ∂ν p :=
  average_balance (ν p) _ (hf.comp ((embed_continuous F p).const_smul g))

theorem period_le (f : Ambient F → ℂ) (hf : Continuous f) (p : Parabolic) (g : Global F) :
    ‖constantTerm ν f p g‖^2 ≤ ∫ x, ‖f (g • embed F p x)‖^2 ∂ν p :=
  average_le (ν p) _ (hf.comp ((embed_continuous F p).const_smul g))

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
