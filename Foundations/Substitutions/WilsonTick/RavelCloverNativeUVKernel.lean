import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVInterpolation

/-! # Seventh-order Wilson kernel for the fourth-resolvent source -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

abbrev future := (volume : Measure ℝ).restrict (Ioi 0)
def stencil (t u : ℝ) := Real.exp (-u) * ((1:ℝ)/5040 * (max (u-t) 0)^7)
def inserted (X : ℝ → ℝ) (t : ℝ) := ∫ u, stencil t u * X u ∂future

theorem stencil_nn (t u : ℝ) : 0 ≤ stencil t u := by unfold stencil; positivity

theorem stencil_integral (ht : 0 ≤ t) (E : ℝ) :
    (∫ u, stencil t u * Real.exp (-u*|E|) ∂future) = cooled t E * inverseMass E := by
  let f := fun u => stencil t u * Real.exp (-u*|E|)
  have shrink : (∫ u in Ioi (0:ℝ), f u) = ∫ u in Ioi t, f u := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases h : t < u
    · simp [h,ht.trans_lt h]
    have z : f u = 0 := by
      simp [f,stencil,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
    simp [indicator,z]
  have move : MeasurePreserving (fun x : ℝ => x+t) volume volume :=
    ⟨by fun_prop,map_add_right_eq_self volume t⟩
  have a := move.setIntegral_preimage_emb (measurableEmbedding_addRight t) f (Ioi t)
  rw [show (fun x : ℝ => x+t) ⁻¹' Ioi t = Ioi 0 by ext; simp] at a
  change (∫ u in Ioi (0:ℝ), f u) = _
  rw [shrink,← a]
  have w := LogTrace.density_read 1 (by positivity : 0 < 1+|E|)
  rw [inverseMass,← one_div,← w,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have ep : 0 < u := hu
  have z : Real.exp (-(u+t)) * Real.exp (-(u+t)*|E|) =
      cooled t E * Real.exp (-(1+|E|)*u) := by
    rw [cooled,← Real.exp_add,← Real.exp_add]
    ring_nf
  simp only [f,stencil,add_sub_cancel_right,max_eq_left ep.le]
  linarith only [congrArg (fun a : ℝ => a*u^7) z]

theorem source_inserted (h : Integrable inverseMass ρ)
    (R : CloverSplit.Represents G ρ) (ht : 0 ≤ t) :
    Integrable (fun u => stencil t u * G u) future ∧ inserted G t = sourceRead ρ t := by
  obtain ⟨cut,hn,lc,_,read,_⟩ := R
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  let f := fun z : ℝ × ℝ => stencil t z.1 * Real.exp (-z.1*|z.2|)
  have c : Continuous f := by unfold f stencil; fun_prop
  have j : Integrable f (future.prod ρ) := by
    apply (integrable_prod_iff' c.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with E
      apply Integrable.of_integral_ne_zero
      change (∫ u, stencil t u * Real.exp (-u*|E|) ∂future) ≠ 0
      rw [stencil_integral ht,cooled,inverseMass]
      positivity
    have b := block_integrable h ht (le_refl (0:ℝ)) 0
    refine b.congr (Eventually.of_forall fun E => ?_)
    simp only [block,pow_zero,mul_one]
    rw [← stencil_integral ht]
    apply integral_congr_ae
    filter_upwards with u
    exact (Real.norm_of_nonneg (mul_nonneg (stencil_nn _ _) (Real.exp_pos _).le)).symm
  have e : (fun u => stencil t u*G u) =ᵐ[future] fun u => ∫ E, f (u,E) ∂ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u up
    rw [read u up,energyRead,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [pos] with E ep
    simp only [f,abs_of_nonneg ep]
  refine ⟨j.integral_prod_left.congr e.symm,?_⟩
  rw [inserted,integral_congr_ae e,← integral_prod f j,integral_prod_symm f j]
  exact integral_congr_ae (Eventually.of_forall (stencil_integral ht))

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.source_inserted
