import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVExhaustion

/-! # Wilson critical smearing controls the eighth inverse energy moment -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

variable {ρ : Measure ℝ}

def laplaceBlock (E : ℝ) := ∫ t, t^7*Real.exp (-t*E) ∂timeLaw

theorem laplaceBlock_integrable (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    Integrable laplaceBlock ρ ∧ (∫ E, laplaceBlock E ∂ρ) = ∫ t, critical G t ∂timeLaw := by
  obtain ⟨cut,_,lc,_,read,_⟩ := R
  let f : ℝ × ℝ → ℝ := fun z => z.1^7 * Real.exp (-z.1*z.2)
  have cf : Continuous f := by unfold f; fun_prop
  have e (t : ℝ) (tp : 0 < t) : critical G t = ∫ E, f (t,E) ∂ρ := by
    rw [critical,read t tp,energyRead,← integral_const_mul]
  have intg : Integrable f (timeLaw.prod ρ) := by
    apply (integrable_prod_iff cf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (energyRead_integrable cut ht.1).const_mul (t^7)
    apply (critical_convergence hg hs L).1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [e t ht.1]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le)).symm
  refine ⟨intg.integral_prod_right,?_⟩
  change (∫ E, ∫ t, f (t,E) ∂timeLaw ∂ρ) = _
  rw [← integral_prod_symm f intg,integral_prod f intg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (e t ht.1).symm

def inverseMass (E : ℝ) := ((1+|E|)^8)⁻¹

theorem block_lower {E : ℝ} (ep : 0 ≤ E) :
    traceRadius^9 / 8 * inverseMass E ≤ laplaceBlock E := by
  let c := traceRadius / (1+E)
  have cp : 0 < c := div_pos radius_pos (by positivity)
  have fit : c ≤ traceRadius := div_le_self radius_pos.le (by linarith)
  let f := fun t : ℝ => t^7*Real.exp (-t*E)
  have hf : IntegrableOn f (Ioc 0 traceRadius) :=
    ((show Continuous f by unfold f; fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have sub : Ioc 0 c ⊆ Ioc 0 traceRadius := Ioc_subset_Ioc le_rfl fit
  have b : (∫ t in Ioc 0 c, t^7*traceRadius) ≤ laplaceBlock E := by
    have nn : 0 ≤ᵐ[timeLaw] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
    apply le_trans _ (setIntegral_mono_set hf nn (Eventually.of_forall sub))
    have i : IntegrableOn (fun t : ℝ => t^7*traceRadius) (Ioc 0 c) :=
      ((show Continuous (fun t : ℝ => t^7*traceRadius) by fun_prop).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    apply setIntegral_mono_on i (hf.mono_set sub) measurableSet_Ioc
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.1.le _)
    have eq : c*(1+E) = traceRadius := div_mul_cancel₀ _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right ht.2 ep,eq,cp,radius_lt]
  apply le_trans _ b
  rw [integral_mul_const,← intervalIntegral.integral_of_le cp.le,integral_pow,
    inverseMass,abs_of_nonneg ep]
  norm_num
  unfold c
  rw [div_pow]
  ring_nf
  exact le_rfl

theorem critical_energy (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) : Integrable inverseMass ρ := by
  have h := (laplaceBlock_integrable hg hs L R).1
  obtain ⟨_,hn,_⟩ := R
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  have rp := radius_pos
  have c : Continuous inverseMass := by unfold inverseMass; exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
  apply (h.const_mul ((traceRadius^9 / 8)⁻¹)).mono' c.aestronglyMeasurable
  filter_upwards [pos] with E ep
  rw [Real.norm_of_nonneg (show 0 ≤ inverseMass E by unfold inverseMass; positivity)]
  exact (le_inv_mul_iff₀ (by positivity : 0 < traceRadius^9/8)).mpr (block_lower ep)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.critical_energy
