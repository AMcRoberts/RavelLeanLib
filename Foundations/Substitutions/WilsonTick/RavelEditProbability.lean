import Foundations.Substitutions.WilsonTick.RavelLinkCost
import Foundations.Substitutions.WilsonTick.RavelPlaquetteEnergyScale

/-! # Resampling bounds under the interacting Wilson law -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

theorem editLink_joint (e : Site l × Axis) :
    Continuous (fun p : g.image × Configuration g l => editLink e p.1⁻¹ p.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i = e
  · subst i
    simp only [editLink,Function.update_self]
    exact continuous_fst.inv.mul ((continuous_apply _).comp continuous_snd)
  · simp only [editLink,Function.update_of_ne hi]
    exact (continuous_apply _).comp continuous_snd

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem measurable_link_response (β : ℝ) (e : Site l × Axis) (u : g.image)
    {F : Configuration g l → ℝ} (hc : Measurable F) :
    (∫ U, linkRatio β e u U * F U ∂wilsonLaw g l β haar) =
      ∫ U, F (editLink e u⁻¹ U) ∂wilsonLaw g l β haar := by
  let f (U : Configuration g l) :=
    Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar * F (editLink e u⁻¹ U)
  have hf : Measurable f :=
    ((Real.continuous_exp.comp (wilsonEnergy_continuous.const_mul _)).div_const _).measurable.mul
      (hc.comp (editLink_continuous e _).measurable)
  have mp := editLink_preserves haar e u
  have h := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar)
    mp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [mp.map_eq] at h
  rw [integral_wilsonLaw,integral_wilsonLaw]
  refine Eq.trans ?_ h.symm
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only [f,linkRatio]
  rw [linkActionChange_eq,editLink_inverse,mul_sub,Real.exp_sub]
  have hp := Real.exp_pos (-β * wilsonEnergy U)
  field_simp


theorem edit_event_lower (hl : 2 ≤ l.val) (x : Site l) {β : ℝ} (hb : 0 < β)
    (u : g.image) (hu : holonomyEnergy u ≤ (1/β)^2)
    {A : Set (Configuration g l)} (ha : MeasurableSet A) :
    Real.exp (-48) * (wilsonLaw g l β haar).real A ≤
      (wilsonLaw g l β haar).real (editLink (x,timeAxis) u⁻¹ ⁻¹' A) := by
  let e := (x,timeAxis)
  have cost (U : Configuration g l) : Real.exp (-48) ≤ linkRatio β e u U := by
    have he : (gaugeCore g).chord u ^ 2 = 2 * holonomyEnergy u :=
      (gaugeCore g).chord_price u
    have h : (gaugeCore g).chord u ≤ 2 * (1/β) := by
      nlinarith [show 0 < 1/β by positivity]
    unfold linkRatio
    rw [Real.exp_le_exp,linkActionChange_eq,neg_mul,neg_le_neg_iff]
    apply (mul_le_mul_of_nonneg_left ((temporal_link_cost hl x u U).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))) hb.le).trans_eq
    field_simp
    ring
  have h := measurable_link_response haar β e u
    (F := A.indicator (fun _ => (1:ℝ))) (measurable_const.indicator ha)
  simp only [← Set.indicator_mul_right, mul_one] at h
  have eq : (fun U => A.indicator (fun _ => (1:ℝ)) (editLink e u⁻¹ U)) =
      (editLink e u⁻¹ ⁻¹' A).indicator (fun _ => (1:ℝ)) := rfl
  rw [eq,integral_indicator (ha.preimage (editLink_continuous e u⁻¹).measurable),setIntegral_const,smul_eq_mul,mul_one,
    integral_indicator ha] at h
  rw [← h,mul_comm,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (integrable_const _) ((linkRatio_continuous β e u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).integrableOn ha (fun U _ => cost U)

private theorem average_event {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (μ : Measure Y) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {E : Set (X × Y)} (he : MeasurableSet E)
    {B : Set X} (hb : MeasurableSet B) {D : Set Y} (hd : MeasurableSet D)
    {a b : ℝ} (h₁ : ∀ x ∈ B, a ≤ μ.real {y | (x,y) ∈ E})
    (h₂ : ∀ y, ν.real {x | (x,y) ∈ E} ≤ D.indicator (fun _ => b) y) :
    ν.real B * a ≤ μ.real D * b := by
  let f := E.indicator (fun _ => (1:ℝ))
  have hf : Integrable f ((ν.restrict B).prod μ) := (integrable_const _).indicator he
  rw [← smul_eq_mul,← setIntegral_const,← smul_eq_mul,← setIntegral_const,← integral_indicator hd]
  apply le_trans (b := ∫ x in B, ∫ y, f (x,y) ∂μ ∂ν)
  · apply setIntegral_mono_on (integrable_const _) hf.integral_prod_left hb
    intro x hx
    have hm : MeasurableSet {y | (x,y) ∈ E} := he.preimage (measurable_const.prodMk measurable_id)
    change a ≤ ∫ y, ({y | (x,y) ∈ E} : Set Y).indicator (fun _ => (1:ℝ)) y ∂μ
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    exact h₁ x hx
  rw [integral_integral_swap (f := fun x y => f (x,y)) hf]
  apply integral_mono hf.integral_prod_right ((integrable_const _).indicator hd)
  intro y
  have hm : MeasurableSet {x | (x,y) ∈ E} := he.preimage (measurable_id.prodMk measurable_const)
  change (∫ x in B, ({x | (x,y) ∈ E} : Set X).indicator (fun _ => (1:ℝ)) x ∂ν) ≤ _
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply hm]
  exact le_trans (measureReal_mono (μ := ν) Set.inter_subset_left) (h₂ y)

/-- The polynomial penalty is paid once per exposed temporal link, even when
the event also tests arbitrary untouched parts of the configuration. -/
theorem temporal_edit_probability :
    ∃ C > 0, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val → ∀ x : Site l,
      ∀ A D : Set (Configuration g l), MeasurableSet A → MeasurableSet D →
      ∀ b : ℝ, (∀ U : Configuration g l,
        haar.real {u | editLink (x,timeAxis) u⁻¹ U ∈ A} ≤ D.indicator (fun _ => b) U) →
      (wilsonLaw g l β haar).real A ≤
        C * β ^ finrank ℝ g.lieAlgebra * b * (wilsonLaw g l β haar).real D := by
  obtain ⟨c,hc,_,_,r,hr,hs⟩ := haar_holonomy_sublevel (g := g) haar
  refine ⟨(c * Real.exp (-48))⁻¹,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/r)] with β hb hβ
  intro l hl x A D ha hd b h
  let B := {u : g.image | holonomyEnergy u ≤ (1/β)^2}
  have cm : Continuous (gm g) := continuous_subtype_val.comp continuous_subtype_val
  have ce : Continuous (holonomyEnergy (g := g)) :=
    continuous_const.sub ((Complex.continuous_re.comp cm.matrix_trace).div_const _)
  have hm : MeasurableSet B := measurableSet_le ce.measurable measurable_const
  have low := (hs (1/β) (by positivity) ((div_le_iff₀ hb).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hr).mp hβ))).1
  have av := average_event haar (wilsonLaw g l β haar)
    (ha.preimage (editLink_joint (x,timeAxis)).measurable) hm hd
    (fun u hu => edit_event_lower haar hl x hb u hu ha) h
  have est := le_trans (mul_le_mul_of_nonneg_right low
    (mul_nonneg (Real.exp_pos (-48)).le measureReal_nonneg)) av
  rw [div_pow,one_pow] at est
  field_simp at est ⊢
  exact est

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.temporal_edit_probability
