import Foundations.Substitutions.WilsonTick.RavelTraceTransverse
import YM.Gauge.Curvature
import YM.UVNext.FREE_STRESS_CERTIFICATE.Color

/-! # Color symmetry of the rooted Wilson observables

The finite-dimensional color representation and its invariant-form lemmas
are from the vendored YM gauge algebra. The probability law and the paths
here are those of the local Wilson construction.
-/

namespace Foundations.Substitutions.WilsonTick
open YangMills MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

theorem gaugeCore_lie (g : GaugeGroup) : (gaugeCore g).lie = g.lieAlgebra := by
  ext X
  exact (g.generates X).symm

theorem gaugeCore_simple (hg : g.IsSimple) : (gaugeCore g).Simple := by
  unfold YM.Gauge.Simple
  rw [gaugeCore_lie]
  exact hg


private theorem piGaugePreserving {G I : Type} [Fintype I] [Group G] [MeasurableSpace G]
    [MeasurableMul G] (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (a b : I → G) :
    MeasurePreserving (fun U : I → G => fun i => a i * U i * b i)
      (Measure.pi fun _ : I => ν) (Measure.pi fun _ : I => ν) :=
  measurePreserving_pi (fun _ : I => ν) (fun _ => ν)
    (f := fun i x => a i * x * b i) fun i =>
      (measurePreserving_mul_right ν (b i)).comp (measurePreserving_mul_left ν (a i))

/-- The public Wilson measure is invariant under arbitrary site gauges. -/
theorem wilsonLaw_gauge_integral (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (β : ℝ) (t : Site l → g.image) (F : Configuration g l → ℝ)
    (hc : Continuous F) :
    ∫ U, F (gaugeAct t U) ∂wilsonLaw g l β haar = ∫ U, F U ∂wilsonLaw g l β haar := by
  have := compact_haar_rightInvariant haar
  let ν := Measure.pi fun _ : Site l × Axis => haar
  have mp : MeasurePreserving (gaugeAct t) ν ν :=
    piGaugePreserving haar (fun e : Site l × Axis => t e.1)
      (fun e => (t (e.1 + Pi.single e.2 1))⁻¹)
  have e (U : Configuration g l) : wilsonEnergy (gaugeAct t U) = wilsonEnergy U := by
    simp only [wilsonEnergy_eq_sum,plaqEnergy_gauge]
  let f (U : Configuration g l) := Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar * F U
  have hf : Continuous f :=
    ((Real.continuous_exp.comp (wilsonEnergy_continuous.const_mul _)).div_const _).mul hc
  have eq := integral_map (μ := ν) mp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [mp.map_eq] at eq
  rw [integral_wilsonLaw,integral_wilsonLaw]
  unfold f at eq
  simp_rw [e] at eq
  exact eq.symm

abbrev WilsonColor (g : GaugeGroup) := (gaugeCore g).Color

def rootedColor (x : Site l) (d : Directions) (U : Configuration g l) : WilsonColor g :=
  (gaugeCore g).curvature (framePlaquette x d U)

theorem rootedColor_continuous (x : Site l) (d : Directions) :
    Continuous (rootedColor (g := g) x d) :=
  (gaugeCore g).continuous_curvature.comp (framePlaquette_continuous x d)

theorem rootedColor_gauge (x : Site l) (d : Directions) (U : Configuration g l)
    (t : Site l → g.image) :
    rootedColor x d (gaugeAct t U) = (gaugeCore g).adjoint (t 0) (rootedColor x d U) := by
  unfold rootedColor
  rw [framePlaquette_gauge]
  exact (gaugeCore g).curvature_conjugate _ _

def colorProbe (x : Site l) (d : Directions) (v : WilsonColor g) (U : Configuration g l) : ℝ :=
  inner ℝ v (rootedColor x d U)

theorem colorProbe_continuous (x : Site l) (d : Directions) (v : WilsonColor g) :
    Continuous (colorProbe x d v) :=
  continuous_const.inner (rootedColor_continuous x d)

theorem colorProbe_gauge (x : Site l) (d : Directions) (v : WilsonColor g)
    (U : Configuration g l) (u : g.image) :
    colorProbe x d ((gaugeCore g).adjoint u v) (gaugeAct (fun _ => u) U) =
      colorProbe x d v U := by
  let T : WilsonColor g →ₗᵢ[ℝ] WilsonColor g :=
    ⟨(gaugeCore g).adjoint u, (gaugeCore g).norm_adjoint u⟩
  unfold colorProbe
  rw [rootedColor_gauge]
  exact T.inner_map_map v (rootedColor x d U)


variable (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]

def colorLinear (x : Site l) (d : Directions) : WilsonColor g →ₗ[ℝ] ℝ where
  toFun v := ∫ U, colorProbe x d v U ∂μ
  map_add' v w := by
    have hi (c : WilsonColor g) : Integrable (colorProbe x d c) μ :=
      (colorProbe_continuous _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have e (U : Configuration g l) : colorProbe x d (v+w) U = colorProbe x d v U + colorProbe x d w U :=
      inner_add_left _ _ _
    simp_rw [e]
    exact integral_add (hi v) (hi w)
  map_smul' c v := by
    simp only [colorProbe,real_inner_smul_left,integral_const_mul,RingHom.id_apply,smul_eq_mul]

private theorem probes_integrable (x y : Site l) (d e : Directions) (u v : WilsonColor g) :
    Integrable (fun U => colorProbe x d u U * colorProbe y e v U) μ :=
  ((colorProbe_continuous _ _ _).mul (colorProbe_continuous _ _ _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def colorBilinear (x y : Site l) (d e : Directions) :
    WilsonColor g →ₗ[ℝ] WilsonColor g →ₗ[ℝ] ℝ where
  toFun u := {
    toFun v := ∫ U, colorProbe x d u U * colorProbe y e v U ∂μ
    map_add' v w := by
      simp only [colorProbe,inner_add_left,mul_add]
      exact integral_add (probes_integrable μ x y d e u v) (probes_integrable μ x y d e u w)
    map_smul' c v := by
      simp only [colorProbe,real_inner_smul_left,RingHom.id_apply,smul_eq_mul]
      simp_rw [mul_left_comm (inner ℝ u _) c, integral_const_mul] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,colorProbe,inner_add_left,add_mul]
    exact integral_add (probes_integrable μ x y d e u w) (probes_integrable μ x y d e v w)
  map_smul' c v := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,colorProbe,real_inner_smul_left,
      RingHom.id_apply,smul_eq_mul,mul_assoc,integral_const_mul]

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- All physical color probes have zero mean at every coupling. -/
theorem rooted_color_mean_zero (hg : g.IsSimple) (β : ℝ) (x : Site l) (d : Directions)
    (v : WilsonColor g) : (∫ U, colorProbe x d v U ∂wilsonLaw g l β haar) = 0 := by
  let F := colorLinear (wilsonLaw g l β haar) x d
  have inv (u : (gaugeCore g).El) (a : WilsonColor g) : F ((gaugeCore g).adjoint u a) = F a := by
    have e := wilsonLaw_gauge_integral haar β (fun _ : Site l => u)
      (colorProbe x d ((gaugeCore g).adjoint u a)) (colorProbe_continuous _ _ _)
    refine e.symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun U => colorProbe_gauge x d a U u)
  have he := YM.UVNext.FreeStress.no_linear (gaugeCore_simple hg) F inv
  exact DFunLike.congr_fun he v

/-- Every pair of sites and face directions has a single scalar coefficient
on the full physical color space, with no symmetry assumption on the pair. -/
theorem rooted_color_isotropic (hg : g.IsSimple) (β : ℝ) (x y : Site l) (d e : Directions) :
    ∃ c : ℝ, ∀ u v : WilsonColor g,
      (∫ U, colorProbe x d u U * colorProbe y e v U ∂wilsonLaw g l β haar) =
        c * inner ℝ u v := by
  let B := colorBilinear (wilsonLaw g l β haar) x y d e
  refine YM.UVNext.FreeStress.real_color_form (gaugeCore_simple hg) B ?_
  intro w u v
  have eq := wilsonLaw_gauge_integral haar β (fun _ : Site l => w)
    (fun U => colorProbe x d ((gaugeCore g).adjoint w u) U * colorProbe y e ((gaugeCore g).adjoint w v) U)
    ((colorProbe_continuous _ _ _).mul (colorProbe_continuous _ _ _))
  refine eq.symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun U =>
    congrArg₂ (· * ·) (colorProbe_gauge x d u U w) (colorProbe_gauge y e v U w))

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.rooted_color_mean_zero
#print axioms Foundations.Substitutions.WilsonTick.rooted_color_isotropic
