import Foundations.Substitutions.WilsonTick.RavelSpatialContinuity

/-! # Analytic continuation and tempered time boundary between distinct spatial probes -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace NNReal
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {α : Type*}
  {D : SiteSchedule g slope α} {m o : ℕ → ℕ} {F : α × α → ℕ → ℝ → ℝ}
  {G : α × α → ℝ → ℝ}

theorem time_pair_integrable {ρ : Measure ℝ} [IsFiniteMeasureOnCompacts ρ]
    (cut : HasEnergyCutoffs ρ) (f : SchwartzMap ℝ ℂ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun x => timeTube ρ (timeTestPair h x) * f x) volume := by
  let B := fun (x E : ℝ) => Complex.exp (-timeLine h x * (E:ℂ)) * f x
  have b : Integrable (Function.uncurry B) (volume.prod ρ) := by
    have hf : Integrable f volume := f.integrable
    apply (hf.norm.mul_prod (energyRead_integrable cut hh)).mono'
      (show Continuous (Function.uncurry B) by unfold B Function.uncurry timeLine; fun_prop).aestronglyMeasurable
    filter_upwards with z
    change ‖Complex.exp (-timeLine h z.1 * (z.2:ℂ)) * f z.1‖ ≤ ‖f z.1‖ * Real.exp (-h*z.2)
    rw [norm_mul,timeLine_norm,mul_comm]
  simpa only [Function.uncurry,B,timeTestPair_eq,timeLaplace,integral_mul_const]
    using b.integral_prod_left

def MixedTimeBoundary (A : ℝ → ℝ) : Prop :=
  ∃ W : Hierarchy.OPEComplexTimes 2 → ℂ, ∃ B : SchwartzMap ℝ ℂ →L[ℂ] ℂ,
    DifferentiableOn ℂ W (Hierarchy.orderedTube 2) ∧
    (∀ x y : ℝ, x < y → W ![(x:ℂ)*Complex.I,(y:ℂ)*Complex.I] = (A (y-x) : ℂ)) ∧
    ∀ f : SchwartzMap ℝ ℂ,
      Tendsto (fun h => ∫ x, W (timeTestPair h x) * f x) (𝓝[>] 0) (𝓝 (B f))

theorem SpatialFamily.mixed (L : SpatialFamily D m o F G) (hg : g.IsSimple) (hs : 0 < slope)
    (a b : α) : MixedTimeBoundary (G (a,b)) := by
  let u := fun i : Bool => if i then a else b
  let v := fun i : Bool => if i then (1:ℝ) else -1
  obtain ⟨ρ,cut,_,hρ,_,p,_,an,_,_,B,bp⟩ := L.boundary hg hs u (fun _ => 1)
  obtain ⟨ν,cut',_,hν,_,q,_,an',_,_,C,bq⟩ := L.boundary hg hs u v
  have pol (r : ℝ) (hr : 0 < r) :
      energyRead ρ r - energyRead ν r = 4 * G (a,b) r := by
    rw [← p r hr,← q r hr]
    simp only [packetValue,Fintype.sum_bool,u,v,Bool.false_eq_true,if_false,if_true,
      L.symmetric b a hr]
    ring
  refine ⟨fun z => (timeTube ρ z - timeTube ν z)/4,
    (4:ℂ)⁻¹ • (B-C),?_,?_,?_⟩
  · simp only [div_eq_mul_inv]
    exact (an.sub an').mul (differentiableOn_const _)
  · intro x y h
    dsimp only
    rw [timeTube_root,timeTube_root,← Complex.ofReal_sub,pol _ (sub_pos.mpr h)]
    push_cast
    ring
  · intro f
    have lim := (((bp f).2.sub (bq f).2).div_const (4:ℂ))
    change Tendsto _ _ (𝓝 ((4:ℂ)⁻¹ * (B f - C f)))
    rw [← div_eq_inv_mul]
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have ht : 0 < h := hh
    rw [← integral_sub (time_pair_integrable cut f ht) (time_pair_integrable cut' f ht),
      ← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.SpatialFamily.mixed
