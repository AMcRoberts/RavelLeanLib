import Foundations.Substitutions.WilsonTick.RavelEditProbability
import Foundations.Substitutions.WilsonTick.RavelColorOrbit

/-! # Multiplicative small-ball bound along the Wilson spine -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def sideSite (j : Fin l.val) : Site l := tsite l j.val + Pi.single (0 : Axis) 1

theorem spine_single_factor (hl : 2 ≤ l.val) (U : Configuration g l) (k : Fin l.val) :
    ∃ a b : g.image, ∀ u : g.image, ∀ j,
      spineHolonomies (editLink (sideSite k,timeAxis) u U) j =
        if j = k then a * u * b else spineHolonomies U j := by
  have : Fact (1 < l.val) := ⟨hl⟩
  have ne : (0 : Axis) ≠ timeAxis := by decide
  let X (j : Fin l.val) := tsite l j.val
  let T (j : Fin l.val) := spineTransport U j.val
  refine ⟨T k * U (X k,0), U (sideSite k,timeAxis) *
      ((U (X k + Pi.single timeAxis 1,0))⁻¹ * (U (X k,timeAxis))⁻¹) * (T k)⁻¹, ?_⟩
  intro u j
  let W := editLink (sideSite k,timeAxis) u U
  have fixed0 (x : Site l) (hx : x 0 = 0) : W (x,timeAxis) = U (x,timeAxis) := by
    have hne : x ≠ sideSite k := by
      intro he
      rw [he] at hx
      simp [sideSite,tsite,ne] at hx
    exact Function.update_of_ne (by simp [hne]) _ _
  have fixed (m : ℕ) (x : Site l) (h : x 0 = 0) :
      orderedTransport W x (List.replicate m timeAxis) =
      orderedTransport U x (List.replicate m timeAxis) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      have hs : (x + Pi.single timeAxis 1 : Site l) 0 = 0 := by simp [h,ne]
      rw [List.replicate_succ,orderedTransport,orderedTransport,ih _ hs]
      rw [fixed0 x h]
  have a : spineTransport W j.val = T j := fixed j.val 0 rfl
  have space (x : Site l) : W (x,0) = U (x,0) := by simp [W,editLink,ne]
  have at0 : X j 0 = 0 := by simp [X,tsite,ne]
  change spineTransport W j.val * plaquette W (X j) 0 timeAxis * (spineTransport W j.val)⁻¹ = _
  rw [a,plaquette,space,space,fixed0 _ at0]
  split
  · subst j
    have hs : W (sideSite k,timeAxis) = u * U (sideSite k,timeAxis) := by simp [W,editLink]
    change T k * (U (X k,0) * (W (sideSite k,timeAxis) * _)) * _ = _
    rw [hs]
    group
  · rename_i hne
    have diff : sideSite j ≠ sideSite k := by
      intro he
      apply hne
      apply Fin.ext
      have eq := congrArg siteTime he
      simpa only [sideSite,siteTime_add_space _ ne,siteTime_tsite j.isLt,siteTime_tsite k.isLt] using eq
    have hs : W (X j + Pi.single (0 : Axis) 1,timeAxis) = U (sideSite j,timeAxis) :=
      Function.update_of_ne (show (sideSite j,timeAxis) ≠ (sideSite k,timeAxis) by simp [diff]) _ _
    rw [hs]
    rfl

def spineEvent (S : Set g.image) (I : Finset (Fin l.val)) : Set (Configuration g l) :=
  {U | ∀ j ∈ I, spineHolonomies U j ∈ S}

theorem spineEvent_measurable {S : Set g.image} (hs : MeasurableSet S) (I : Finset (Fin l.val)) :
    MeasurableSet (spineEvent (l := l) S I) := by
  unfold spineEvent
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    hs.preimage (((continuous_apply j).comp spineHolonomies_continuous).measurable)

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem spine_resample (hl : 2 ≤ l.val) {S : Set g.image} (hs : MeasurableSet S)
    (I : Finset (Fin l.val)) {k : Fin l.val} (hk : k ∉ I) (U : Configuration g l) :
    haar.real {u | editLink (sideSite k,timeAxis) u⁻¹ U ∈ spineEvent (l := l) S (insert k I)} ≤
      (spineEvent (l := l) S I).indicator (fun _ => haar.real S) U := by
  have := compact_haar_rightInvariant haar
  have := compact_haar_invInvariant haar
  obtain ⟨a,b,h⟩ := spine_single_factor hl U k
  have mp : MeasurePreserving (fun u => a * u⁻¹ * b) haar haar :=
    (measurePreserving_mul_right haar b).comp
      ((measurePreserving_mul_left haar a).comp (Measure.measurePreserving_inv haar))
  by_cases hu : U ∈ spineEvent (l := l) S I
  · rw [Set.indicator_of_mem hu]
    have eq : haar.real ((fun u => a * u⁻¹ * b) ⁻¹' S) = haar.real S :=
      congrArg ENNReal.toReal (mp.measure_preimage hs.nullMeasurableSet)
    apply le_trans _ eq.le
    refine measureReal_mono ?_
    intro u he
    have t := he k (Finset.mem_insert_self _ _)
    rw [h,if_pos rfl] at t
    exact t
  · rw [Set.indicator_of_notMem hu]
    suffices {u | editLink (sideSite k,timeAxis) u⁻¹ U ∈ spineEvent (l := l) S (insert k I)} = ∅ by
      rw [this,measureReal_empty]
    apply Set.eq_empty_of_forall_notMem
    intro u he
    apply hu
    intro j hj
    have t := he j (Finset.mem_insert_of_mem hj)
    rw [h,if_neg (show j ≠ k by rintro rfl; exact hk hj)] at t
    exact t

theorem spine_probability :
    ∃ C > 0, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val → ∀ S : Set g.image, MeasurableSet S →
      ∀ I : Finset (Fin l.val), (wilsonLaw g l β haar).real (spineEvent (l := l) S I) ≤
        (C * β ^ finrank ℝ g.lieAlgebra * haar.real S) ^ I.card := by
  obtain ⟨C,hc,h⟩ := temporal_edit_probability haar
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with β hb hp
  intro l hl S hs I
  induction I using Finset.induction_on with
  | empty =>
    simp [spineEvent]
  | @insert k I hk ih =>
    rw [Finset.card_insert_of_notMem hk,pow_succ']
    exact (hb hl (sideSite k) _ _ (spineEvent_measurable hs (insert k I))
      (spineEvent_measurable hs I) _ (spine_resample haar hl hs I hk)).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))

def spineNear (v : (gaugeCore g).Color) (ε : ℝ) : Set g.image :=
  {u | dist ((gaugeCore g).adjoint u v) v < ε}

private theorem orbit_measurable {K E : Type} [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : K → E →ₗ[ℝ] E) (hc : Continuous (fun p : K × E => act p.1 p.2))
    (v : E) (ε : ℝ) : MeasurableSet {u : K | dist (act u v) v < ε} := by
  have ct : Continuous (fun u : K => act u v) :=
    hc.comp (continuous_id.prodMk continuous_const)
  exact (isOpen_lt (ct.dist continuous_const) continuous_const).measurableSet

private theorem near_measurable (v : (gaugeCore g).Color) (ε : ℝ) :
    MeasurableSet (spineNear (g := g) v ε) :=
  orbit_measurable (gaugeCore g).adjoint (colorAction_continuous (gaugeCore g)) v ε

private theorem near_bound (hg : g.IsSimple) :
    ∃ D > 0, ∀ v : (gaugeCore g).Color, ‖v‖ = 1 → ∀ ε > 0,
      haar.real (spineNear (g := g) v ε) ≤ D * ε := by
  obtain ⟨D,hd,hD⟩ := haar_color_small_ball (gaugeCore_simple hg)
  refine ⟨D,hd,fun v hv ε he => ?_⟩
  exact @hD haar (inferInstanceAs (IsProbabilityMeasure haar)) (inferInstanceAs haar.IsHaarMeasure) v hv ε he

theorem spine_color_probability (hg : g.IsSimple) :
    ∃ C > 0, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, 2 ≤ l.val →
      ∀ v : (gaugeCore g).Color, ‖v‖ = 1 → ∀ ε > 0, ∀ I : Finset (Fin l.val),
        (wilsonLaw g l β haar).real (spineEvent (l := l) (spineNear (g := g) v ε) I) ≤
          (C * β ^ finrank ℝ g.lieAlgebra * ε) ^ I.card := by
  obtain ⟨C,hc,h⟩ := spine_probability haar
  obtain ⟨D,hd,hd'⟩ := near_bound haar hg
  refine ⟨C * D,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with β hb hp
  intro l hl v hv ε he I
  apply (hb hl _ (near_measurable (g := g) v ε) I).trans
  apply pow_le_pow_left₀ (by positivity)
  have m : haar.real (spineNear (g := g) v ε) ≤ D * ε :=
    hd' v hv ε he
  exact (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ C * β ^ finrank ℝ g.lieAlgebra)).trans_eq
    (by ring)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.spine_color_probability
