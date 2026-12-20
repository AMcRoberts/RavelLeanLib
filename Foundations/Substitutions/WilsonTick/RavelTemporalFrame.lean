import Foundations.Substitutions.WilsonTick.RavelPartitionUpper

/-!
# Exact temporal frame on the periodic Wilson lattice

In each spatial column the frame reads the strictly earlier time links.
It sends every nonwrapping time link to the identity. The free positions
are the spatial links and the wrapping time link of each column.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory
open scoped ENNReal

noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

/-- Keep the spatial column of `x` and put it at time `j`. -/
def atColumnTime (x : Site l) (j : ℕ) : Site l :=
  Function.update x timeAxis (j : ZMod l.val)

theorem siteTime_atColumnTime (x : Site l) {j : ℕ} (hj : j < l.val) :
    siteTime (atColumnTime x j) = j := by
  rw [siteTime, atColumnTime, Function.update_self, ZMod.val_natCast_of_lt hj]

theorem atColumnTime_current (x : Site l) : atColumnTime x (siteTime x) = x := by
  unfold atColumnTime siteTime
  rw [ZMod.natCast_zmod_val, Function.update_eq_self]

theorem atColumnTime_timeStep (x : Site l) (j : ℕ) :
    atColumnTime (x + Pi.single timeAxis 1) j = atColumnTime x j := by
  funext i
  by_cases hi : i = timeAxis
  · subst i; simp [atColumnTime]
  · simp [atColumnTime, hi]

/-- The ordered product of the time links strictly below a site. -/
def temporalFrame (U : Configuration g l) (x : Site l) : g.image :=
  ((List.range (siteTime x)).map fun j => U (atColumnTime x j, timeAxis)).prod

/-- The time step is a prefix extension at every nonwrapping link. -/
theorem temporalFrame_step (U : Configuration g l) (x : Site l)
    (hx : siteTime x + 1 < l.val) :
    temporalFrame U (x + Pi.single timeAxis 1) = temporalFrame U x * U (x, timeAxis) := by
  unfold temporalFrame
  rw [siteTime_add_time, Nat.mod_eq_of_lt hx, List.range_succ, List.map_append, List.prod_append]
  simp [atColumnTime_timeStep, atColumnTime_current]

/-- The native open time links are exactly the fixed positions. -/
theorem temporalFrame_fixed (U : Configuration g l) (x : Site l)
    (hx : siteTime x + 1 < l.val) :
    gaugeAct (temporalFrame U) U (x, timeAxis) = 1 := by
  change temporalFrame U x * U (x, timeAxis) * (temporalFrame U (x + Pi.single timeAxis 1))⁻¹ = 1
  rw [temporalFrame_step U x hx, mul_inv_cancel]

/-- The positions left free by the temporal frame. -/
abbrev TemporalFreeLink (l : ℕ+) :=
  {e : Site l × Axis // e.2 ≠ timeAxis ∨ siteTime e.1 + 1 = l.val}

private theorem frame_link_ne_free (x : Site l) (j : ℕ) (hj : j < siteTime x)
    (e : TemporalFreeLink l) : (atColumnTime x j, timeAxis) ≠ e.1 := by
  intro he
  rcases e.2 with hspace | hwrap
  · exact hspace (congrArg Prod.snd he).symm
  · have h := congrArg (fun a : Site l × Axis => siteTime a.1) he
    rw [siteTime_atColumnTime x (hj.trans (siteTime_lt x))] at h
    have := siteTime_lt x
    omega

theorem temporalFrame_update_free (U : Configuration g l) (e : TemporalFreeLink l)
    (v : g.image) (x : Site l) :
    temporalFrame (Function.update U e.1 v) x = temporalFrame U x := by
  unfold temporalFrame
  congr 1
  apply List.map_congr_left
  intro j hj
  exact Function.update_of_ne (frame_link_ne_free x j (List.mem_range.mp hj) e) v U

/-- The frame is a continuous function of the original links. -/
theorem temporalFrame_continuous (x : Site l) :
    Continuous (fun U : Configuration g l => temporalFrame U x) := by
  unfold temporalFrame
  generalize List.range (siteTime x) = ts
  induction ts with
  | nil => exact continuous_const
  | cons j ts ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_apply _).mul ih

/-- The gauge-frame values in the free positions retain independent Haar
coordinates when all of them are tested against one measurable group set. -/
theorem temporalFrame_free_prior_mass (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (B : Set g.image) (hB : MeasurableSet B) :
    (Measure.pi fun _ : Site l × Axis => haar)
      {U | ∀ e : TemporalFreeLink l, gaugeAct (temporalFrame U) U e.1 ∈ B} =
      haar B ^ Fintype.card (TemporalFreeLink l) := by
  classical
  let F (e : TemporalFreeLink l) (U : Configuration g l) : ℝ≥0∞ :=
    B.indicator 1 (gaugeAct (temporalFrame U) U e.1)
  have hF (e : TemporalFreeLink l) : Measurable (F e) := by
    apply (measurable_const.indicator hB).comp
    exact (((temporalFrame_continuous e.1.1).mul (continuous_apply e.1)).mul
      (temporalFrame_continuous _).inv).measurable
  have localF (p q : TemporalFreeLink l) (hpq : q ≠ p) (U : Configuration g l) (v : g.image) :
      F p (Function.update U q.1 v) = F p U := by
    have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h.symm)
    simp only [F, gaugeAct, temporalFrame_update_free, Function.update_of_ne hpq']
  have privF (p : TemporalFreeLink l) (U : Configuration g l) :
      ∫⁻ v, F p (Function.update U p.1 v) ∂haar = haar B := by
    have hr := compact_haar_rightInvariant haar
    simp only [F, gaugeAct, temporalFrame_update_free, Function.update_self]
    have hpres : MeasurePreserving (fun v : g.image =>
        temporalFrame U p.1.1 * v * (temporalFrame U (p.1.1 + Pi.single p.1.2 1))⁻¹) haar haar :=
      (measurePreserving_mul_right haar
        (temporalFrame U (p.1.1 + Pi.single p.1.2 1))⁻¹).comp
          (measurePreserving_mul_left haar (temporalFrame U p.1.1))
    exact (hpres.lintegral_comp (measurable_const.indicator hB)).trans (lintegral_indicator_one hB)
  let V : Set (Configuration g l) := {U | ∀ e : TemporalFreeLink l, gaugeAct (temporalFrame U) U e.1 ∈ B}
  have eqpoint (U : Configuration g l) :
      (∏ p : TemporalFreeLink l, F p U) = V.indicator 1 U := by
    by_cases hU : ∀ e : TemporalFreeLink l, gaugeAct (temporalFrame U) U e.1 ∈ B
    · rw [Set.indicator_of_mem (show U ∈ V from hU)]
      exact Finset.prod_eq_one fun p _ => Set.indicator_of_mem (hU p) _
    · obtain ⟨p, hp⟩ := not_forall.mp hU
      rw [Set.indicator_of_notMem (show U ∉ V from hU)]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (Set.indicator_of_notMem hp _)
  have hmeas : MeasurableSet {U : Configuration g l | ∀ e : TemporalFreeLink l,
      gaugeAct (temporalFrame U) U e.1 ∈ B} := by
    rw [show {U : Configuration g l | ∀ e : TemporalFreeLink l,
        gaugeAct (temporalFrame U) U e.1 ∈ B} =
        ⋂ e : TemporalFreeLink l, (fun U => gaugeAct (temporalFrame U) U e.1) ⁻¹' B by ext U; simp]
    exact MeasurableSet.iInter fun e => hB.preimage
      ((((temporalFrame_continuous e.1.1).mul (continuous_apply e.1)).mul
        (temporalFrame_continuous _).inv).measurable)
  have hprod := lintegral_private_product haar Subtype.val Subtype.val_injective F hF localF _ privF
  simp_rw [eqpoint] at hprod
  rwa [lintegral_indicator_one hmeas] at hprod

private theorem nonFree_time_axis
    (e : Site l × Axis) (h : ¬ (e.2 ≠ timeAxis ∨ siteTime e.1 + 1 = l.val)) :
    e.2 = timeAxis ∧ siteTime e.1 + 1 < l.val := by
  push Not at h
  exact ⟨h.1, by have := siteTime_lt e.1; omega⟩

/-- The fixed positions are precisely the first `l - 1` time links in each
column. This is an equivalence of the actual link addresses. -/
def temporalFixedSitesEquiv (l : ℕ+) :
    {e : Site l × Axis // ¬ (e.2 ≠ timeAxis ∨ siteTime e.1 + 1 = l.val)} ≃
      {x : Site l // siteTime x + 1 < l.val} where
  toFun e := ⟨e.1.1, (nonFree_time_axis e.1 e.2).2⟩
  invFun x := ⟨(x.1, timeAxis), fun h =>
    h.elim (fun h => h rfl) (fun h => (ne_of_lt x.2) h)⟩
  left_inv e := by
    apply Subtype.ext
    exact Prod.ext rfl (nonFree_time_axis e.1 e.2).1.symm
  right_inv _ := rfl

/-- The free set has exactly three links per site and one seam link per
spatial column. -/
theorem temporalFree_card (l : ℕ+) : Fintype.card (TemporalFreeLink l) =
    3 * l.val ^ 4 + l.val ^ 3 := by
  classical
  let p : Site l × Axis → Prop := fun e => e.2 ≠ timeAxis ∨ siteTime e.1 + 1 = l.val
  have hcard := Fintype.card_subtype_compl p
  have hsize : Fintype.card (Site l × Axis) = 4 * l.val ^ 4 := by
    rw [Fintype.card_prod]
    change Fintype.card (Axis → ZMod l.val) * Fintype.card (Fin 4) = _
    rw [Fintype.card_fun, ZMod.card, show Fintype.card Axis = 4 from Fintype.card_fin 4,
      mul_comm]
  have hfixed : Fintype.card {e // ¬ p e} = l.val ^ 3 * (l.val - 1) := by
    rw [Fintype.card_congr (temporalFixedSitesEquiv l), Fintype.card_congr (forwardSitesEquiv l),
      Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  have hle : Fintype.card (TemporalFreeLink l) ≤ Fintype.card (Site l × Axis) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have split : l.val ^ 3 * (l.val - 1) + l.val ^ 3 = l.val ^ 4 := by
    calc
      _ = l.val ^ 3 * ((l.val - 1) + 1) := by ring
      _ = l.val ^ 4 := by rw [Nat.sub_add_cancel (by exact l.pos)]; ring
  change Fintype.card {e // ¬ p e} =
    Fintype.card (Site l × Axis) - Fintype.card (TemporalFreeLink l) at hcard
  rw [hfixed, hsize] at hcard
  rw [hsize] at hle
  omega

/-- Uniform energy control on a single group set gives the Wilson partition
lower bound with the exact number of free links. All other links are sent
to the identity by the frame. -/
theorem wilsonPartition_temporal_lower (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (B : Set g.image) (hB : MeasurableSet B) (hB1 : 1 ∈ B)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℝ}
    (henergy : ∀ U : Configuration g l, (∀ e, U e ∈ B) → wilsonEnergy U ≤ M) :
    ENNReal.ofReal (Real.exp (-β * M)) * haar B ^ (3 * l.val ^ 4 + l.val ^ 3) ≤
      ∫⁻ U, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)) ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  let V : Set (Configuration g l) := {U | ∀ e : TemporalFreeLink l, gaugeAct (temporalFrame U) U e.1 ∈ B}
  let c := ENNReal.ofReal (Real.exp (-β * M))
  have hV : MeasurableSet V := by
    change MeasurableSet {U : Configuration g l | ∀ e : TemporalFreeLink l,
      gaugeAct (temporalFrame U) U e.1 ∈ B}
    rw [show {U : Configuration g l | ∀ e : TemporalFreeLink l,
        gaugeAct (temporalFrame U) U e.1 ∈ B} =
        ⋂ e : TemporalFreeLink l, (fun U => gaugeAct (temporalFrame U) U e.1) ⁻¹' B by ext U; simp]
    exact MeasurableSet.iInter fun e => hB.preimage
      ((((temporalFrame_continuous e.1.1).mul (continuous_apply e.1)).mul
        (temporalFrame_continuous _).inv).measurable)
  calc
    _ = c * (Measure.pi fun _ : Site l × Axis => haar) V := by
      rw [temporalFrame_free_prior_mass haar B hB, temporalFree_card]
    _ = ∫⁻ U : Configuration g l, c * V.indicator (fun _ => 1) U
        ∂(Measure.pi fun _ : Site l × Axis => haar) := by
      rw [lintegral_const_mul _ (measurable_const.indicator hV)]
      congr 1
      exact (lintegral_indicator_one hV).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro U
      dsimp only
      by_cases hU : U ∈ V
      · rw [Set.indicator_of_mem hU, mul_one]
        have hg (e : Site l × Axis) : gaugeAct (temporalFrame U) U e ∈ B := by
          by_cases he : e.2 ≠ timeAxis ∨ siteTime e.1 + 1 = l.val
          · exact hU (⟨e, he⟩ : TemporalFreeLink l)
          · obtain ⟨haxis, ht⟩ := nonFree_time_axis e he
            have eqe : e = (e.1, timeAxis) := Prod.ext rfl haxis
            rw [eqe, temporalFrame_fixed U e.1 ht]
            exact hB1
        have heq : wilsonEnergy (gaugeAct (temporalFrame U) U) = wilsonEnergy U :=
          Finset.sum_congr rfl fun p _ => plaqEnergy_gauge p.1 p.2 (temporalFrame U) U
        have hE : wilsonEnergy U ≤ M := heq ▸ henergy _ hg
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr hβ)))
      · simp [Set.indicator_of_notMem hU]


end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.temporalFrame_free_prior_mass
#print axioms Foundations.Substitutions.WilsonTick.wilsonPartition_temporal_lower
