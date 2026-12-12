import Foundations.Substitutions.WilsonTick.FieldContinuumClassCoverage
import Foundations.Substitutions.WilsonTick.FieldContinuumThermalContacts
import Foundations.Substitutions.WilsonTick.CovSplit
import Foundations.Substitutions.WilsonTick.FrontierMatch

/-! Thermal anchors for the conditional Wilson sweep on a realized history. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Orient Bridge
open Sphere (σ)
open Foundations.Spectral.MatchedExchange (normalized normalized_match_lower)
open scoped Quaternion

noncomputable section

private theorem thermal_cap_mass_all (c : ℍ[ℝ]) (hc : ‖c‖ = 1)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    let K := max 1 κ
    Real.exp (-2) * (r^2 * Real.exp (-1) / 128) ≤
      ∫ v : S3 in {v | K * (1-inner ℝ (v : ℍ[ℝ]) c) ≤ r},
        normalized σ (fun w : S3 => κ * inner ℝ (w : ℍ[ℝ]) c) v ∂σ := by
  intro K
  let f := fun w : S3 => K * inner ℝ (w : ℍ[ℝ]) c
  let g := fun w : S3 => κ * inner ℝ (w : ℍ[ℝ]) c
  let C := {v : S3 | K * (1-inner ℝ (v : ℍ[ℝ]) c) ≤ r}
  have fc : Continuous f := (continuous_subtype_val.inner continuous_const).const_mul _
  have gc : Continuous g := (continuous_subtype_val.inner continuous_const).const_mul _
  have int (h : S3 → ℝ) (ch : Continuous h) : Integrable h σ :=
    ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have zp (h : S3 → ℝ) (ch : Continuous h) : 0 < ∫ v, Real.exp (h v) ∂σ := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
      (int _ (Real.continuous_exp.comp ch))).mpr
    rw [show Function.support (fun v => Real.exp (h v)) = Set.univ from
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne']
    exact ENNReal.toReal_pos_iff.mp σ_univ_pos |>.1
  have close (v : S3) : |f v-g v| ≤ 1 := by
    have hi : |inner ℝ (v : ℍ[ℝ]) c| ≤ 1 := by
      simpa only [show ‖(v : ℍ[ℝ])‖ = 1 by simp, hc, one_mul] using
        abs_real_inner_le_norm (v : ℍ[ℝ]) c
    have hd : 0 ≤ K-κ := sub_nonneg.mpr (le_max_right _ _)
    have hb : K-κ ≤ 1 := by
      exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    change |K * _ - κ * _| ≤ _
    rw [← sub_mul, abs_mul, abs_of_nonneg hd]
    exact mul_le_one₀ hb (abs_nonneg _) hi
  have pt (v : S3) : Real.exp (-2) * normalized σ f v ≤ normalized σ g v := by
    have h := (normalized_match_lower σ f g 1
      (int _ (Real.continuous_exp.comp fc)) (int _ (Real.continuous_exp.comp gc))
      (zp f fc) (zp g gc) close v).trans (min_le_right _ _)
    simpa only [mul_one] using h
  have h := staple_small_thermal_cap_mass c hc (le_max_left 1 κ) hr hr₁
  have cf : Continuous (normalized σ f) := (Real.continuous_exp.comp fc).div_const _
  have cg : Continuous (normalized σ g) := (Real.continuous_exp.comp gc).div_const _
  have le : (∫ v in C, Real.exp (-2) * normalized σ f v ∂σ) ≤
      ∫ v in C, normalized σ g v ∂σ :=
    integral_mono ((int _ (cf.const_mul _)).integrableOn) (int _ cg).integrableOn pt
  rw [integral_const_mul] at le
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans le

variable {a : Axis} {n : Side}

/-- The marginal of the spatial pass is the existing single-link
physical bridge row with every other middle link retained. -/
theorem bridge_class_link_physical_row (F : Circle SUtwo a n) (t : Per n)
    (β : ℝ) (c : Flat a × (Flat a → Fin 3))
    (e : Tile a n) (he : bridgeCellClass e = c) (u : SUtwo.El) :
    let Y := (F (t+1)).1
    let s := endSignal (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2
    bridgeClassLinkDensity β s c Y e u = physicalBridgeLinkRow β F t e u := by
  classical
  intro Y s
  let b := threadedMiddle β (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2
  have splice (V : Leaf SUtwo a n) : joinAt {e} V Y = Function.update Y e (V e) := by
    funext d
    by_cases h : d=e <;> simp [joinAt, h, Function.update_of_ne]
  have norm : eliminateMiddle {e} b Y =
      ∫ v, b (Function.update Y e v) ∂SUtwo.probHaar := by
    unfold eliminateMiddle
    simp_rw [splice]
    let g := fun v => b (Function.update Y e v)
    have gc : Continuous g := by
      change Continuous (fun v => threadedMiddle β (F t).1 (F (t+1+1)).1
        (F t).2 (F (t+1)).2 (Function.update Y e v))
      simp_rw [threaded_middle_normalized]
      unfold normalized
      exact ((Real.continuous_exp.comp (middle_score_cont β s)).comp
        (continuous_const.update e continuous_id)).div_const _
    have h := measurePreserving_eval (fun _ : Tile a n => SUtwo.probHaar) e
    have em : AEStronglyMeasurable g ((Slice.trans n SUtwo a).map (Function.eval e)) := by
      rw [show (Slice.trans n SUtwo a).map (Function.eval e) = SUtwo.probHaar from h.map_eq]
      exact gc.aestronglyMeasurable
    calc
      _ = ∫ v, g v ∂(Slice.trans n SUtwo a).map (Function.eval e) :=
        (integral_map h.measurable.aemeasurable em).symm
      _ = _ := by rw [show (Slice.trans n SUtwo a).map (Function.eval e) = SUtwo.probHaar from h.map_eq]
  simp only [bridgeClassLinkDensity, if_pos he]
  rw [← threaded_middle_cell_law β (F t).1 (F (t+1+1)).1 Y (F t).2 (F (t+1)).2,
    splice, Function.update_self]
  change b (Function.update Y e u) / eliminateMiddle {e} b Y = _
  rw [norm]
  rfl

/-- The one-link marginal agrees with the normalized Wilson weight
of editing that link in the realized circle. -/
theorem bridge_class_link_from_circle (F : Circle SUtwo a n) (t : Per n)
    (ht : (1 : Per n) ≠ 0) (β : ℝ) (c : Flat a × (Flat a → Fin 3))
    (e : Tile a n) (he : bridgeCellClass e = c) (u : SUtwo.El) :
    let Y := (F (t+1)).1
    let s := endSignal (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2
    let W := chain a F
    let l : Edge (Site n) := (plane a (t+1) e.1,e.2.val)
    bridgeClassLinkDensity β s c Y e u =
      bare β (Function.update W l u) /
        ∫ v, bare β (Function.update W l v) ∂SUtwo.probHaar :=
  (bridge_class_link_physical_row F t β c e he u).trans
    (bridge_link_wilson_density F t ht β e u)

theorem frontier_score_center (β : ℝ) (W : Config SUtwo n) (l : Edge (Site n)) (v : S3) :
    frontierScore β W l v =
      (β * ‖sq W l‖) * inner ℝ (v : ℍ[ℝ]) (cS3 l W : ℍ[ℝ]) := by
  unfold frontierScore
  by_cases hs : sq W l = 0
  · simp [hs]
  · have nz : ‖sq W l‖ ≠ 0 := (norm_pos_iff.mpr hs).ne'
    simp only [cS3,dif_neg hs,cq,inner_smul_right]
    field_simp

/-- The exact bridge link law in sphere coordinates. The Haar surface
normalization is independent of the history. -/
theorem bridge_class_link_sphere (hn : 2 ≤ n.val)
    (F : Circle SUtwo a n) (t : Per n)
    (β : ℝ) (c : Flat a × (Flat a → Fin 3)) (e : Tile a n)
    (he : bridgeCellClass e = c) (v : S3) :
    let Y := (F (t+1)).1
    let s := endSignal (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2
    let W := chain a F
    let l : Edge (Site n) := (plane a (t+1) e.1,e.2.val)
    bridgeClassLinkDensity β s c Y e (Φ v) =
      (σ Set.univ).toReal * normalized σ (frontierScore β W l) v :=
  (bridge_class_link_physical_row F t β c e he (Φ v)).trans
    (physical_bridge_link_row_sphere hn β F t e v)

/-- The anchor uses the thermal radius for strong staples and the
same fixed reference radius for weak staples. -/
def wilsonLinkAnchor {n : Side} (β r : ℝ) (W : Config SUtwo n) (l : Edge (Site n)) :
    Set SUtwo.El :=
  {u | max 1 (β * ‖sq W l‖) * (1-inner ℝ (lift u : ℍ[ℝ]) (cS3 l W : ℍ[ℝ])) ≤ r}

/-- A uniform fraction of the actual conditional marginal lands in
the canonical anchor set, including at weak and zero staples. -/
theorem wilson_class_anchor_mass (hn : 2 ≤ n.val)
    (F : Circle SUtwo a n) (t : Per n) (_ht : (1 : Per n) ≠ 0)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (hr₁ : r ≤ 1)
    (c : Flat a × (Flat a → Fin 3)) (e : Tile a n) (he : bridgeCellClass e = c) :
    let Y := (F (t+1)).1
    let s := endSignal (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2
    let W := chain a F
    let l : Edge (Site n) := (plane a (t+1) e.1,e.2.val)
    Real.exp (-2) * (r^2 * Real.exp (-1) / 128) ≤
      ((bridgeClassCoordinateLaw β s c Y e) (wilsonLinkAnchor β r W l)).toReal := by
  classical
  intro Y s W l
  let C := wilsonLinkAnchor β r W l
  let κ := β * ‖sq W l‖
  let b := (cS3 l W : ℍ[ℝ])
  let D := {v : S3 | max 1 κ * (1-inner ℝ (v : ℍ[ℝ]) b) ≤ r}
  let g := fun v : S3 => κ * inner ℝ (v : ℍ[ℝ]) b
  let H := (σ Set.univ).toReal
  let ρ := bridgeClassLinkDensity β s c Y e
  have kp : 0 ≤ κ := mul_nonneg hβ (norm_nonneg _)
  have hb : ‖b‖ = 1 := by unfold b; simp
  have raw (v : S3) : ρ (Φ v) = H * normalized σ g v := by
    have h := bridge_class_link_sphere hn F t β c e he v
    have eq : frontierScore β W l = g := funext (frontier_score_center β W l)
    change ρ (Φ v) = H * normalized σ (frontierScore β W l) v at h
    simpa only [eq] using h
  have c₀ : Continuous (fun u : SUtwo.El => max 1 κ *
      (1-inner ℝ (lift u : ℍ[ℝ]) b)) :=
    (continuous_const.sub (((continuous_subtype_val.comp lift_cont).inner continuous_const)
      : Continuous (fun u : SUtwo.El => inner ℝ (lift u : ℍ[ℝ]) b))).const_mul _
  have c₁ : Continuous (fun v : S3 => max 1 κ * (1-inner ℝ (v : ℍ[ℝ]) b)) :=
    (continuous_const.sub (continuous_subtype_val.inner continuous_const)).const_mul _
  have cC : MeasurableSet C := measurableSet_le c₀.measurable measurable_const
  have cD : MeasurableSet D := measurableSet_le c₁.measurable measurable_const
  have rC : Continuous ρ := by
    change Continuous (bridgeClassLinkDensity β s c Y e)
    have eq : bridgeClassLinkDensity β s c Y e = fun u =>
        middleCellLaw β s {e} Y (Function.update Y e u) := by
      funext u
      simp [bridgeClassLinkDensity, he]
    rw [eq]
    exact (middle_cell_law_continuous β s {e} Y).comp
      (continuous_const.update e continuous_id)
  have rn (u : SUtwo.El) : 0 ≤ ρ u := by
    change 0 ≤ bridgeClassLinkDensity β s c Y e u
    simpa only [bridgeClassLinkDensity, if_pos he] using
      middle_cell_law_nonneg β s {e} Y (Function.update Y e u)
  have mass : ((bridgeClassCoordinateLaw β s c Y e) C).toReal =
      ∫ v in D, normalized σ g v ∂σ := by
    rw [bridgeClassCoordinateLaw, withDensity_apply _ cC]
    change (∫⁻ u in C, ENNReal.ofReal (ρ u) ∂SUtwo.probHaar).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (rC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
      (Eventually.of_forall rn), ENNReal.toReal_ofReal (integral_nonneg rn),
      ← integral_indicator cC, haar_integral]
    have ind (v : S3) : C.indicator ρ (Φ v) = H * D.indicator (normalized σ g) v := by
      have iffC : Φ v ∈ C ↔ v ∈ D := by simp [C, D, wilsonLinkAnchor, κ, b, lift_Φ]
      by_cases hv : v ∈ D
      · rw [Set.indicator_of_mem (iffC.mpr hv), Set.indicator_of_mem hv, raw]
      · rw [Set.indicator_of_notMem (fun h => hv (iffC.mp h)),
          Set.indicator_of_notMem hv, mul_zero]
    simp_rw [ind, integral_const_mul, integral_indicator cD]
    rw [← mul_assoc, inv_mul_cancel₀ σ_univ_pos.ne', one_mul]
  rw [mass]
  exact thermal_cap_mass_all b hb kp hr hr₁

/-- The exact sweep admits uniform thermal anchors on every realized
history. The replacement retains at least this fraction of the complete
conditional prediction loss. -/
theorem wilson_thermal_anchors_pay_sweep (hn : 2 ≤ n.val)
    (F : Circle SUtwo a n) (t : Per n) (ht : (1 : Per n) ≠ 0)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (hr₁ : r ≤ 1)
    (c : Flat a × (Flat a → Fin 3)) (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) :
    let Y := (F (t+1)).1
    let s := endSignal (F t).1 (F (t+1+1)).1 (F t).2 (F (t+1)).2
    let W := chain a F
    let cap := fun e : Tile a n =>
      wilsonLinkAnchor β r W (plane a (t+1) e.1,e.2.val)
    (Real.exp (-2) * (r^2 * Real.exp (-1) / 128) / 2) *
      bridgeClassSweepLoss β s c Y f ≤ bridgeClassAnchorSweepLoss β s c Y f cap := by
  intro Y s W cap
  exact bridge_class_anchors_pay_variance β s c Y f cf cap
    (fun e he => wilson_class_anchor_mass hn F t ht hβ hr hr₁ c e he)


/-- Realize every bridge proposal at its native three slices. The other
slices do not enter the conditional density at the middle cut. -/
def wilsonBridgeCircle (x : Leaf SUtwo a n) (q : WilsonBridgeAux a n) (Y : Leaf SUtwo a n) :
    Circle SUtwo a n :=
  fun t => if t = 0 then (x,q.2.1) else if t = 1 then (Y,q.2.2)
    else if t = 1+1 then (q.1,1) else (1,1)

private theorem bridge_circle_ne (hn : 3 ≤ n.val) :
    (1 : Per n) ≠ 0 ∧ (1+1 : Per n) ≠ 0 ∧ (1+1 : Per n) ≠ 1 := by
  have v₁ : (1 : Per n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have v₂ : (1+1 : Per n).val = 2 := by
    rw [show (1+1 : Per n) = ((2 : ℕ) : ZMod n.val) by norm_num,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have v₀ : (0 : Per n).val = 0 := ZMod.val_zero
  refine ⟨?_,?_,?_⟩ <;> intro he <;> have hv := congrArg ZMod.val he <;> omega

/-- The canonical anchors pay a fixed fraction for every proposal and
exterior of the actual transfer row. This uses the native three-slice
realization, including its sampled temporal threads. -/
theorem wilson_bridge_thermal_anchors_pay_sweep (hn : 3 ≤ n.val)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (hr₁ : r ≤ 1)
    (c : Flat a × (Flat a → Fin 3)) (f : Leaf SUtwo a n → ℝ) (cf : Continuous f)
    (x : Leaf SUtwo a n) (q : WilsonBridgeAux a n) (Y : Leaf SUtwo a n) :
    let s := endSignal x q.1 q.2.1 q.2.2
    let W := chain a (wilsonBridgeCircle x q Y)
    let cap := fun e : Tile a n => wilsonLinkAnchor β r W (plane a 1 e.1,e.2.val)
    (Real.exp (-2) * (r^2 * Real.exp (-1) / 128) / 2) *
      bridgeClassSweepLoss β s c Y f ≤ bridgeClassAnchorSweepLoss β s c Y f cap := by
  rcases bridge_circle_ne hn with ⟨h₁,h₂,h₃⟩
  let F := wilsonBridgeCircle x q Y
  have F₀ : F 0 = (x,q.2.1) := by simp [F,wilsonBridgeCircle]
  have F₁ : F 1 = (Y,q.2.2) := by simp [F,wilsonBridgeCircle,h₁]
  have F₂ : F (1+1) = (q.1,1) := by simp [F,wilsonBridgeCircle,h₂,h₃]
  have e := wilson_thermal_anchors_pay_sweep (a := a) (n := n)
    (by omega) F 0 h₁ hβ hr hr₁ c f cf
  simpa only [zero_add,F₀,F₁,F₂] using e


end
end Foundations.Substitutions.WilsonTick
