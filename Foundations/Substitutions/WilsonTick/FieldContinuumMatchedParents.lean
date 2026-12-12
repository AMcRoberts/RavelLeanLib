import Foundations.Substitutions.WilsonTick.FieldContinuumSymmetricRotation

/-! For prescribed nearby Wilson parents the two actual conditioned
laws have a common descendant measure outside the time collars.
The overlap is taken after the exact transport of the held leaf. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Orient
open scoped Quaternion ENNReal

noncomputable section

variable {a : Axis} {n : Side}

private theorem density_pullback {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    (p : X → ℝ≥0∞) (hp : Measurable p) :
    (μ.withDensity (p ∘ T)).map T = μ.withDensity p := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs,withDensity_apply _ (hT.measurable hs),withDensity_apply _ hs,
    ← lintegral_indicator (hT.measurable hs),← lintegral_indicator hs,
    ← hT.lintegral_comp (hp.indicator hs)]
  exact lintegral_congr (fun x => by
    change (T ⁻¹' s).indicator (p ∘ T) x = s.indicator p (T x)
    by_cases hx : T x ∈ s <;> simp [hx])

private theorem replace_leaf_cont (t : Per n) (x : Leaf SUtwo a n) :
    Continuous (fun F : Circle SUtwo a n => replaceLeaf F t x) := by
  apply continuous_pi
  intro i
  by_cases h : i = t
  · subst i
    simpa only [replaceLeaf,Function.update_self] using
      (continuous_const.prodMk (continuous_snd.comp (continuous_apply t)) :
        Continuous (fun F : Circle SUtwo a n => (x,(F t).2)))
  · simpa only [replaceLeaf,Function.update_of_ne h] using
      (continuous_apply i : Continuous (fun F : Circle SUtwo a n => F i))

private theorem circle_held_density_cont_mass (β : ℝ) (t : Per n) (x : Leaf SUtwo a n) :
    Continuous (circleHeldDensity β t x) ∧ (∫ F, circleHeldDensity β t x F ∂spread n SUtwo a) = 1 := by
  have hc : Continuous (circleHeldWeight β t x) :=
    ((bare_cont β).comp (chain_cont a)).comp (replace_leaf_cont t x)
  have int := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := spread n SUtwo a)
  have wpos (F : Circle SUtwo a n) : 0 < circleHeldWeight β t x F := bare_pos β _
  have pos : 0 < ∫ F, circleHeldWeight β t x F ∂spread n SUtwo a := by
    apply (integral_pos_iff_support_of_nonneg (fun F => (wpos F).le) int).mpr
    have support : Function.support (circleHeldWeight β t x) = Set.univ :=
      Set.eq_univ_of_forall fun F => (wpos F).ne'
    rw [support,measure_univ]
    exact zero_lt_one
  refine ⟨hc.div_const _, ?_⟩
  unfold circleHeldDensity
  rw [integral_div]
  exact div_self pos.ne'

/-- The exact conditional Wilson law at a prescribed spatial leaf,
on full histories with that leaf present. -/
def circleHeldLaw (β : ℝ) (t : Per n) (x : Leaf SUtwo a n) : Measure (Circle SUtwo a n) :=
  ((spread n SUtwo a).withDensity (fun F => ENNReal.ofReal (circleHeldDensity β t x F))).map
    (fun F => replaceLeaf F t x)

/-- The common measure from two rows, after alignment by a prescribed
thread-dependent rotation. -/
def heldCircleCommon (β : ℝ) (t : Per n) (x w : Leaf SUtwo a n)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) :
    Measure (Circle SUtwo a n × Circle SUtwo a n) :=
  ((spread n SUtwo a).withDensity fun F => ENNReal.ofReal
      (min (circleHeldDensity β t x F) (circleHeldDensity β t w (circleRotateByThread r F)))).map
    (fun F => (replaceLeaf F t x,replaceLeaf (circleRotateByThread r F) t w))

/-- Both accepted branches are dominated by their own original
conditional Wilson laws. The position of the prescribed leaf is kept. -/
theorem held_circle_common_marginals (β : ℝ) (t : Per n) (x w : Leaf SUtwo a n)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r) :
    (heldCircleCommon β t x w r).map Prod.fst ≤ circleHeldLaw β t x ∧
      (heldCircleCommon β t x w r).map Prod.snd ≤ circleHeldLaw β t w := by
  let μ := spread n SUtwo a
  let T := circleRotateByThread r
  let p := fun F => ENNReal.ofReal (circleHeldDensity β t x F)
  let q := fun F => ENNReal.ofReal (circleHeldDensity β t w F)
  let common := fun F => ENNReal.ofReal (min (circleHeldDensity β t x F) (circleHeldDensity β t w (T F)))
  let X := fun F => replaceLeaf F t x
  let W := fun F => replaceLeaf F t w
  let pair := fun F => (X F,W (T F))
  have hx : Continuous X := replace_leaf_cont t x
  have hw : Continuous W := replace_leaf_cont t w
  have ht : Continuous T := circle_rotate_by_thread_continuous r hr
  have hm : Measurable pair := (hx.prodMk (hw.comp ht)).measurable
  change ((μ.withDensity common).map pair).map Prod.fst ≤ (μ.withDensity p).map X ∧
    ((μ.withDensity common).map pair).map Prod.snd ≤ (μ.withDensity q).map W
  rw [Measure.map_map measurable_fst hm,Measure.map_map measurable_snd hm]
  constructor
  · exact Measure.map_mono (withDensity_mono (Eventually.of_forall fun F =>
      ENNReal.ofReal_le_ofReal (min_le_left _ _))) hx.measurable
  · change (μ.withDensity common).map (W ∘ T) ≤ (μ.withDensity q).map W
    rw [← Measure.map_map hw.measurable ht.measurable]
    apply Measure.map_mono _ hw.measurable
    refine (Measure.map_mono (withDensity_mono (Eventually.of_forall fun F =>
      ENNReal.ofReal_le_ofReal (min_le_right _ _)) :
        μ.withDensity common ≤ μ.withDensity (q ∘ T)) ht.measurable).trans_eq ?_
    exact density_pullback (circle_rotate_preserving r hr.measurable) q
      (circle_held_density_cont_mass β t w).1.measurable.ennreal_ofReal

/-- The action bound for a pinned edit is spent once. Both conditional
Gibbs densities are normalized before their common mass is measured. -/
theorem held_circle_common_mass_ge {β D : ℝ} (hβ : 0 ≤ β) (t : Per n) (x w : Leaf SUtwo a n)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (held : ∀ U e, r U t e * x e = w e)
    (action : ∀ F : Circle SUtwo a n,
      |energy (chain a (circleRotateByThread r (replaceLeaf F t x))) -
        energy (chain a (replaceLeaf F t x))| ≤ D) :
    ENNReal.ofReal (Real.exp (-2*(β*D))) ≤ (heldCircleCommon β t x w r) Set.univ := by
  let μ := spread n SUtwo a
  let T := circleRotateByThread r
  let S := fun F => -β * energy (chain a (replaceLeaf F t x))
  let H := fun F => -β * energy (chain a (replaceLeaf (T F) t w))
  have ct : Continuous T := circle_rotate_by_thread_continuous r hr
  have cs : Continuous (fun F => Real.exp (S F)) :=
    ((bare_cont β).comp (chain_cont a)).comp (replace_leaf_cont t x)
  have ch : Continuous (fun F => Real.exp (H F)) :=
    (((bare_cont β).comp (chain_cont a)).comp (replace_leaf_cont t w)).comp ct
  have integrable (f : Circle SUtwo a n → ℝ) (hf : Continuous f) :
      Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos (f : Circle SUtwo a n → ℝ) (hf : Continuous (fun F => Real.exp (f F))) :
      0 < ∫ F, Real.exp (f F) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun F => (Real.exp_pos _).le) (integrable _ hf)).mpr
    rw [show Function.support (fun F => Real.exp (f F)) = Set.univ from
      Set.eq_univ_of_forall fun F => (Real.exp_pos _).ne',measure_univ]
    exact zero_lt_one
  have den : (∫ F, Real.exp (H F) ∂μ) = ∫ F, circleHeldWeight β t w F ∂μ := by
    let a := circleHeldWeight β t w
    have mt := circle_rotate_preserving r hr.measurable
    have ma : AEStronglyMeasurable a (μ.map T) := by
      rw [mt.map_eq]
      exact (((bare_cont β).comp (chain_cont _)).comp (replace_leaf_cont t w)).aestronglyMeasurable
    change (∫ F, a (T F) ∂μ) = _
    rw [← integral_map mt.measurable.aemeasurable ma,mt.map_eq]
  have s (F) : Foundations.Spectral.MatchedExchange.normalized μ S F =
      circleHeldDensity β t x F := rfl
  have hh (F) : Foundations.Spectral.MatchedExchange.normalized μ H F =
      circleHeldDensity β t w (T F) := by
    unfold Foundations.Spectral.MatchedExchange.normalized circleHeldDensity
    rw [den]
    rfl
  have bound (F : Circle SUtwo a n) : |S F-H F| ≤ β*D := by
    have act := action F
    rw [circle_rotate_replace_leaf r F t x w held] at act
    have eq : S F-H F = β *
        (energy (chain a (replaceLeaf (T F) t w)) - energy (chain a (replaceLeaf F t x))) := by
      unfold S H
      ring
    rw [eq,abs_mul,abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left act hβ
  have point (F) : Real.exp (-2*(β*D)) * circleHeldDensity β t x F ≤
      min (circleHeldDensity β t x F) (circleHeldDensity β t w (T F)) := by
    have H := Foundations.Spectral.MatchedExchange.normalized_match_lower μ S H (β*D)
      (integrable _ cs) (integrable _ ch) (pos _ cs) (pos _ ch) bound F
    rwa [s,hh] at H
  have xp := circle_held_density_cont_mass β t x
  have wp := circle_held_density_cont_mass β t w
  have i := integral_mono (integrable _ (xp.1.const_mul (Real.exp (-2*(β*D)))))
    (integrable _ (xp.1.min (wp.1.comp ct))) point
  rw [integral_const_mul,xp.2,mul_one] at i
  have cm : Measurable (fun F => (replaceLeaf F t x, replaceLeaf (T F) t w)) :=
    ((replace_leaf_cont t x).prodMk ((replace_leaf_cont t w).comp ct)).measurable
  unfold heldCircleCommon
  rw [Measure.map_apply cm MeasurableSet.univ,Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  have pnonneg (V : Leaf SUtwo a n) (F : Circle SUtwo a n) :
      0 ≤ circleHeldDensity β t V F :=
    div_nonneg (bare_pos β _).le (integral_nonneg fun _ => (bare_pos β _).le)
  have eq := ofReal_integral_eq_lintegral_ofReal (integrable _ (xp.1.min (wp.1.comp ct)))
    (Eventually.of_forall fun F => le_min (pnonneg x F) (pnonneg w (T F)))
  exact (ENNReal.ofReal_le_ofReal i).trans_eq eq


/-- Every prescribed pair of sufficiently close source leaves matches
outside the explicit time collar. The two marginals are the Gibbs
laws conditioned on those very source leaves. -/
theorem circle_tent_prescribed_match (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) (different : x ≠ w)
    (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2) :
    let r := circleCollarRotation x w mark (circleTentProfile mark width h) close
    let Γ := heldCircleCommon β mark x w r
    Γ.map Prod.fst ≤ circleHeldLaw β mark x ∧
    Γ.map Prod.snd ≤ circleHeldLaw β mark w ∧
    ENNReal.ofReal (Real.exp (-2*(β*circleTentChordBudget x w mark width h))) ≤ Γ Set.univ ∧
    (∀ᵐ p ∂Γ, (p.1 mark).1 = x ∧ (p.2 mark).1 = w ∧ (p.1 mark).1 ≠ (p.2 mark).1) ∧
    (∀ t : Per n, (width : ℝ) ≤ |(t.val : ℝ)-mark.val| →
      ∀ᵐ p ∂Γ, p.1 t = p.2 t) := by
  intro r Γ
  let τ := circleTentProfile mark width h
  let T := circleRotateByThread r
  let φ := fun F => (replaceLeaf F mark x,replaceLeaf (T F) mark w)
  have hr := circle_collar_rotation_continuous x w mark τ close
  have hT := circle_rotate_by_thread_continuous r hr
  have hm : Measurable φ := ((replace_leaf_cont mark x).prodMk
    ((replace_leaf_cont mark w).comp hT)).measurable
  obtain ⟨left,right⟩ := held_circle_common_marginals β mark x w r hr
  refine ⟨left,right,?_,?_,?_⟩
  · apply held_circle_common_mass_ge hβ mark x w r hr
    · exact circle_collar_rotation_held x w mark τ close (circle_tent_at_mark mark width h)
    · intro F
      exact circle_tent_action_chord_bound hn x w mark width h lo hi close (replaceLeaf F mark x)
  · unfold Γ heldCircleCommon
    have eqM (V : Leaf SUtwo a n) (f : Circle SUtwo a n × Circle SUtwo a n → Leaf SUtwo a n)
        (hf : Measurable f) : MeasurableSet {p | f p = V} :=
      measurableSet_eq_fun hf measurable_const
    have hx : Measurable (fun p : Circle SUtwo a n × Circle SUtwo a n => (p.1 mark).1) :=
      measurable_fst.comp ((measurable_pi_apply mark).comp measurable_fst)
    have hw : Measurable (fun p : Circle SUtwo a n × Circle SUtwo a n => (p.2 mark).1) :=
      measurable_fst.comp ((measurable_pi_apply mark).comp measurable_snd)
    have eq : MeasurableSet {p : Circle SUtwo a n × Circle SUtwo a n |
        (p.1 mark).1 = x ∧ (p.2 mark).1 = w ∧ (p.1 mark).1 ≠ (p.2 mark).1} :=
      (eqM x _ hx).inter ((eqM w _ hw).inter (measurableSet_eq_fun hx hw).compl)
    apply (ae_map_iff hm.aemeasurable eq).mpr
    exact Eventually.of_forall fun F => by
      change (replaceLeaf F mark x mark).1 = x ∧
        (replaceLeaf (T F) mark w mark).1 = w ∧
        (replaceLeaf F mark x mark).1 ≠ (replaceLeaf (T F) mark w mark).1
      simp only [replaceLeaf,Function.update_self]
      exact ⟨trivial,trivial,different⟩
  · intro t ht
    unfold Γ heldCircleCommon
    have eq : MeasurableSet {p : Circle SUtwo a n × Circle SUtwo a n | p.1 t = p.2 t} :=
      measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_fst)
        ((measurable_pi_apply t).comp measurable_snd)
    apply (ae_map_iff hm.aemeasurable eq).mpr
    apply Eventually.of_forall
    intro F
    have ne : t ≠ mark := by
      rintro rfl
      have hp : 0 < (width : ℝ) := by exact_mod_cast h
      simp only [sub_self,abs_zero] at ht
      linarith
    change replaceLeaf F mark x t = replaceLeaf (T F) mark w t
    simp only [replaceLeaf,Function.update_of_ne ne]
    change F t = (bridgeRotateLeaf (r (fun i => (F i).2) t) (F t).1,(F t).2)
    apply Prod.ext
    · funext e
      change (F t).1 e = r (fun i => (F i).2) t e * (F t).1 e
      rw [show r (fun i => (F i).2) t e = 1 from circle_collar_rotation_zero x w mark τ close _
        t (circle_tent_zero mark t width h ht) e,one_mul]
    · rfl


abbrev CircleCollarExterior (a : Axis) (n : Side) (mark : Per n) (width : ℕ) :=
  {t : Per n // (width : ℝ) ≤ |(t.val : ℝ)-mark.val|} → Layer SUtwo a n

def circleCollarExterior (mark : Per n) (width : ℕ) (F : Circle SUtwo a n) :
    CircleCollarExterior a n mark width := fun t => F t.1

/-- The common exterior descendant is one measure dominated by both
conditioned rows. The match is simultaneous on the entire exterior. -/
theorem circle_tent_common_exterior_descendant (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) (different : x ≠ w)
    (mark : Per n) (width : ℕ) (h : 0 < width)
    (lo : width ≤ mark.val) (hi : mark.val+width < n.val)
    (close : ∀ e, ‖(lift (w e * (x e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2) :
    ∃ shared : Measure (CircleCollarExterior a n mark width),
      shared ≤ (circleHeldLaw β mark x).map (circleCollarExterior mark width) ∧
      shared ≤ (circleHeldLaw β mark w).map (circleCollarExterior mark width) ∧
      ENNReal.ofReal (Real.exp (-2*(β*circleTentChordBudget x w mark width h))) ≤ shared Set.univ := by
  let r := circleCollarRotation x w mark (circleTentProfile mark width h) close
  let Γ := heldCircleCommon β mark x w r
  let read := circleCollarExterior (a := a) mark width
  have rm : Measurable read :=
    measurable_pi_lambda _ fun t => measurable_pi_apply t.1
  have result := circle_tent_prescribed_match hn hβ x w different mark width h lo hi close
  dsimp only at result
  obtain ⟨left,right,mass,_,same⟩ := result
  have aeSame : (read ∘ Prod.fst) =ᵐ[Γ] (read ∘ Prod.snd) := by
    have hAll : ∀ᵐ p ∂Γ, ∀ t : {t : Per n // (width : ℝ) ≤ |(t.val : ℝ)-mark.val|},
        p.1 t.1 = p.2 t.1 :=
      (ae_all_iff).mpr fun t => same t.1 t.2
    filter_upwards [hAll] with p hp
    exact funext hp
  refine ⟨Γ.map (read ∘ Prod.fst),?_,?_,?_⟩
  · rw [← Measure.map_map rm measurable_fst]
    exact Measure.map_mono left rm
  · rw [Measure.map_congr aeSame,← Measure.map_map rm measurable_snd]
    exact Measure.map_mono right rm
  · rw [Measure.map_apply (rm.comp measurable_fst) MeasurableSet.univ,Set.preimage_univ]
    exact mass

end
end Foundations.Substitutions.WilsonTick
