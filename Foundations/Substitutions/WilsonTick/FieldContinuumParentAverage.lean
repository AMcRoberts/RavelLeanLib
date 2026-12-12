import Foundations.Substitutions.WilsonTick.FieldContinuumMatchedParents

/-! Disintegrate the symmetric Wilson match at the source leaf.
The resulting parent average uses the two true Gibbs marginals,
so a small conditional partition at one particular leaf does not
produce a separate worst-case cost. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open scoped Quaternion

noncomputable section

variable {a : Axis} {n : Side}

private theorem circle_prior_leaf_split (t : Per n)
    (f : Circle SUtwo a n → ℝ) (hf : Continuous f) :
    (∫ F, f F ∂spread n SUtwo a) =
      ∫ x : Leaf SUtwo a n, ∫ F, f (replaceLeaf F t x) ∂spread n SUtwo a ∂trans n SUtwo a := by
  let U := fun p : Circle SUtwo a n × Leaf SUtwo a n => replaceLeaf p.1 t p.2
  have hU := circle_refresh_leaf_preserving (a := a) (n := n) t
  have uc : Continuous U := by
    apply continuous_pi
    intro j
    change Continuous (fun p : Circle SUtwo a n × Leaf SUtwo a n => replaceLeaf p.1 t p.2 j)
    by_cases hj : j = t
    · subst j
      simpa only [replaceLeaf,Function.update_self] using
        (continuous_snd.prodMk (continuous_snd.comp ((continuous_apply t).comp continuous_fst)) :
          Continuous (fun p : Circle SUtwo a n × Leaf SUtwo a n => (p.2,(p.1 t).2)))
    · simpa only [replaceLeaf,Function.update_of_ne hj,Function.comp_def] using
        ((continuous_apply j).comp continuous_fst :
          Continuous (fun p : Circle SUtwo a n × Leaf SUtwo a n => p.1 j))
  have int := (hf.comp uc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := (spread n SUtwo a).prod (trans n SUtwo a))
  have mapEq : (∫ p, f (U p) ∂((spread n SUtwo a).prod (trans n SUtwo a))) =
      ∫ F, f F ∂spread n SUtwo a := by
    have m : AEStronglyMeasurable f (((spread n SUtwo a).prod (trans n SUtwo a)).map U) := by
      rw [hU.map_eq]
      exact hf.aestronglyMeasurable
    rw [← integral_map hU.measurable.aemeasurable m, hU.map_eq]
  have : SFinite (spread n SUtwo a) := by
    unfold spread layerLaw
    infer_instance
  exact mapEq.symm.trans (integral_prod_symm _ int)

/-- Density of the true source marginal of the original Wilson law. -/
def circleSourceDensity (β : ℝ) (t : Per n) (x : Leaf SUtwo a n) : ℝ :=
  (∫ F, circleHeldWeight β t x F ∂spread n SUtwo a) / partition SUtwo n β

private theorem circle_source_density_mass (β : ℝ) (t : Per n) :
    ∫ x, circleSourceDensity β t x ∂trans n SUtwo a = 1 := by
  unfold circleSourceDensity
  rw [integral_div]
  have c : Continuous (circleGibbsDensity (n := n) (a := a) β) :=
    ((bare_cont β).comp (chain_cont a)).div_const _
  have eq := circle_prior_leaf_split t _ c
  unfold circleGibbsDensity at eq
  simp_rw [integral_div] at eq
  have norm : ∫ F, bare β (chain a F) ∂spread n SUtwo a = partition SUtwo n β := by
    have pres := chain_volume (n := n) (G := SUtwo) a
    have m : AEStronglyMeasurable (bare β : Config SUtwo n → ℝ)
        ((spread n SUtwo a).map (chain a)) := by
      rw [pres.map_eq]
      exact (bare_cont β).aestronglyMeasurable
    rw [← integral_map pres.measurable.aemeasurable m,pres.map_eq]
    rfl
  rw [norm,div_self (partition_pos β).ne'] at eq
  exact eq.symm

private theorem circle_source_density_nonneg (β : ℝ) (t : Per n) (x : Leaf SUtwo a n) :
    0 ≤ circleSourceDensity β t x :=
  div_nonneg (integral_nonneg fun F => (bare_pos β (chain a (replaceLeaf F t x))).le)
    (partition_pos β).le

private theorem held_density_factor (β : ℝ) (t : Per n) (x : Leaf SUtwo a n)
    (F : Circle SUtwo a n) :
    circleGibbsDensity β (replaceLeaf F t x) = circleSourceDensity β t x * circleHeldDensity β t x F := by
  let Z := partition SUtwo n β
  let u := ∫ G, circleHeldWeight β t x G ∂spread n SUtwo a
  let W := circleHeldWeight β t x F
  have up : 0 < u := circle_held_partition_pos β t x
  have zp : 0 < Z := partition_pos β
  change W/Z = (u/Z)*(W/u)
  field_simp [up.ne',zp.ne']

private theorem circle_parametric_integral (f : Leaf SUtwo a n → Circle SUtwo a n → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ F, f x F ∂spread n SUtwo a) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := spread n SUtwo a) hf isCompact_univ)

private theorem source_density_cont (β : ℝ) (t : Per n) :
    Continuous (circleSourceDensity (a := a) (n := n) β t) := by
  have hc : Continuous (fun p : Leaf SUtwo a n × Circle SUtwo a n =>
      circleHeldWeight β t p.1 p.2) :=
    ((bare_cont β).comp (chain_cont a)).comp (circle_replace_leaf_joint_cont t)
  exact (circle_parametric_integral (fun x F => circleHeldWeight β t x F) hc).div_const _

private theorem held_density_joint_cont (β : ℝ) (t : Per n) :
    Continuous (fun p : Leaf SUtwo a n × Circle SUtwo a n => circleHeldDensity β t p.1 p.2) := by
  have hc : Continuous (fun p : Leaf SUtwo a n × Circle SUtwo a n =>
      circleHeldWeight β t p.1 p.2) :=
    ((bare_cont β).comp (chain_cont a)).comp (circle_replace_leaf_joint_cont t)
  have hc' := circle_parametric_integral (fun x F => circleHeldWeight β t x F) hc
  exact hc.div (hc'.comp continuous_fst) (fun p => (circle_held_partition_pos β t p.1).ne')

theorem circle_rotated_source_average_mass (β : ℝ) (t : Per n) (g : Leaf SUtwo a n) :
    (∫ x, (circleSourceDensity β t (bridgeRotateLeaf g x) +
      circleSourceDensity β t (bridgeRotateLeaf g⁻¹ x))/2 ∂trans n SUtwo a) = 1 := by
  let m := circleSourceDensity (a := a) (n := n) β t
  let ν := trans n SUtwo a
  have mc : Continuous m := source_density_cont β t
  have pres (g : Leaf SUtwo a n) : (∫ x, m (bridgeRotateLeaf g x) ∂ν) = 1 := by
    have h := bridge_rotate_leaf_preserving g
    have m' : AEStronglyMeasurable m (ν.map (bridgeRotateLeaf g)) := by
      rw [h.map_eq]
      exact mc.aestronglyMeasurable
    rw [← integral_map h.measurable.aemeasurable m',h.map_eq]
    exact circle_source_density_mass β t
  have mi (g : Leaf SUtwo a n) : Integrable (fun x => m (bridgeRotateLeaf g x)) ν :=
    (bridge_rotate_leaf_preserving g).integrable_comp_of_integrable
      (mc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change (∫ x, (m (bridgeRotateLeaf g x)+m (bridgeRotateLeaf g⁻¹ x))/2 ∂ν) = 1
  rw [integral_div,integral_add (mi g) (mi g⁻¹),pres,pres]
  norm_num

/-- The common mass of the two conditioned exterior laws, computed
in their consistently rotated free-leaf coordinates. -/
def rotatedConditionalOverlap (β : ℝ) (t : Per n) (g : Leaf SUtwo a n)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (x : Leaf SUtwo a n) : ℝ :=
  ∫ F, min
    (circleHeldDensity β t (bridgeRotateLeaf g x) (circleRotateByThread r F))
    (circleHeldDensity β t (bridgeRotateLeaf g⁻¹ x) (circleRotateByThread (fun u => (r u)⁻¹) F))
    ∂spread n SUtwo a

set_option maxHeartbeats 650000 in
/-- The symmetric action estimate gives an averaged matching loss
for the prescribed rotated parents under their exact source marginals.
The bound is for the two conditioned rows, rather than a selected
set of unconditioned histories. -/
theorem circle_symmetric_conditioned_parent_match
    {β B : ℝ} (hβ : 0 ≤ β) (t : Per n) (g : Leaf SUtwo a n)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (held : ∀ u, r u t = g)
    (cells : ∀ F : Circle SUtwo a n, let R := r (fun i => (F i).2)
      ∀ i e, Commute (R i e) (temporalRotationAtSource (F i).2 (R (i+1)) e))
    (budget : ∀ F : Circle SUtwo a n, circleSymmetricBudget (r (fun i => (F i).2)) F ≤ B) :
    Real.exp (-(β*B))/4 ≤
      ∫ x, ((circleSourceDensity β t (bridgeRotateLeaf g x) +
          circleSourceDensity β t (bridgeRotateLeaf g⁻¹ x))/2) *
        rotatedConditionalOverlap β t g r x ∂trans n SUtwo a := by
  let μ := spread n SUtwo a
  let ν := trans n SUtwo a
  let Z := partition SUtwo n β
  let T := circleRotateByThread r
  let I := circleRotateByThread (fun u => (r u)⁻¹)
  let p := fun F => circleGibbsDensity β (T F)
  let q := fun F => circleGibbsDensity β (I F)
  let u := fun x => circleSourceDensity β t (bridgeRotateLeaf g x)
  let v := fun x => circleSourceDensity β t (bridgeRotateLeaf g⁻¹ x)
  let b := fun x (F : Circle SUtwo a n) => circleHeldDensity β t (bridgeRotateLeaf g x) (T F)
  let c := fun x (F : Circle SUtwo a n) => circleHeldDensity β t (bridgeRotateLeaf g⁻¹ x) (I F)
  let common := fun x => ∫ F, min (b x F) (c x F) ∂μ
  have pC : Continuous p := (((bare_cont β).comp (chain_cont a)).div_const Z).comp
    (circle_rotate_by_thread_continuous r hr)
  have qC : Continuous q := (((bare_cont β).comp (chain_cont a)).div_const Z).comp
    (circle_rotate_by_thread_continuous _ hr.inv)
  have global := circle_symmetric_gibbs_match hβ r hr cells budget
  change Real.exp (-(β*B))/2 ≤ ∫ F, min (p F) (q F) ∂μ at global
  rw [circle_prior_leaf_split t _ (pC.min qC)] at global
  have pHeld (x : Leaf SUtwo a n) (F : Circle SUtwo a n) :
      p (replaceLeaf F t x) = u x * b x F := by
    have e := circle_rotate_replace_leaf r F t x (bridgeRotateLeaf g x)
      (fun U e => by rw [held]; rfl)
    change circleGibbsDensity β (T (replaceLeaf F t x)) = _
    rw [show T (replaceLeaf F t x) = replaceLeaf (T F) t (bridgeRotateLeaf g x) from e]
    exact held_density_factor β t (bridgeRotateLeaf g x) (T F)
  have qHeld (x : Leaf SUtwo a n) (F : Circle SUtwo a n) :
      q (replaceLeaf F t x) = v x * c x F := by
    have e := circle_rotate_replace_leaf (fun U => (r U)⁻¹) F t x (bridgeRotateLeaf g⁻¹ x)
      (fun U e => by change ((r U t)⁻¹) e * x e = _; rw [held]; rfl)
    change circleGibbsDensity β (I (replaceLeaf F t x)) = _
    rw [show I (replaceLeaf F t x) = replaceLeaf (I F) t (bridgeRotateLeaf g⁻¹ x) from e]
    exact held_density_factor β t (bridgeRotateLeaf g⁻¹ x) (I F)
  have Tcont := circle_rotate_by_thread_continuous r hr
  have Icont := circle_rotate_by_thread_continuous _ hr.inv
  have leftCont : Continuous (bridgeRotateLeaf g) := by
    apply continuous_pi
    intro e
    exact continuous_const.mul (continuous_apply e)
  have rightCont : Continuous (bridgeRotateLeaf g⁻¹) := by
    apply continuous_pi
    intro e
    exact continuous_const.mul (continuous_apply e)
  have uc : Continuous u := (source_density_cont β t).comp leftCont
  have vc : Continuous v := (source_density_cont β t).comp rightCont
  have bl (p : Leaf SUtwo a n × Circle SUtwo a n) :
      b p.1 p.2 = circleHeldDensity β t (bridgeRotateLeaf g p.1) (T p.2) := rfl
  have br (p : Leaf SUtwo a n × Circle SUtwo a n) :
      c p.1 p.2 = circleHeldDensity β t (bridgeRotateLeaf g⁻¹ p.1) (I p.2) := rfl
  have u1 : Continuous (fun p : Leaf SUtwo a n × Circle SUtwo a n =>
      (bridgeRotateLeaf g p.1,T p.2)) := (leftCont.comp continuous_fst).prodMk (Tcont.comp continuous_snd)
  have v1 : Continuous (fun p : Leaf SUtwo a n × Circle SUtwo a n =>
      (bridgeRotateLeaf g⁻¹ p.1,I p.2)) := (rightCont.comp continuous_fst).prodMk (Icont.comp continuous_snd)
  have bc : Continuous (Function.uncurry b) :=
    ((held_density_joint_cont (a := a) (n := n) β t).comp u1).congr bl
  have cc : Continuous (Function.uncurry c) :=
    ((held_density_joint_cont (a := a) (n := n) β t).comp v1).congr br
  have commonC : Continuous common :=
    circle_parametric_integral _ (bc.min cc)
  have cmp (x : Leaf SUtwo a n) :
      (∫ F, min (p (replaceLeaf F t x)) (q (replaceLeaf F t x)) ∂μ) ≤
        (u x+v x)*common x := by
    simp_rw [pHeld,qHeld]
    unfold common
    rw [← integral_const_mul]
    have bt : Continuous (b x) := bc.curry_right (x := x)
    have ct : Continuous (c x) := cc.curry_right (x := x)
    have int (f : Circle SUtwo a n → ℝ) (hf : Continuous f) : Integrable f μ :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have low : Integrable (fun F => min (u x*b x F) (v x*c x F)) μ :=
      int _ ((bt.const_mul (u x)).min (ct.const_mul (v x)))
    have high : Integrable (fun F => (u x+v x)*min (b x F) (c x F)) μ :=
      int _ ((bt.min ct).const_mul (u x+v x))
    apply integral_mono low high
    intro F
    change min (u x*b x F) (v x*c x F) ≤ (u x+v x)*min (b x F) (c x F)
    have u0 : 0 ≤ u x := circle_source_density_nonneg β t _
    have v0 : 0 ≤ v x := circle_source_density_nonneg β t _
    have b0 : 0 ≤ b x F := div_nonneg (bare_pos β _).le
      (circle_held_partition_pos β t _).le
    have c0 : 0 ≤ c x F := div_nonneg (bare_pos β _).le
      (circle_held_partition_pos β t _).le
    rcases le_total (b x F) (c x F) with e | e
    · rw [min_eq_left e]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right v0) b0)
    · rw [min_eq_right e]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left u0) c0)
  let D := fun x => ∫ F, min (p (replaceLeaf F t x)) (q (replaceLeaf F t x)) ∂μ
  have dC : Continuous D :=
    circle_parametric_integral _ ((pC.min qC).comp (circle_replace_leaf_joint_cont t))
  have int (f : Leaf SUtwo a n → ℝ) (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have result := global.trans (integral_mono (int _ dC) (int _ ((uc.add vc).mul commonC)) cmp)
  change Real.exp (-(β*B))/4 ≤ ∫ x, ((u x+v x)/2)*common x ∂ν
  simp_rw [div_mul_eq_mul_div,integral_div]
  change Real.exp (-(β*B))/4 ≤ (∫ x, (u x+v x)*common x ∂ν)/2
  change Real.exp (-(β*B))/2 ≤ ∫ x, (u x+v x)*common x ∂ν at result
  linarith only [result]

end
end Foundations.Substitutions.WilsonTick
