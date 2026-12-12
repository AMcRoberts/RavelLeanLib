import Foundations.Substitutions.WilsonTick.FieldContinuumSymmetricRotation

/-! Matching loss within a window can be charged with its exterior
held fixed. Separated windows retain one another's failure factors,
which are then charged successively under the original Gibbs law. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion

noncomputable section

variable {a : Axis} {n : Side}

theorem circle_rotate_thread_comp
    (r s : WilsonThreadHistory a n → WilsonLeafHistory a n) (F : Circle SUtwo a n) :
    circleRotateByThread r (circleRotateByThread s F) =
      circleRotateByThread (fun U => r U * s U) F := by
  funext t
  apply Prod.ext
  · funext e
    simp only [circleRotateByThread,circleRotate,bridgeRotateLeaf,Pi.mul_apply,mul_assoc]
  · rfl

theorem circle_inverse_rotation_cancel
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (F : Circle SUtwo a n) :
    circleRotateByThread (fun U => (r U)⁻¹) (circleRotateByThread r F) = F := by
  rw [circle_rotate_thread_comp]
  simp only [inv_mul_cancel]
  funext t
  apply Prod.ext
  · funext e
    simp [circleRotateByThread,circleRotate,bridgeRotateLeaf]
  · rfl

def circleMatchAcceptance (β : ℝ) (r : WilsonThreadHistory a n → WilsonLeafHistory a n)
    (F : Circle SUtwo a n) : ℝ :=
  let I := circleRotateByThread (fun U => (r U)⁻¹)
  min 1 (Real.exp (-(β*(energy (chain a (I (I F))) - energy (chain a F)))))

theorem circle_match_acceptance_nonneg (β : ℝ)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (F : Circle SUtwo a n) :
    0 ≤ circleMatchAcceptance β r F :=
  le_min zero_le_one (Real.exp_pos _).le

theorem circle_match_acceptance_le_one (β : ℝ)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (F : Circle SUtwo a n) :
    circleMatchAcceptance β r F ≤ 1 := min_le_left _ _

private theorem circle_match_acceptance_cont (β : ℝ)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r) :
    Continuous (circleMatchAcceptance β r) := by
  have h := circle_rotate_by_thread_continuous _ hr.inv
  have e : Continuous (fun F : Circle SUtwo a n => energy (chain a F)) :=
    energy_cont.comp (chain_cont a)
  exact continuous_const.min (Real.continuous_exp.comp
    (continuous_const.mul ((e.comp (h.comp h)).sub e)).neg)

private theorem circle_match_acceptance_density (β : ℝ)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (F : Circle SUtwo a n) :
    circleGibbsDensity β F * circleMatchAcceptance β r F =
      min (circleGibbsDensity β F)
        (circleGibbsDensity β (circleRotateByThread (fun U => (r U)⁻¹)
          (circleRotateByThread (fun U => (r U)⁻¹) F))) := by
  let I := circleRotateByThread (fun U => (r U)⁻¹)
  let p := circleGibbsDensity (n := n) (a := a) β
  have p0 : 0 ≤ p F := div_nonneg (bare_pos β _).le (partition_pos β).le
  change p F * min 1 _ = min (p F) (p (I (I F)))
  rw [mul_min_of_nonneg _ _ p0,mul_one]
  congr 1
  unfold p circleGibbsDensity bare
  rw [div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

private theorem circle_cont_bm {f : Circle SUtwo a n → ℝ} (hf : Continuous f) : BM f := by
  obtain ⟨C,hC⟩ := (isCompact_univ.image hf.abs).bddAbove
  exact ⟨hf.measurable,C,fun F => hC ⟨F,Set.mem_univ _,rfl⟩⟩

private theorem circle_gibbs_cont (β : ℝ) :
    Continuous (circleGibbsDensity (a := a) (n := n) β) :=
  ((bare_cont β).comp (chain_cont a)).div_const _

/-- The normalized common-child acceptance loses a fixed part of
any weight retained by this window. Here the weight can be a
measurable exterior event or an earlier history factor. -/
theorem circle_match_acceptance_from_action {β D : ℝ} (hβ : 0 ≤ β)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (action : ∀ F : Circle SUtwo a n, let R := r (fun i => (F i).2)
      energy (chain a (circleRotate R F)) + energy (chain a (circleRotate R⁻¹ F)) -
        2*energy (chain a F) ≤ D)
    (w : Circle SUtwo a n → ℝ) (hw : BM w) (w0 : ∀ F, 0 ≤ w F)
    (plusFixed : ∀ F, w (circleRotateByThread r F) = w F)
    (minusFixed : ∀ F, w (circleRotateByThread (fun U => (r U)⁻¹) F) = w F) :
    let μ := spread n SUtwo a
    let p := circleGibbsDensity (n := n) (a := a) β
    (∫ F, (w F*p F)*(1-circleMatchAcceptance β r F) ∂μ) ≤
      (1-Real.exp (-(β*D))/2)*(∫ F, w F*p F ∂μ) := by
  intro μ p
  let I := circleRotateByThread (fun U => (r U)⁻¹)
  let P := circleRotateByThread r
  let acc := circleMatchAcceptance β r
  let g := fun F => w F * min (p F) (p (I (I F)))
  have pC := circle_gibbs_cont (n := n) (a := a) β
  have iC := circle_rotate_by_thread_continuous _ hr.inv
  have gM : Measurable g := hw.1.mul ((pC.min (pC.comp (iC.comp iC))).measurable)
  have pres := circle_rotate_preserving r hr.measurable
  have hm : AEStronglyMeasurable g (μ.map P) := by
    rw [pres.map_eq]
    exact gM.aestronglyMeasurable
  have eq : (∫ F, g F ∂μ) = ∫ F, w F * min (p (P F)) (p (I F)) ∂μ := by
    have eqM : μ.map P = μ := pres.map_eq
    calc
      _ = ∫ F, g F ∂(μ.map P) := by rw [eqM]
      _ = ∫ F, g (P F) ∂μ := integral_map pres.measurable.aemeasurable hm
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun F => by
          change w (P F) * min (p (P F)) (p (I (I (P F)))) = _
          rw [show w (P F) = w F from plusFixed F,
            show I (P F) = F from circle_inverse_rotation_cancel r F]
  have good := circle_symmetric_weighted_gibbs_from_action hβ r hr action w hw w0 plusFixed minusFixed
  change (Real.exp (-(β*D))/2)*(∫ F, w F*p F ∂μ) ≤
    ∫ F, min (w F*p (P F)) (w F*p (I F)) ∂μ at good
  simp_rw [← mul_min_of_nonneg _ _ (w0 _)] at good
  rw [← eq] at good
  have e (F) : (w F*p F)*(1-acc F) = w F*p F-g F := by
    rw [mul_sub,mul_one,mul_assoc,circle_match_acceptance_density]
  have iP := (hw.mul (circle_cont_bm pC)).int (μ := μ)
  have iG := (hw.mul (circle_cont_bm (pC.min (pC.comp (iC.comp iC))))).int (μ := μ)
  change (∫ F, (w F*p F)*(1-acc F) ∂μ) ≤ _
  simp_rw [e]
  rw [integral_sub (f := fun F => w F*p F) (g := g) iP iG]
  linarith only [good]


private theorem rotate_leaf_one (X : Leaf SUtwo a n) : bridgeRotateLeaf 1 X = X := by
  funext e
  simp [bridgeRotateLeaf]

/-- The normalized common-child acceptance loses a fixed part of
any weight retained by this window. Here the weight can be a
measurable exterior event or an earlier history factor. -/
theorem circle_match_acceptance_weighted {β D : ℝ} (hβ : 0 ≤ β)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (cells : ∀ F : Circle SUtwo a n, let R := r (fun i => (F i).2)
      ∀ i e, Commute (R i e) (temporalRotationAtSource (F i).2 (R (i+1)) e))
    (budget : ∀ F : Circle SUtwo a n, circleSymmetricBudget (r (fun i => (F i).2)) F ≤ D)
    (w : Circle SUtwo a n → ℝ) (hw : BM w) (w0 : ∀ F, 0 ≤ w F)
    (plusFixed : ∀ F, w (circleRotateByThread r F) = w F)
    (minusFixed : ∀ F, w (circleRotateByThread (fun U => (r U)⁻¹) F) = w F) :
    let μ := spread n SUtwo a
    let p := circleGibbsDensity (n := n) (a := a) β
    (∫ F, (w F*p F)*(1-circleMatchAcceptance β r F) ∂μ) ≤
      (1-Real.exp (-(β*D))/2)*(∫ F, w F*p F ∂μ) := by
  exact circle_match_acceptance_from_action hβ r hr
    (fun F => (circle_symmetric_action_bound _ F (cells F)).trans (budget F))
    w hw w0 plusFixed minusFixed

/-- Every temporal plaquette touching the first window avoids the
second window. There is one untouched layer between the changes. -/
def circleWindowsSeparated (W V : Set (Per n)) : Prop :=
  ∀ t, (t ∈ W ∨ t+1 ∈ W) → t ∉ V ∧ t+1 ∉ V

theorem circle_rotation_cost_remote
    (r s : WilsonThreadHistory a n → WilsonLeafHistory a n) (W V : Set (Per n))
    (rSupport : ∀ U t, t ∉ W → r U t = 1)
    (sSupport : ∀ U t, t ∉ V → s U t = 1)
    (apart : circleWindowsSeparated W V) (F : Circle SUtwo a n) :
    energy (chain a (circleRotateByThread r (circleRotateByThread s F))) -
        energy (chain a (circleRotateByThread s F)) =
      energy (chain a (circleRotateByThread r F)) - energy (chain a F) := by
  rw [Slice.total,Slice.total,Slice.total,Slice.total,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  let U := fun i : Per n => (F i).2
  by_cases h : t ∈ W ∨ t+1 ∈ W
  · obtain ⟨a₀,a₁⟩ := apart t h
    simp only [circleRotateByThread,circleRotate]
    rw [show s U t = 1 from sSupport U t a₀,
      show s U (t+1) = 1 from sSupport U (t+1) a₁]
    simp only [rotate_leaf_one]
  · have h₀ : t ∉ W := fun x => h (Or.inl x)
    have h₁ : t+1 ∉ W := fun x => h (Or.inr x)
    simp only [circleRotateByThread,circleRotate]
    rw [show r U t = 1 from rSupport U t h₀,show r U (t+1) = 1 from rSupport U (t+1) h₁]
    simp only [rotate_leaf_one,sub_self]

/-- Rotating a separated window cannot alter the acceptance of this
one. This is an identity in the original Wilson plaquette action. -/
theorem circle_match_acceptance_remote (β : ℝ)
    (r s : WilsonThreadHistory a n → WilsonLeafHistory a n) (W V : Set (Per n))
    (rSupport : ∀ U t, t ∉ W → r U t = 1)
    (sSupport : ∀ U t, t ∉ V → s U t = 1)
    (apart : circleWindowsSeparated W V) (F : Circle SUtwo a n) :
    circleMatchAcceptance β r (circleRotateByThread s F) = circleMatchAcceptance β r F := by
  let inv := fun U => (r U)⁻¹
  let sq := fun U => inv U * inv U
  have supp (U) (t) (notMem : t ∉ W) : sq U t = 1 := by
    simp [sq,inv,rSupport U t notMem]
  have e (H : Circle SUtwo a n) : circleMatchAcceptance β r H =
      min 1 (Real.exp (-(β*(energy (chain a (circleRotateByThread sq H)) -
        energy (chain a H))))) := by
    unfold circleMatchAcceptance
    change min 1 (Real.exp (-(β*(energy (chain a (circleRotateByThread inv (circleRotateByThread inv H))) -
      energy (chain a H))))) = _
    rw [circle_rotate_thread_comp]
  rw [e,e,circle_rotation_cost_remote sq s W V supp sSupport apart F]

/-- Each cut charges the prior failure weights that its rotation
retains. Geometric separation supplies the retention identities. -/
theorem circle_retained_match_failure_from_action {ι : Type*} {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι)
    (r : ι → WilsonThreadHistory a n → WilsonLeafHistory a n)
    (hc : ∀ i, Continuous (r i))
    (keep : ∀ i j, i ≠ j → ∀ F, circleMatchAcceptance β (r j) (circleRotateByThread (r i) F) =
      circleMatchAcceptance β (r j) F)
    (keepInv : ∀ i j, i ≠ j → ∀ F, circleMatchAcceptance β (r j)
      (circleRotateByThread (fun U => (r i U)⁻¹) F) = circleMatchAcceptance β (r j) F)
    (D : ι → ℝ) (Dnonneg : ∀ i, 0 ≤ D i)
    (action : ∀ i (F : Circle SUtwo a n), let R := r i (fun t => (F t).2)
      energy (chain a (circleRotate R F)) + energy (chain a (circleRotate R⁻¹ F)) -
        2*energy (chain a F) ≤ D i) :
    let μ := spread n SUtwo a
    let p := circleGibbsDensity (n := n) (a := a) β
    (∫ F, p F * ∏ i ∈ s, (1-circleMatchAcceptance β (r i) F) ∂μ) ≤
      (∏ i ∈ s, (1-Real.exp (-(β*D i))/2)) * ∫ F, p F ∂μ := by
  classical
  intro μ p
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    let w := fun F : Circle SUtwo a n => ∏ j ∈ s, (1-circleMatchAcceptance β (r j) F)
    have wC : Continuous w := continuous_finsetProd _ fun j _ =>
      continuous_const.sub (circle_match_acceptance_cont β (r j) (hc j))
    have w0 (F) : 0 ≤ w F :=
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (circle_match_acceptance_le_one β (r j) F)
    have M (j) (hj : j ∈ s) : j ≠ i := fun e => ni (e ▸ hj)
    have fixed (F) : w (circleRotateByThread (r i) F) = w F := by
      unfold w
      exact Finset.prod_congr rfl (fun j hj => by
        rw [keep i j (Ne.symm (M j hj)) F])
    have fixed' (F) : w (circleRotateByThread (fun U => (r i U)⁻¹) F) = w F := by
      unfold w
      apply Finset.prod_congr rfl
      intro j hj
      exact congrArg (1-·) (keepInv i j (Ne.symm (M j hj)) F)
    have loss := circle_match_acceptance_from_action hβ (r i) (hc i) (action i)
      w (circle_cont_bm wC) w0 fixed fixed'
    have D0 := Dnonneg i
    have good0 : 0 ≤ 1-Real.exp (-(β*D i))/2 := by
      have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ D0))
      linarith
    simp_rw [Finset.prod_insert ni]
    have loss' : (∫ F, p F * ((1-circleMatchAcceptance β (r i) F)*w F) ∂μ) ≤
        (1-Real.exp (-(β*D i))/2)*∫ F, p F*w F ∂μ := by
      convert loss using 1
      · apply integral_congr_ae
        exact Eventually.of_forall fun F => by ring
      · congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun F => by ring
    exact loss'.trans ((mul_le_mul_of_nonneg_left ih good0).trans_eq (by ring))



set_option maxHeartbeats 650000 in
/-- Every selected match pays on the complete retained exterior.
The failure factors multiply with any bounded weight fixed by the
edits, including indicators of exterior events. -/
theorem circle_retained_weighted_failure_from_action {ι : Type*} {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι)
    (r : ι → WilsonThreadHistory a n → WilsonLeafHistory a n)
    (hc : ∀ i, Continuous (r i))
    (keep : ∀ i j, i ≠ j → ∀ F, circleMatchAcceptance β (r j) (circleRotateByThread (r i) F) =
      circleMatchAcceptance β (r j) F)
    (keepInv : ∀ i j, i ≠ j → ∀ F, circleMatchAcceptance β (r j)
      (circleRotateByThread (fun U => (r i U)⁻¹) F) = circleMatchAcceptance β (r j) F)
    (D : ι → ℝ) (Dnonneg : ∀ i, 0 ≤ D i)
    (action : ∀ i (F : Circle SUtwo a n), let R := r i (fun t => (F t).2)
      energy (chain a (circleRotate R F)) + energy (chain a (circleRotate R⁻¹ F)) -
        2*energy (chain a F) ≤ D i)
    (weight : Circle SUtwo a n → ℝ) (wb : BM weight) (w0 : ∀ F, 0 ≤ weight F)
    (wp : ∀ i ∈ s, ∀ F, weight (circleRotateByThread (r i) F) = weight F)
    (wm : ∀ i ∈ s, ∀ F, weight (circleRotateByThread (fun U => (r i U)⁻¹) F) = weight F) :
    let μ := spread n SUtwo a
    let p := circleGibbsDensity (n := n) (a := a) β
    (∫ F, p F * weight F * ∏ i ∈ s, (1-circleMatchAcceptance β (r i) F) ∂μ) ≤
      (∏ i ∈ s, (1-Real.exp (-(β*D i))/2)) * ∫ F, p F * weight F ∂μ := by
  classical
  intro μ p
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    let q := fun F : Circle SUtwo a n => ∏ j ∈ s, (1-circleMatchAcceptance β (r j) F)
    let w := fun F => weight F * q F
    have qC : Continuous q := continuous_finsetProd _ fun j _ =>
      continuous_const.sub (circle_match_acceptance_cont β (r j) (hc j))
    have wn (F) : 0 ≤ w F :=
      mul_nonneg (w0 F) (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (circle_match_acceptance_le_one β (r j) F))
    have ne (j) (hj : j ∈ s) : i ≠ j := fun e => ni (e.symm ▸ hj)
    have fixed (F : Circle SUtwo a n) : w (circleRotateByThread (r i) F) = w F := by
      unfold w q
      rw [wp i (Finset.mem_insert_self _ _)]
      exact congrArg (fun z : ℝ => weight F * z)
        (Finset.prod_congr rfl (fun j hj => by rw [keep i j (ne j hj) F]))
    have fixed' (F : Circle SUtwo a n) :
        w (circleRotateByThread (fun U => (r i U)⁻¹) F) = w F := by
      unfold w q
      rw [wm i (Finset.mem_insert_self _ _)]
      exact congrArg (fun z : ℝ => weight F * z)
        (Finset.prod_congr rfl (fun j hj => by rw [keepInv i j (ne j hj) F]))
    have bm : BM w := wb.mul (circle_cont_bm qC)
    have loss := circle_match_acceptance_from_action hβ (r i) (hc i) (action i)
      w bm wn fixed fixed'
    have good0 : 0 ≤ 1-Real.exp (-(β*D i))/2 := by
      have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (Dnonneg i)))
      linarith
    simp_rw [Finset.prod_insert ni]
    have loss' : (∫ F, p F * weight F * ((1-circleMatchAcceptance β (r i) F)*q F) ∂μ) ≤
        (1-Real.exp (-(β*D i))/2)*∫ F, p F*weight F*q F ∂μ := by
      convert loss using 1
      · apply integral_congr_ae
        exact Eventually.of_forall fun F => by unfold w; ring
      · congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun F => by unfold w; ring
    have old := ih (fun j hj => wp j (Finset.mem_insert_of_mem hj))
      (fun j hj => wm j (Finset.mem_insert_of_mem hj))
    exact loss'.trans ((mul_le_mul_of_nonneg_left old good0).trans_eq (by ring))

/-- Each cut charges the prior failure weights that its rotation
retains. Geometric separation supplies the retention identities. -/
theorem circle_retained_match_failure_product {ι : Type*} {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι)
    (r : ι → WilsonThreadHistory a n → WilsonLeafHistory a n)
    (hc : ∀ i, Continuous (r i))
    (keep : ∀ i j, i ≠ j → ∀ F, circleMatchAcceptance β (r j) (circleRotateByThread (r i) F) =
      circleMatchAcceptance β (r j) F)
    (keepInv : ∀ i j, i ≠ j → ∀ F, circleMatchAcceptance β (r j)
      (circleRotateByThread (fun U => (r i U)⁻¹) F) = circleMatchAcceptance β (r j) F)
    (D : ι → ℝ)
    (cells : ∀ i (F : Circle SUtwo a n), let R := r i (fun t => (F t).2)
      ∀ t e, Commute (R t e) (temporalRotationAtSource (F t).2 (R (t+1)) e))
    (budget : ∀ i (F : Circle SUtwo a n), circleSymmetricBudget (r i (fun t => (F t).2)) F ≤ D i) :
    let μ := spread n SUtwo a
    let p := circleGibbsDensity (n := n) (a := a) β
    (∫ F, p F * ∏ i ∈ s, (1-circleMatchAcceptance β (r i) F) ∂μ) ≤
      (∏ i ∈ s, (1-Real.exp (-(β*D i))/2)) * ∫ F, p F ∂μ := by
  exact circle_retained_match_failure_from_action hβ s r hc keep keepInv D
    (fun i => (show 0 ≤ circleSymmetricBudget
      (r i (fun t => ((1 : Circle SUtwo a n) t).2)) 1 by
        unfold circleSymmetricBudget
        positivity).trans (budget i 1))
    (fun i F => (circle_symmetric_action_bound _ F (cells i F)).trans (budget i F))

/-- The loss factors from separated windows multiply under the
original Gibbs law. Each cut is charged with the earlier failure
weights already present. -/
theorem circle_separated_window_failure_product {ι : Type*} {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι) (W : ι → Set (Per n))
    (r : ι → WilsonThreadHistory a n → WilsonLeafHistory a n)
    (hc : ∀ i, Continuous (r i))
    (support : ∀ i U t, t ∉ W i → r i U t = 1)
    (apart : ∀ i j, i ≠ j → circleWindowsSeparated (W i) (W j))
    (D : ι → ℝ)
    (cells : ∀ i (F : Circle SUtwo a n), let R := r i (fun t => (F t).2)
      ∀ t e, Commute (R t e) (temporalRotationAtSource (F t).2 (R (t+1)) e))
    (budget : ∀ i (F : Circle SUtwo a n), circleSymmetricBudget (r i (fun t => (F t).2)) F ≤ D i) :
    let μ := spread n SUtwo a
    let p := circleGibbsDensity (n := n) (a := a) β
    (∫ F, p F * ∏ i ∈ s, (1-circleMatchAcceptance β (r i) F) ∂μ) ≤
      (∏ i ∈ s, (1-Real.exp (-(β*D i))/2)) * ∫ F, p F ∂μ := by
  apply circle_retained_match_failure_product hβ s r hc
  · intro i j hij F
    exact circle_match_acceptance_remote β (r j) (r i) (W j) (W i)
      (support j) (support i) (apart j i hij.symm) F
  · intro i j hij F
    exact circle_match_acceptance_remote β (r j) (fun U => (r i U)⁻¹) (W j) (W i)
      (support j) (fun U t notMem => by simp [support i U t notMem])
      (apart j i hij.symm) F
  · exact cells
  · exact budget

/-- The explicit tent rotations give an additive lower bound on the
logarithm of matching loss over separated time windows. Each term
uses its own geometric action budget. -/
theorem circle_separated_tents_no_match {ι : Type*} (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι) (mark : ι → Per n) (width : ι → ℕ) (pos : ∀ i, 0 < width i)
    (lo : ∀ i, width i ≤ (mark i).val) (hi : ∀ i, (mark i).val+width i < n.val)
    (g : ι → Leaf SUtwo a n)
    (close : ∀ i e, ‖(Orient.lift (g i e * ((1 : Leaf SUtwo a n) e)⁻¹) : ℍ[ℝ])-1‖ ≤ 1/2)
    (apart : ∀ i j, i ≠ j → circleWindowsSeparated (n := n)
      {t | |(t.val : ℝ)-(mark i).val| < width i} {t | |(t.val : ℝ)-(mark j).val| < width j}) :
    let r := fun i => circleCollarRotation 1 (g i) (mark i)
      (circleTentProfile (mark i) (width i) (pos i)) (close i)
    let D := fun i => circleTentEditBudget 1 (g i) (mark i) (width i) (pos i)
    (∫ F, ∏ i ∈ s, (1-circleMatchAcceptance β (r i) F) ∂circleGibbsLaw a n β) ≤
      Real.exp (-(∑ i ∈ s, Real.exp (-(β*D i))/2)) := by
  intro r D
  let W := fun i => {t : Per n | |(t.val : ℝ)-(mark i).val| < width i}
  have hr (i) : Continuous (r i) := circle_collar_rotation_continuous 1 (g i) (mark i) _ (close i)
  have sup (i U t) (notMem : t ∉ W i) : r i U t = 1 := by
    funext e
    exact circle_collar_rotation_zero 1 (g i) (mark i) _ (close i) U t
      (circle_tent_zero (mark i) t (width i) (pos i) (le_of_not_gt notMem)) e
  have comm (i) (F : Circle SUtwo a n) (t' e) :
      Commute (r i (fun j => (F j).2) t' e)
        (temporalRotationAtSource (F t').2 (r i (fun j => (F j).2) (t'+1)) e) :=
    circle_tent_temporal_commutation hn 1 (g i) (mark i) (width i) (pos i)
      (lo i) (hi i) (close i) (fun j => (F j).2) t' e
  have bound (i) (F : Circle SUtwo a n) :
      circleSymmetricBudget (r i (fun t' => (F t').2)) F ≤ D i :=
    circle_tent_budget_le hn 1 (g i) (mark i) (width i) (pos i) (lo i) (hi i) (close i) F
  have prod := circle_separated_window_failure_product hβ s W r hr sup apart D comm bound
  let p := circleGibbsDensity (a := a) (n := n) β
  have norm : ∫ F, p F ∂spread n SUtwo a = 1 := circle_gibbs_density_mass β
  change (∫ F, p F * ∏ i ∈ s, (1-circleMatchAcceptance β (r i) F) ∂spread n SUtwo a) ≤
    (∏ i ∈ s, (1-Real.exp (-(β*D i))/2)) * ∫ F, p F ∂spread n SUtwo a at prod
  rw [norm,mul_one] at prod
  have pc : Continuous p := circle_gibbs_cont β
  have p0 (F) : 0 ≤ p F := div_nonneg (bare_pos β _).le (partition_pos β).le
  unfold circleGibbsLaw
  rw [integral_withDensity_eq_integral_toReal_smul pc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e (F) : (ENNReal.ofReal (p F)).toReal • (∏ i ∈ s, (1-circleMatchAcceptance β (r i) F)) =
      p F * ∏ i ∈ s, (1-circleMatchAcceptance β (r i) F) := by
    rw [ENNReal.toReal_ofReal (p0 F),smul_eq_mul]
  simp_rw [e]
  refine prod.trans ?_
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    have D0 : 0 ≤ D i := by unfold D circleTentEditBudget; positivity
    have exp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ D0))
    linarith
  · intro i _
    linarith only [Real.add_one_le_exp (-(Real.exp (-(β*D i))/2))]


/-- A parent record can choose its own return rotation. Each type is
charged on its own Gibbs mass, and the loss is summed with no
cardinality penalty. -/
theorem circle_type_selected_match {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {β D : ℝ} (hβ : 0 ≤ β)
    (type : Circle SUtwo a n → ι) (typeM : Measurable type)
    (r : ι → WilsonThreadHistory a n → WilsonLeafHistory a n)
    (hc : ∀ i, Continuous (r i))
    (cells : ∀ i (F : Circle SUtwo a n), let R := r i (fun t => (F t).2)
      ∀ t e, Commute (R t e) (temporalRotationAtSource (F t).2 (R (t+1)) e))
    (budget : ∀ i (F : Circle SUtwo a n), circleSymmetricBudget (r i (fun t => (F t).2)) F ≤ D)
    (plusType : ∀ i F, (type (circleRotateByThread (r i) F) = i) ↔ type F = i)
    (minusType : ∀ i F, (type (circleRotateByThread (fun U => (r i U)⁻¹) F) = i) ↔ type F = i)
    (w : Circle SUtwo a n → ℝ) (hw : BM w) (w0 : ∀ F, 0 ≤ w F)
    (plusWeight : ∀ i F, w (circleRotateByThread (r i) F) = w F)
    (minusWeight : ∀ i F, w (circleRotateByThread (fun U => (r i U)⁻¹) F) = w F) :
    let μ := spread n SUtwo a
    let p := circleGibbsDensity (n := n) (a := a) β
    (∫ F, w F*p F*(1-circleMatchAcceptance β (r (type F)) F) ∂μ) ≤
      (1-Real.exp (-(β*D))/2) * (∫ F, w F*p F ∂μ) := by
  classical
  intro μ p
  let q := 1-Real.exp (-(β*D))/2
  let w' := fun i F => if type F = i then w F else 0
  let mass := fun i F => w' i F * p F
  let failure := fun i F => mass i F * (1-circleMatchAcceptance β (r i) F)
  have w'BM (i) : BM (w' i) := by
    obtain ⟨C,hC⟩ := hw.2
    have m : MeasurableSet {F | type F = i} := typeM (measurableSet_singleton i)
    refine ⟨hw.1.piecewise m measurable_const,max C 0,?_⟩
    intro F
    by_cases e : type F = i
    · exact (show |w' i F| ≤ C by simpa only [w',if_pos e] using hC F).trans (le_max_left _ _)
    · simp [w',e]
  have each (i) : (∫ F, failure i F ∂μ) ≤ q * ∫ F, mass i F ∂μ := by
    apply circle_match_acceptance_weighted hβ (r i) (hc i) (cells i) (budget i)
      (w' i) (w'BM i)
    · intro F
      by_cases e : type F = i <;> simp [w',e,w0]
    · intro F
      simp only [w',plusType,plusWeight]
    · intro F
      simp only [w',minusType,minusWeight]
  have massBM (i) : BM (mass i) := (w'BM i).mul (circle_cont_bm (circle_gibbs_cont β))
  have failureBM (i) : BM (failure i) := (massBM i).mul
    ((BM.const (1:ℝ)).sub (circle_cont_bm (circle_match_acceptance_cont β (r i) (hc i))))
  have mass_eq (F) : (∑ i : ι, mass i F) = w F*p F := by
    rw [Finset.sum_eq_single (type F)]
    · simp [mass,w']
    · intro i _ hi
      simp [mass,w',Ne.symm hi]
    · simp
  have failure_eq (F) : (∑ i : ι, failure i F) =
      w F*p F*(1-circleMatchAcceptance β (r (type F)) F) := by
    rw [Finset.sum_eq_single (type F)]
    · simp [failure,mass,w']
    · intro i _ hi
      simp [failure,mass,w',Ne.symm hi]
    · simp
  simp_rw [← failure_eq,← mass_eq]
  rw [integral_finsetSum _ (fun i _ => (failureBM i).int),
    integral_finsetSum _ (fun i _ => (massBM i).int),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => each i

end
end Foundations.Substitutions.WilsonTick
