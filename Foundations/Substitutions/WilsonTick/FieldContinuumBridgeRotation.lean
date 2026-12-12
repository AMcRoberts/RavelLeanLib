import Foundations.Substitutions.WilsonTick.FieldContinuumPhysicalOverlap

/-! A relative rotation of two source leaves can be transported through
both temporal threads. The kinetic scores then agree exactly. The
conditional likelihood changes only through the spatial potential. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Orient Bridge
open scoped Quaternion

noncomputable section

variable {n : Side} {a : Axis}

def bridgeRelativeRotation (x w : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    Leaf SUtwo a n :=
  fun e => repaint a w u⁻¹ e * (repaint a x u⁻¹ e)⁻¹

def bridgeRotateLeaf (r y : Leaf SUtwo a n) : Leaf SUtwo a n := fun e => r e * y e

/-- Pull the rotation at the middle cut through the outgoing thread
to the far leaf. -/
def bridgeRotateFar (r : Leaf SUtwo a n) (v : Thread SUtwo a n)
    (z : Leaf SUtwo a n) : Leaf SUtwo a n :=
  fun e => (v e.1)⁻¹ * r e * v e.1 * z e

theorem repaint_bridge_rotate_far (r : Leaf SUtwo a n) (v : Thread SUtwo a n)
    (z : Leaf SUtwo a n) (e : Tile a n) :
    repaint a (bridgeRotateFar r v z) v e = r e * repaint a z v e := by
  simp only [repaint,bridgeRotateFar]
  group

theorem bridge_rotation_aligns_signal (x w z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) (e : Tile a n) :
    let r := bridgeRelativeRotation x w u
    endSignal w (bridgeRotateFar r v z) u v e =
      (lift (r e) : ℍ[ℝ]) * endSignal x z u v e := by
  intro r
  have sz : r e * repaint a x u⁻¹ e = repaint a w u⁻¹ e := by
    unfold r bridgeRelativeRotation
    group
  rw [endSignal,repaint_bridge_rotate_far,← sz]
  simp only [endSignal,lift_mul,mul_add]

theorem bridge_rotate_leaf_preserving (r : Leaf SUtwo a n) :
    MeasurePreserving (bridgeRotateLeaf r) (trans n SUtwo a) (trans n SUtwo a) := by
  unfold Slice.trans
  exact measurePreserving_pi _ _
    (f := fun e (x : SUtwo.El) => r e * x)
    (fun e => by simpa using SUtwo.preserve_two_sided (r e) 1)

theorem bridge_rotate_far_preserving (r : Leaf SUtwo a n) (v : Thread SUtwo a n) :
    MeasurePreserving (bridgeRotateFar r v) (trans n SUtwo a) (trans n SUtwo a) :=
  bridge_rotate_leaf_preserving (fun e => (v e.1)⁻¹ * r e * v e.1)

/-- Change the far proposal while retaining both sampled threads. -/
def bridgeRotateProposal (x w : Leaf SUtwo a n)
    (q : Leaf SUtwo a n × Thread SUtwo a n × Thread SUtwo a n) :
    Leaf SUtwo a n × Thread SUtwo a n × Thread SUtwo a n :=
  (bridgeRotateFar (bridgeRelativeRotation x w q.2.1) q.2.2 q.1,q.2)

theorem bridge_rotate_proposal_preserving (x w : Leaf SUtwo a n) :
    let τ := (threads n SUtwo a).prod (threads n SUtwo a)
    let ν := (trans n SUtwo a).prod τ
    MeasurePreserving (bridgeRotateProposal x w) ν ν := by
  intro τ ν
  let U := Thread SUtwo a n × Thread SUtwo a n
  let μ := trans n SUtwo a
  let rotation := fun (uv : U) z => bridgeRotateFar (bridgeRelativeRotation x w uv.1) uv.2 z
  have mr : Measurable (Function.uncurry rotation) := by
    apply measurable_pi_lambda
    intro e
    change Measurable (fun q : U × Leaf SUtwo a n =>
      (q.1.2 e.1)⁻¹ *
        (repaint a w q.1.1⁻¹ e * (repaint a x q.1.1⁻¹ e)⁻¹) * q.1.2 e.1 * q.2 e)
    have mv : Measurable (fun q : U × Leaf SUtwo a n => q.1.2 e.1) :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    have mu (y : Leaf SUtwo a n) : Measurable (fun q : U × Leaf SUtwo a n =>
        repaint a y q.1.1⁻¹ e) := by
      have eval (i : Row a n) : Measurable (fun q : U × Leaf SUtwo a n => q.1.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
      simp only [repaint,Pi.inv_apply,inv_inv]
      exact ((eval _).inv.mul measurable_const).mul (eval _)
    exact (((mv.inv.mul ((mu w).mul (mu x).inv)).mul mv).mul
      ((measurable_pi_apply e).comp measurable_snd))
  have shear := (MeasurePreserving.id τ).skew_product (μc := μ) (μd := μ) mr
    (Filter.Eventually.of_forall fun uv =>
      (bridge_rotate_far_preserving (bridgeRelativeRotation x w uv.1) uv.2).map_eq)
  have swap₁ : MeasurePreserving Prod.swap (μ.prod τ) (τ.prod μ) :=
    Measure.measurePreserving_swap
  have swap₂ : MeasurePreserving Prod.swap (τ.prod μ) (μ.prod τ) :=
    Measure.measurePreserving_swap
  exact swap₂.comp (shear.comp swap₁)

/-- In the rotated bridge the entire temporal force is unchanged.
The relative action at the middle leaf is exactly spatial. -/
theorem bridge_rotation_middle_score (β : ℝ) (x w y z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) :
    let r := bridgeRelativeRotation x w u
    middleScore β (endSignal w (bridgeRotateFar r v z) u v) (bridgeRotateLeaf r y) =
      middleScore β (endSignal x z u v) y -
        β * (potential a (bridgeRotateLeaf r y) - potential a y) := by
  intro r
  have kin :
      (∑ e, inner ℝ (lift (bridgeRotateLeaf r y e) : ℍ[ℝ])
        (endSignal w (bridgeRotateFar r v z) u v e)) =
      ∑ e, inner ℝ (lift (y e) : ℍ[ℝ]) (endSignal x z u v e) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [bridge_rotation_aligns_signal]
    simp only [bridgeRotateLeaf,lift_mul]
    exact inner_lmul (lift_norm _) _ _
  unfold middleScore
  rw [kin]
  ring

open Classical in
/-- The likelihood change is supported on spatial faces that read
the edited links. Every other face cancels in the actual potential. -/
theorem bridge_rotation_spatial_cost (x w y : Leaf SUtwo a n) (u : Thread SUtwo a n)
    (B : Finset (Tile a n)) (agree : ∀ e ∉ B, x e = w e) :
    let r := bridgeRelativeRotation x w u
    potential a (bridgeRotateLeaf r y) - potential a y =
      ∑ f ∈ Finset.univ.filter (touches a B),
        (SUtwo.price (smallLoop a (bridgeRotateLeaf r y) f) - SUtwo.price (smallLoop a y f)) := by
  classical
  intro r
  have unchanged (e) (he : e ∉ B) : bridgeRotateLeaf r y e = y e := by
    simp [r,bridgeRelativeRotation,bridgeRotateLeaf,repaint,agree e he]
  unfold potential
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (Finset.filter_subset _ _) (fun f _ hf => ?_)).symm
  have away : ¬ touches a B f := fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [smallLoop_agree unchanged f away,sub_self]

/-- With the Wilson price written as a squared chord, a thermal-size
rotation has a second-order action cost. This avoids the linear
Lipschitz bound in a near-flat cell. -/
theorem bridge_face_price_change (U V : SUtwo.El) :
    |SUtwo.price V - SUtwo.price U| ≤ SUtwo.price U +
      ‖(lift V : ℍ[ℝ]) - (lift U : ℍ[ℝ])‖^2 := by
  let x : ℍ[ℝ] := (lift U : ℍ[ℝ]) - 1
  let d : ℍ[ℝ] := (lift V : ℍ[ℝ]) - (lift U : ℍ[ℝ])
  have price (g : SUtwo.El) : SUtwo.price g = ‖(lift g : ℍ[ℝ]) - 1‖^2 / 2 := by
    rw [norm_sub_one_sq _ (lift_norm _)]
    have q := price_Φ (lift g)
    rw [Φ_lift] at q
    linarith only [q]
  have vx : (lift V : ℍ[ℝ]) - 1 = x+d := by unfold x d; abel
  have cross := abs_real_inner_le_norm x d
  have upper : SUtwo.price V - SUtwo.price U ≤ SUtwo.price U + ‖d‖^2 := by
    rw [price V,price U,vx]
    change ‖x+d‖^2/2 - ‖x‖^2/2 ≤ ‖x‖^2/2 + ‖d‖^2
    rw [norm_add_sq_real]
    nlinarith only [le_abs_self (inner ℝ x d),cross,sq_nonneg (‖x‖-‖d‖)]
  have lower : -(SUtwo.price U + ‖d‖^2) ≤ SUtwo.price V - SUtwo.price U := by
    nlinarith only [(SUtwo.price_range V).1,sq_nonneg ‖d‖]
  exact abs_le.mpr ⟨lower,upper⟩

/-- Young's inequality permits the curvature coefficient in the
relative action bound to be made strictly below the Gibbs coefficient. -/
theorem bridge_face_price_change_young (U V : SUtwo.El) {ε : ℝ} (hε : 0 < ε) :
    |SUtwo.price V - SUtwo.price U| ≤ ε * SUtwo.price U +
      ((1 + ε⁻¹)/2) * ‖(lift V : ℍ[ℝ]) - (lift U : ℍ[ℝ])‖^2 := by
  let x : ℍ[ℝ] := (lift U : ℍ[ℝ]) - 1
  let d : ℍ[ℝ] := (lift V : ℍ[ℝ]) - (lift U : ℍ[ℝ])
  have price (g : SUtwo.El) : SUtwo.price g = ‖(lift g : ℍ[ℝ]) - 1‖^2 / 2 := by
    rw [norm_sub_one_sq _ (lift_norm _)]
    have q := price_Φ (lift g)
    rw [Φ_lift] at q
    linarith only [q]
  have vx : (lift V : ℍ[ℝ]) - 1 = x+d := by unfold x d; abel
  have diff : SUtwo.price V - SUtwo.price U = inner ℝ x d + ‖d‖^2/2 := by
    rw [price V,price U,vx]
    change ‖x+d‖^2/2 - ‖x‖^2/2 = _
    rw [norm_add_sq_real]
    ring
  have young : ‖x‖*‖d‖ ≤ ε*(‖x‖^2/2) + ε⁻¹*(‖d‖^2/2) := by
    apply le_of_mul_le_mul_left _ hε
    have inv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    calc
      ε*(‖x‖*‖d‖) ≤ (ε*‖x‖)^2/2 + ‖d‖^2/2 := by
        nlinarith only [sq_nonneg (ε*‖x‖-‖d‖)]
      _ = _ := by linear_combination -(‖d‖^2/2)*inv
  rw [diff,price U]
  change |inner ℝ x d + ‖d‖^2/2| ≤ ε*(‖x‖^2/2) + ((1+ε⁻¹)/2)*‖d‖^2
  calc
    _ ≤ |inner ℝ x d| + |‖d‖^2/2| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg ‖d‖) (by norm_num))]
      linarith only [abs_real_inner_le_norm x d,young]

open Classical in
/-- On a near-flat patch the action of the rotated bridge is paid
by original curvature and squared chord motion on incident faces. -/
theorem bridge_rotation_thermal_action {β : ℝ} (hβ : 0 ≤ β) (x w y : Leaf SUtwo a n)
    (u : Thread SUtwo a n) (B : Finset (Tile a n)) (agree : ∀ e ∉ B, x e = w e) :
    let r := bridgeRelativeRotation x w u
    let rot := bridgeRotateLeaf r y
    β * |potential a rot - potential a y| ≤
      ∑ f ∈ Finset.univ.filter (touches a B), β *
        (SUtwo.price (smallLoop a y f) +
         ‖(lift (smallLoop a rot f) : ℍ[ℝ]) - (lift (smallLoop a y f) : ℍ[ℝ])‖^2) := by
  intro r rot
  rw [bridge_rotation_spatial_cost x w y u B agree]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
    (bridge_face_price_change (smallLoop a y f) (smallLoop a rot f)) hβ

private theorem integral_bridge_rotation (r : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (hf : Measurable f) :
    (∫ y, f (bridgeRotateLeaf r y) ∂trans n SUtwo a) = ∫ y, f y ∂trans n SUtwo a := by
  have h := bridge_rotate_leaf_preserving r
  rw [← integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf.aestronglyMeasurable),
    h.map_eq]

/-- Exact likelihood of the rotated conditional bridge. In particular,
an estimate on the spatial potential difference controls the comparison
without separately estimating every temporal link. -/
theorem bridge_rotation_likelihood (β : ℝ) (x w y z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) :
    let r := bridgeRelativeRotation x w u
    let b := threadedMiddle β x z u v
    let changeWeight := fun Y => Real.exp (-(β *
      (potential a (bridgeRotateLeaf r Y) - potential a Y)))
    threadedMiddle β w (bridgeRotateFar r v z) u v (bridgeRotateLeaf r y) =
      (b y * changeWeight y) / ∫ Y, b Y * changeWeight Y ∂trans n SUtwo a := by
  intro r b changeWeight
  let S := middleScore β (endSignal x z u v)
  let T := middleScore β (endSignal w (bridgeRotateFar r v z) u v)
  let μ := trans n SUtwo a
  have eq (Y : Leaf SUtwo a n) :
      Real.exp (T (bridgeRotateLeaf r Y)) = Real.exp (S Y) * changeWeight Y := by
    have h := bridge_rotation_middle_score β x w Y z u v
    change T (bridgeRotateLeaf r Y) = S Y - β *
      (potential a (bridgeRotateLeaf r Y) - potential a Y) at h
    rw [h,sub_eq_add_neg,Real.exp_add]
  have den : (∫ Y, Real.exp (T Y) ∂μ) = ∫ Y, Real.exp (S Y) * changeWeight Y ∂μ := by
    rw [← integral_bridge_rotation r (fun Y => Real.exp (T Y))
      (Real.continuous_exp.comp (middle_score_cont β _)).measurable]
    simp_rw [eq]
    rfl
  have old (Y : Leaf SUtwo a n) : b Y = Real.exp (S Y) / (∫ V, Real.exp (S V) ∂μ) :=
    threaded_middle_normalized β x Y z u v
  rw [threaded_middle_normalized]
  change Real.exp (T (bridgeRotateLeaf r y)) / (∫ Y, Real.exp (T Y) ∂μ) = _
  simp_rw [eq,den,old,div_mul_eq_mul_div,integral_div]
  rw [div_div_div_cancel_right₀ (middle_partition_pos β _).ne']


/-- A bidirectional likelihood moment controls the transported bridge
match. Both moments use the original bridge law and only the spatial
action change. -/
theorem bridge_rotated_overlap_of_spatial_moments (β : ℝ) (x w z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) {L : ℝ} (L0 : 0 ≤ L) :
    let r := bridgeRelativeRotation x w u
    let b := threadedMiddle β x z u v
    let d := fun Y => β * (potential a (bridgeRotateLeaf r Y) - potential a Y)
    (∫ Y, b Y * Real.exp (-d Y) ∂trans n SUtwo a) *
      (∫ Y, b Y * Real.exp (d Y) ∂trans n SUtwo a) ≤ L →
    1 / (1+L) ≤ ∫ Y, min (b Y)
      (threadedMiddle β w (bridgeRotateFar r v z) u v (bridgeRotateLeaf r Y)) ∂trans n SUtwo a := by
  intro r b d budget
  let μ := trans n SUtwo a
  let s := endSignal x z u v
  let R := fun Y => Real.exp (-d Y)
  let M := ∫ Y, b Y * R Y ∂μ
  have bLaw : ∀ Y, b Y = Real.exp (middleScore β s Y) /
      (∫ Z, Real.exp (middleScore β s Z) ∂μ) := fun Y => threaded_middle_normalized β x Y z u v
  have bC : Continuous b := by
    rw [funext bLaw]
    exact (Real.continuous_exp.comp (middle_score_cont β s)).div_const _
  have bPos (Y) : 0 < b Y := by
    rw [bLaw]
    exact div_pos (Real.exp_pos _) (middle_partition_pos β s)
  have bMass : ∫ Y, b Y ∂μ = 1 := by
    simp_rw [bLaw,integral_div]
    exact div_self (middle_partition_pos β s).ne'
  have potC : Continuous (potential a : Leaf SUtwo a n → ℝ) := by
    unfold potential
    exact continuous_finsetSum _ fun f _ => SUtwo.continuous_price.comp (small_con _ _)
  have cr : Continuous (bridgeRotateLeaf r) := by
    apply continuous_pi
    intro e
    exact continuous_const.mul (continuous_apply e)
  have dC : Continuous d := continuous_const.mul ((potC.comp cr).sub potC)
  have rC : Continuous R := Real.continuous_exp.comp dC.neg
  have integrable (g : Leaf SUtwo a n → ℝ) (h : Continuous g) : Integrable g μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iM := integrable _ (bC.mul rC)
  have posM : 0 < M := by
    apply (integral_pos_iff_support_of_nonneg
      (fun Y => (mul_pos (bPos Y) (Real.exp_pos _)).le) iM).mpr
    have full : Function.support (fun Y => b Y * R Y) = Set.univ :=
      Set.eq_univ_of_forall fun Y => (mul_pos (bPos Y) (Real.exp_pos _)).ne'
    rw [full,measure_univ]
    exact zero_lt_one
  have hi := Foundations.Spectral.MatchedExchange.overlap_of_likelihood_moments b R
    (integrable _ bC) iM (integrable _ (bC.div rC fun _ => (Real.exp_pos _).ne'))
    (fun Y => (bPos Y).le) (fun Y => Real.exp_pos _) bMass posM L0 (by
      change M * (∫ Y, b Y / Real.exp (-d Y) ∂μ) ≤ L
      simp_rw [Real.exp_neg,div_inv_eq_mul]
      exact budget)
  have likelihood (Y : Leaf SUtwo a n) :
      threadedMiddle β w (bridgeRotateFar r v z) u v (bridgeRotateLeaf r Y) =
        b Y * R Y / M := bridge_rotation_likelihood β x w Y z u v
  simp_rw [likelihood]
  exact hi


/-- When the readout uses only links outside the source edit, the
transported common mass is a common mass of the measured children.
The bound refers to the original two bridge expectations. -/
theorem bridge_rotated_match_controls_exterior_readout
    (β : ℝ) (x w z : Leaf SUtwo a n) (u v : Thread SUtwo a n)
    (B : Finset (Tile a n)) (agree : ∀ e ∉ B, x e = w e)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f)
    (exterior : ∀ Y Z : Leaf SUtwo a n, (∀ e ∉ B, Y e = Z e) → f Y = f Z)
    {lo hi L : ℝ} (bounds : ∀ Y, lo ≤ f Y ∧ f Y ≤ hi) (L0 : 0 ≤ L) :
    let r := bridgeRelativeRotation x w u
    let b := threadedMiddle β x z u v
    let c := threadedMiddle β w (bridgeRotateFar r v z) u v
    let d := fun Y => β * (potential a (bridgeRotateLeaf r Y) - potential a Y)
    (∫ Y, b Y * Real.exp (-d Y) ∂trans n SUtwo a) *
      (∫ Y, b Y * Real.exp (d Y) ∂trans n SUtwo a) ≤ L →
    |(∫ Y, c Y * f Y ∂trans n SUtwo a) - (∫ Y, b Y * f Y ∂trans n SUtwo a)| ≤
      (1 - 1/(1+L)) * (hi-lo) := by
  intro r b c d budget
  let μ := trans n SUtwo a
  let T := bridgeRotateLeaf r
  let q := fun Y => c (T Y)
  have unchanged (Y) : f (T Y) = f Y := exterior _ _ fun e he => by
    simp [T,r,bridgeRelativeRotation,bridgeRotateLeaf,repaint,agree e he]
  have law (X Z : Leaf SUtwo a n) :
      Continuous (threadedMiddle β X Z u v) ∧ (∫ Y, threadedMiddle β X Z u v Y ∂μ) = 1 := by
    let s := endSignal X Z u v
    have eq : threadedMiddle β X Z u v = fun Y =>
        Real.exp (middleScore β s Y) / (∫ Y, Real.exp (middleScore β s Y) ∂μ) :=
      funext fun Y => threaded_middle_normalized β X Y Z u v
    rw [eq]
    exact ⟨(Real.continuous_exp.comp (middle_score_cont β s)).div_const _,
      by rw [integral_div,div_self (middle_partition_pos β s).ne']⟩
  have cT : Continuous T := by
    apply continuous_pi
    intro e
    exact continuous_const.mul (continuous_apply e)
  have cb : Continuous b := (law x z).1
  have cc : Continuous c := (law w (bridgeRotateFar r v z)).1
  have cq : Continuous q := cc.comp cT
  have qone : ∫ Y, q Y ∂μ = 1 :=
    (integral_bridge_rotation r c cc.measurable).trans (law w (bridgeRotateFar r v z)).2
  have expectation : (∫ Y, q Y * f Y ∂μ) = ∫ Y, c Y * f Y ∂μ := by
    have eq := integral_bridge_rotation r (fun Y => c Y * f Y) (cc.mul cf).measurable
    change (∫ Y, q Y * f (T Y) ∂μ) = _ at eq
    simpa only [unchanged] using eq
  have int (g : Leaf SUtwo a n → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← expectation]
  exact Foundations.Spectral.MatchedExchange.oscillation_of_overlap b q f
    (int _ cb) (int _ cq) (int _ (cb.mul cf)) (int _ (cq.mul cf))
    (law x z).2 qone ((bounds 1).1.trans (bounds 1).2) bounds
    (bridge_rotated_overlap_of_spatial_moments β x w z u v L0 budget)

end
end Foundations.Substitutions.WilsonTick
