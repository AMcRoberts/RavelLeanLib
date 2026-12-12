import Foundations.Substitutions.WilsonTick.FieldContinuumBridgeRotation

/-! Spatial rotations on a finite time cylinder inside the Wilson torus.
The rotation is chosen from the temporal threads alone. The exact
Gibbs density then pays the spatial action and the temporal mismatch
of the schedule at the cuts. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open Orient Bridge
open scoped Quaternion

noncomputable section

variable {n : Side} {a : Axis}

abbrev WilsonThreadHistory (a : Axis) (n : Side) := Per n → Thread SUtwo a n
abbrev WilsonLeafHistory (a : Axis) (n : Side) := Per n → Leaf SUtwo a n

def circleRotate (r : WilsonLeafHistory a n) (F : Circle SUtwo a n) : Circle SUtwo a n :=
  fun t => (bridgeRotateLeaf (r t) (F t).1, (F t).2)

def circleRotateByThread (r : WilsonThreadHistory a n → WilsonLeafHistory a n)
    (F : Circle SUtwo a n) : Circle SUtwo a n :=
  circleRotate (r fun t => (F t).2) F

theorem circle_rotate_preserving
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Measurable r) :
    MeasurePreserving (circleRotateByThread r) (spread n SUtwo a) (spread n SUtwo a) := by
  let L := WilsonLeafHistory a n
  let H := WilsonThreadHistory a n
  let μ := Measure.pi (fun _ : Per n => trans n SUtwo a)
  let τ := Measure.pi (fun _ : Per n => threads n SUtwo a)
  let E := MeasurableEquiv.arrowProdEquivProdArrow (Leaf SUtwo a n) (Thread SUtwo a n) (Per n)
  have split : MeasurePreserving E (spread n SUtwo a) (μ.prod τ) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  have joined := split.symm E
  let f := fun (u : H) (x : L) => fun t => bridgeRotateLeaf (r u t) (x t)
  have mf : Measurable (Function.uncurry f) := by
    apply measurable_pi_lambda
    intro t
    apply measurable_pi_lambda
    intro e
    have fst : Measurable (fun p : H × L => r p.1 t e) :=
      (measurable_pi_apply e).comp ((measurable_pi_apply t).comp (hr.comp measurable_fst))
    have snd : Measurable (fun p : H × L => p.2 t e) :=
      (measurable_pi_apply e).comp ((measurable_pi_apply t).comp measurable_snd)
    exact fst.mul snd
  have fibers (u : H) : MeasurePreserving (f u) μ μ :=
    measurePreserving_pi _ _ fun t => bridge_rotate_leaf_preserving (r u t)
  have shear := (MeasurePreserving.id τ).skew_product (μc := μ) (μd := μ) mf
    (Filter.Eventually.of_forall fun u => (fibers u).map_eq)
  have sw₁ : MeasurePreserving Prod.swap (μ.prod τ) (τ.prod μ) := Measure.measurePreserving_swap
  have sw₂ : MeasurePreserving Prod.swap (τ.prod μ) (μ.prod τ) := Measure.measurePreserving_swap
  exact joined.comp (sw₂.comp (shear.comp (sw₁.comp split)))

/-- Relative rotation in the frame on the earlier side of a
temporal link. -/
def temporalRotationAtSource (u : Thread SUtwo a n) (s : Leaf SUtwo a n)
    (e : Tile a n) : SUtwo.El := u e.1 * s e * (u e.1)⁻¹

theorem circle_rotated_connector (r s X Y : Leaf SUtwo a n)
    (u : Thread SUtwo a n) (e : Tile a n) :
    connect a (bridgeRotateLeaf r X) (bridgeRotateLeaf s Y) u e =
      r e * connect a X Y u e * (temporalRotationAtSource u s e)⁻¹ := by
  simp only [connect,bridgeRotateLeaf,temporalRotationAtSource]
  group

/-- An exactly transported rotation costs zero temporal action on
the cut, for every pair of leaves and every thread. -/
theorem circle_rotation_temporal_price_eq (r s X Y : Leaf SUtwo a n)
    (u : Thread SUtwo a n) (e : Tile a n) (transport : r e = temporalRotationAtSource u s e) :
    SUtwo.price (connect a (bridgeRotateLeaf r X) (bridgeRotateLeaf s Y) u e) =
      SUtwo.price (connect a X Y u e) := by
  rw [circle_rotated_connector,← transport,SUtwo.price_conj]

/-- A soft end of the rotation pays the squared temporal mismatch
and the original temporal curvature, with a tunable Young coefficient. -/
theorem circle_rotation_temporal_cost (r s X Y : Leaf SUtwo a n)
    (u : Thread SUtwo a n) (e : Tile a n) {ε : ℝ} (hε : 0 < ε) :
    |SUtwo.price (connect a (bridgeRotateLeaf r X) (bridgeRotateLeaf s Y) u e) -
      SUtwo.price (connect a X Y u e)| ≤
      ε * SUtwo.price (connect a X Y u e) + ((1+ε⁻¹)/2) *
        ‖(lift (r e) : ℍ[ℝ]) - (lift (temporalRotationAtSource u s e) : ℍ[ℝ])‖^2 := by
  let O := connect a X Y u e
  let A := r e * O * (r e)⁻¹
  let C := r e * O * (temporalRotationAtSource u s e)⁻¹
  have priceA : SUtwo.price A = SUtwo.price O := SUtwo.price_conj _ _
  have chord : ‖(lift C : ℍ[ℝ]) - (lift A : ℍ[ℝ])‖ =
      ‖(lift (r e) : ℍ[ℝ]) - (lift (temporalRotationAtSource u s e) : ℍ[ℝ])‖ := by
    unfold C A
    simp only [lift_mul,lift_inv,← mul_sub,norm_mul,lift_norm,one_mul,← star_sub,norm_star]
    exact norm_sub_rev _ _
  rw [circle_rotated_connector]
  change |SUtwo.price C - SUtwo.price O| ≤ _
  rw [← priceA,chord.symm]
  exact bridge_face_price_change_young A C hε

open Classical in
/-- The open-interval part of the rotation can carry every transported
temporal link exactly. Only cuts outside that part have temporal cost. -/
theorem circle_rotation_energy_difference
    (r : WilsonLeafHistory a n) (F : Circle SUtwo a n)
    (caps : Finset (Per n × Tile a n))
    (matched : ∀ t e, (t,e) ∉ caps →
      r t e = temporalRotationAtSource (F t).2 (r (t+1)) e) :
    energy (chain a (circleRotate r F)) - energy (chain a F) =
      (∑ t, (potential a (bridgeRotateLeaf (r t) (F t).1) - potential a (F t).1)) +
      ∑ q ∈ caps, (SUtwo.price (connect a (bridgeRotateLeaf (r q.1) (F q.1).1)
        (bridgeRotateLeaf (r (q.1+1)) (F (q.1+1)).1) (F q.1).2 q.2) -
        SUtwo.price (connect a (F q.1).1 (F (q.1+1)).1 (F q.1).2 q.2)) := by
  rw [Slice.total,Slice.total,← Finset.sum_sub_distrib]
  simp only [circleRotate]
  simp_rw [show ∀ b c d e : ℝ, b+c-(d+e) = (b-d)+(c-e) by intros; ring]
  rw [Finset.sum_add_distrib]
  congr 1
  unfold transition
  simp_rw [← Finset.sum_sub_distrib]
  let D := fun q : Per n × Tile a n =>
    SUtwo.price (connect a (bridgeRotateLeaf (r q.1) (F q.1).1)
      (bridgeRotateLeaf (r (q.1+1)) (F (q.1+1)).1) (F q.1).2 q.2) -
      SUtwo.price (connect a (F q.1).1 (F (q.1+1)).1 (F q.1).2 q.2)
  change (∑ t : Per n, ∑ e : Tile a n, D (t,e)) = ∑ q ∈ caps, D q
  rw [← Fintype.sum_prod_type D]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => ?_)).symm
  unfold D
  rw [circle_rotation_temporal_price_eq _ _ _ _ _ _ (matched q.1 q.2 hq),sub_self]


/-- The temporal thread carries the earlier frame to the next slice. -/
def circleThreadFrame (U : WilsonThreadHistory a n) : ℕ → Thread SUtwo a n
  | 0 => 1
  | j+1 => (U (j : Per n))⁻¹ * circleThreadFrame U j

def circleTransportRotation (U : WilsonThreadHistory a n) (profile : WilsonLeafHistory a n) :
    WilsonLeafHistory a n :=
  fun t e => let g := circleThreadFrame U t.val e.1; g * profile t e * g⁻¹

theorem circle_thread_frame_measurable (j : ℕ) :
    Measurable (fun U : WilsonThreadHistory a n => circleThreadFrame U j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    apply measurable_pi_lambda
    intro p
    change Measurable (fun U : WilsonThreadHistory a n =>
      (U (j : Per n) p)⁻¹ * circleThreadFrame U j p)
    exact (((measurable_pi_apply p).comp (measurable_pi_apply (j : Per n))).inv.mul
      ((measurable_pi_apply p).comp ih))

theorem circle_transport_rotation_measurable
    (profile : WilsonThreadHistory a n → WilsonLeafHistory a n) (hp : Measurable profile) :
    Measurable (fun U => circleTransportRotation U (profile U)) := by
  apply measurable_pi_lambda
  intro t
  apply measurable_pi_lambda
  intro e
  have frame : Measurable (fun U : WilsonThreadHistory a n => circleThreadFrame U t.val e.1) :=
    (measurable_pi_apply _).comp (circle_thread_frame_measurable t.val)
  have prof : Measurable (fun U : WilsonThreadHistory a n => profile U t e) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hp)
  exact (frame.mul prof).mul frame.inv

theorem circle_transport_in_source_frame (hn : 2 ≤ n.val) (U : WilsonThreadHistory a n)
    (profile : WilsonLeafHistory a n) (t : Per n) (openCut : t.val+1 < n.val) (e : Tile a n) :
    temporalRotationAtSource (U t) (circleTransportRotation U profile (t+1)) e =
      (circleThreadFrame U t.val e.1) * profile (t+1) e * (circleThreadFrame U t.val e.1)⁻¹ := by
  have k : (t+1).val = t.val+1 := by
    rw [ZMod.val_add,TorusPlaquetteOrder.val_one hn,Nat.mod_eq_of_lt openCut]
  unfold temporalRotationAtSource circleTransportRotation
  rw [k]
  simp only [circleThreadFrame,Pi.mul_apply,Pi.inv_apply,ZMod.natCast_val,ZMod.cast_id]
  group

/-- The size of the actual temporal mismatch is exactly the size of
the profile increment. The random temporal threads add no error. -/
theorem circle_transport_rotation_chord (hn : 2 ≤ n.val)
    (U : WilsonThreadHistory a n) (profile : WilsonLeafHistory a n)
    (t : Per n) (openCut : t.val+1 < n.val) (e : Tile a n) :
    ‖(lift (circleTransportRotation U profile t e) : ℍ[ℝ]) -
      (lift (temporalRotationAtSource (U t) (circleTransportRotation U profile (t+1)) e) : ℍ[ℝ])‖ =
      ‖(lift (profile t e) : ℍ[ℝ]) - (lift (profile (t+1) e) : ℍ[ℝ])‖ := by
  rw [circle_transport_in_source_frame hn U profile t openCut]
  unfold circleTransportRotation
  simp only [lift_mul,← sub_mul,← mul_sub,norm_mul,lift_norm,one_mul,mul_one]


/-- Spreading a profile over a time collar divides its squared
temporal cost by the number of ticks. This estimate holds for every
temporal thread history and uses the actual mismatch at each cut. -/
theorem circle_transport_collar_energy (hn : 2 ≤ n.val)
    (U : WilsonThreadHistory a n) (profile : WilsonLeafHistory a n)
    (start width : ℕ) (widthPos : 0 < width) (openCollar : start+width < n.val)
    (e : Tile a n) {D : ℝ}
    (lip : ∀ j ∈ Finset.range width,
      ‖(lift (profile ((start+j : ℕ) : Per n) e) : ℍ[ℝ]) -
        (lift (profile (((start+j : ℕ) : Per n)+1) e) : ℍ[ℝ])‖ ≤ D / width) :
    let r := circleTransportRotation U profile
    (∑ j ∈ Finset.range width,
      ‖(lift (r ((start+j : ℕ) : Per n) e) : ℍ[ℝ]) -
        (lift (temporalRotationAtSource (U ((start+j : ℕ) : Per n))
          (r (((start+j : ℕ) : Per n)+1)) e) : ℍ[ℝ])‖^2) ≤ D^2 / width := by
  intro r
  have W : 0 < (width : ℝ) := by exact_mod_cast widthPos
  calc
    _ ≤ ∑ _ ∈ Finset.range width, (D / width)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have jj : start+j+1 < n.val := by
        have hj := Finset.mem_range.mp hj
        omega
      have ht : (((start+j : ℕ) : Per n)).val+1 < n.val := by
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
        exact jj
      rw [circle_transport_rotation_chord hn U profile _ ht e]
      exact pow_le_pow_left₀ (norm_nonneg _) (lip j hj) 2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      field_simp [W.ne']


theorem circle_rotate_by_thread_continuous
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r) :
    Continuous (circleRotateByThread r) := by
  have ht : Continuous (fun F : Circle SUtwo a n => fun t => (F t).2) := by
    apply continuous_pi
    intro t
    exact continuous_snd.comp (continuous_apply t)
  apply continuous_pi
  intro t
  apply Continuous.prodMk
  · apply continuous_pi
    intro e
    have rot : Continuous (fun F : Circle SUtwo a n => r (fun i => (F i).2) t e) :=
      (continuous_apply e).comp ((continuous_apply t).comp (hr.comp ht))
    exact rot.mul ((continuous_apply e).comp (continuous_fst.comp (continuous_apply t)))
  · exact continuous_snd.comp (continuous_apply t)

/-- Prescribing the rotation at the marked slice changes the held
leaf exactly, while the same transformation acts on the free leaves. -/
theorem circle_rotate_replace_leaf
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n)
    (F : Circle SUtwo a n) (t : Per n) (x w : Leaf SUtwo a n)
    (held : ∀ U e, r U t e * x e = w e) :
    circleRotateByThread r (replaceLeaf F t x) =
      replaceLeaf (circleRotateByThread r F) t w := by
  classical
  have threads : (fun j => (replaceLeaf F t x j).2) = fun j => (F j).2 := by
    funext j
    by_cases hj : j = t <;> simp [replaceLeaf,hj]
  unfold circleRotateByThread
  rw [threads]
  funext j
  by_cases hj : j = t
  · subst j
    simp only [circleRotate,replaceLeaf,Function.update_self]
    exact Prod.ext (funext (held _)) rfl
  · simp [replaceLeaf,Function.update_of_ne hj,circleRotate]

/-- The finite Wilson conditional with one prescribed leaf, before
integrating any other time slice or taking a vacuum limit. -/
def circleHeldWeight (β : ℝ) (t : Per n) (x : Leaf SUtwo a n) (F : Circle SUtwo a n) : ℝ :=
  bare β (chain a (replaceLeaf F t x))

def circleHeldDensity (β : ℝ) (t : Per n) (x : Leaf SUtwo a n) (F : Circle SUtwo a n) : ℝ :=
  circleHeldWeight β t x F / ∫ G, circleHeldWeight β t x G ∂spread n SUtwo a

private theorem circle_held_weight_cont (β : ℝ) (t : Per n) (x : Leaf SUtwo a n) :
    Continuous (circleHeldWeight β t x) := by
  apply (bare_cont β).comp
  apply (chain_cont a).comp
  apply continuous_pi
  intro i
  by_cases h : i = t
  · subst i
    simpa only [replaceLeaf,Function.update_self] using
      (continuous_const.prodMk (continuous_snd.comp (continuous_apply t)) :
        Continuous (fun F : Circle SUtwo a n => (x,(F t).2)))
  · simpa only [replaceLeaf,Function.update_of_ne h] using
      (continuous_apply i : Continuous (fun F : Circle SUtwo a n => F i))

theorem circle_held_partition_pos (β : ℝ) (t : Per n) (x : Leaf SUtwo a n) :
    0 < ∫ G, circleHeldWeight β t x G ∂spread n SUtwo a := by
  have cc := circle_held_weight_cont β t x
  have ii := cc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := spread n SUtwo a)
  apply (integral_pos_iff_support_of_nonneg (fun G => (bare_pos β _).le) ii).mpr
  have support : Function.support (circleHeldWeight β t x) = Set.univ :=
    Set.eq_univ_of_forall fun F => (bare_pos β (chain a (replaceLeaf F t x))).ne'
  change 0 < (spread n SUtwo a) (Function.support (circleHeldWeight β t x))
  rw [support,measure_univ]
  exact zero_lt_one

private theorem circle_rotate_integral
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Measurable r)
    (f : Circle SUtwo a n → ℝ) (hf : Measurable f) :
    (∫ F, f (circleRotateByThread r F) ∂spread n SUtwo a) = ∫ F, f F ∂spread n SUtwo a := by
  have pres := circle_rotate_preserving r hr
  have hm : AEStronglyMeasurable f ((spread n SUtwo a).map (circleRotateByThread r)) := by
    rw [pres.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map pres.measurable.aemeasurable hm,pres.map_eq]

/-- Exact likelihood for the finite held-leaf law. The action of the
entire cylinder appears under a single normalization. -/
theorem circle_held_rotation_likelihood (β : ℝ) (t : Per n) (x w : Leaf SUtwo a n)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Measurable r)
    (held : ∀ U e, r U t e * x e = w e) (F : Circle SUtwo a n) :
    let T := circleRotateByThread r
    let d := fun H => β * (energy (chain a (T (replaceLeaf H t x))) -
      energy (chain a (replaceLeaf H t x)))
    circleHeldDensity β t w (T F) =
      (circleHeldDensity β t x F * Real.exp (-d F)) /
        ∫ H, circleHeldDensity β t x H * Real.exp (-d H) ∂spread n SUtwo a := by
  intro T d
  let μ := spread n SUtwo a
  let Zx := ∫ G, circleHeldWeight β t x G ∂μ
  have factor (H : Circle SUtwo a n) :
      circleHeldWeight β t w (T H) = circleHeldWeight β t x H * Real.exp (-d H) := by
    have e := circle_rotate_replace_leaf r H t x w held
    unfold circleHeldWeight
    change _ = _ * Real.exp (-(β * (energy (chain a (T (replaceLeaf H t x))) -
      energy (chain a (replaceLeaf H t x)))))
    rw [show T (replaceLeaf H t x) = replaceLeaf (T H) t w from e]
    unfold bare
    rw [← Real.exp_add]
    congr 1
    ring
  have den : (∫ H, circleHeldWeight β t w H ∂μ) =
      ∫ H, circleHeldWeight β t x H * Real.exp (-d H) ∂μ := by
    rw [← circle_rotate_integral r hr _ (circle_held_weight_cont β t w).measurable]
    exact integral_congr_ae (Filter.Eventually.of_forall factor)
  unfold circleHeldDensity
  rw [factor,den]
  simp_rw [div_mul_eq_mul_div,integral_div]
  rw [div_div_div_cancel_right₀ (circle_held_partition_pos β t x).ne']


/-- Physical readout comparison on the finite cylinder. Both
exponential moments are taken under the original conditioned Gibbs
law. The cost contains the spatial action and the actual time caps. -/
theorem circle_held_readout_from_action_moments
    (β : ℝ) (t : Per n) (x w : Leaf SUtwo a n)
    (r : WilsonThreadHistory a n → WilsonLeafHistory a n) (hr : Continuous r)
    (held : ∀ U e, r U t e * x e = w e)
    (f : Circle SUtwo a n → ℝ) (cf : Continuous f)
    (fixed : ∀ F, f (circleRotateByThread r F) = f F)
    {lo hi L : ℝ} (bounds : ∀ F, lo ≤ f F ∧ f F ≤ hi) (L0 : 0 ≤ L) :
    let μ := spread n SUtwo a
    let T := circleRotateByThread r
    let p := circleHeldDensity β t x
    let b := circleHeldDensity β t w
    let d := fun H => β * (energy (chain a (T (replaceLeaf H t x))) -
      energy (chain a (replaceLeaf H t x)))
    (∫ H, p H * Real.exp (-d H) ∂μ) * (∫ H, p H * Real.exp (d H) ∂μ) ≤ L →
      |(∫ H, b H * f H ∂μ) - (∫ H, p H * f H ∂μ)| ≤ (1 - 1/(1+L))*(hi-lo) := by
  intro μ T p b d budget
  let q := fun H => b (T H)
  let W := fun H => Real.exp (-d H)
  let M := ∫ H, p H * W H ∂μ
  have int (g : Circle SUtwo a n → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have law (V : Leaf SUtwo a n) :
      Continuous (circleHeldDensity β t V) ∧
      (∫ H, circleHeldDensity β t V H ∂μ) = 1 ∧ ∀ H, 0 < circleHeldDensity β t V H := by
    refine ⟨(circle_held_weight_cont β t V).div_const _,?_,?_⟩
    · unfold circleHeldDensity
      rw [integral_div]
      exact div_self (circle_held_partition_pos β t V).ne'
    · intro H
      exact div_pos (bare_pos β _) (circle_held_partition_pos β t V)
  have cT := circle_rotate_by_thread_continuous r hr
  have cp : Continuous p := (law x).1
  have cb : Continuous b := (law w).1
  have cq : Continuous q := cb.comp cT
  have cR (V : Leaf SUtwo a n) : Continuous (fun H : Circle SUtwo a n => replaceLeaf H t V) := by
    apply continuous_pi
    intro i
    by_cases h : i = t
    · subst i
      simpa only [replaceLeaf,Function.update_self] using
        (continuous_const.prodMk (continuous_snd.comp (continuous_apply t)) :
          Continuous (fun F : Circle SUtwo a n => (V,(F t).2)))
    · simpa only [replaceLeaf,Function.update_of_ne h] using
        (continuous_apply i : Continuous (fun F : Circle SUtwo a n => F i))
  have ce : Continuous (fun G : Circle SUtwo a n => energy (chain a G)) :=
    energy_cont.comp (chain_cont a)
  have cd : Continuous d := continuous_const.mul ((ce.comp (cT.comp (cR x))).sub (ce.comp (cR x)))
  have cW : Continuous W := Real.continuous_exp.comp cd.neg
  have hM : 0 < M := by
    have i := int _ (cp.mul cW)
    apply (integral_pos_iff_support_of_nonneg
      (fun H => (mul_pos ((law x).2.2 H) (Real.exp_pos _)).le) i).mpr
    have hs : Function.support (fun H => p H * W H) = Set.univ :=
      Set.eq_univ_of_forall fun H => (mul_pos ((law x).2.2 H) (Real.exp_pos _)).ne'
    rw [hs,measure_univ]
    exact zero_lt_one
  have overlap := Foundations.Spectral.MatchedExchange.overlap_of_likelihood_moments p W
    (int _ cp) (int _ (cp.mul cW)) (int _ (cp.div cW fun _ => (Real.exp_pos _).ne'))
    (fun H => ((law x).2.2 H).le) (fun _ => Real.exp_pos _) (law x).2.1 hM L0 (by
      change M * (∫ H, p H / Real.exp (-d H) ∂μ) ≤ L
      simp_rw [Real.exp_neg,div_inv_eq_mul]
      exact budget)
  have likelihood (H) : q H = p H * W H / M :=
    circle_held_rotation_likelihood β t x w r hr.measurable held H
  have common : 1/(1+L) ≤ ∫ H, min (p H) (q H) ∂μ := by
    simp_rw [likelihood]
    exact overlap
  have qm : ∫ H, q H ∂μ = 1 :=
    (circle_rotate_integral r hr.measurable b cb.measurable).trans (law w).2.1
  have read : (∫ H, q H * f H ∂μ) = ∫ H, b H * f H ∂μ := by
    have eq := circle_rotate_integral r hr.measurable (fun H => b H * f H) (cb.mul cf).measurable
    change (∫ H, q H * f (T H) ∂μ) = _ at eq
    have e (H : Circle SUtwo a n) : f (T H) = f H := fixed H
    simp_rw [e] at eq
    exact eq
  rw [← read]
  exact Foundations.Spectral.MatchedExchange.oscillation_of_overlap p q f
    (int _ cp) (int _ cq) (int _ (cp.mul cf)) (int _ (cq.mul cf))
    (law x).2.1 qm ((bounds 1).1.trans (bounds 1).2) bounds common


private theorem leaf_history_refresh_preserving (t : Per n) :
    let ρ := trans n SUtwo a
    let μ := Measure.pi (fun _ : Per n => ρ)
    MeasurePreserving (fun q : WilsonLeafHistory a n × Leaf SUtwo a n =>
      Function.update q.1 t q.2) (μ.prod ρ) μ := by
  classical
  intro ρ μ
  let Ψ := fun q : WilsonLeafHistory a n × Leaf SUtwo a n =>
    Function.update q.1 t q.2
  have hm : Measurable Ψ := measurable_update' (a := t)
  refine ⟨hm, ?_⟩
  change Measure.map Ψ ((Measure.pi (fun _ : Per n => ρ)).prod ρ) =
    Measure.pi fun _ : Per n => ρ
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have pre : Ψ ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s t Set.univ)) ×ˢ (s t) := by
    ext ⟨X,x⟩
    simp only [Ψ,Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod,Function.update_apply]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = t
        · simp [hi]
        · simpa [hi] using h i
      · simpa using h t
    · rintro ⟨hx,ht⟩ i
      by_cases hi : i = t
      · subst hi
        simpa using ht
      · simpa [hi] using hx i
  rw [pre,Measure.prod_prod,Measure.pi_pi]
  have update (i : Per n) : ρ (Function.update s t Set.univ i) =
      Function.update (fun j => ρ (s j)) t 1 i := by
    by_cases hi : i = t <;> simp [hi,ρ]
  simp_rw [update]
  rw [Finset.prod_update_of_mem (Finset.mem_univ t), one_mul,Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ (fun i => ρ (s i)) (Finset.mem_univ t)]
  ring

/-- Resampling a marked spatial leaf leaves the reference circle
law invariant and keeps all temporal thread coordinates. -/
theorem circle_refresh_leaf_preserving (t : Per n) :
    MeasurePreserving (fun q : Circle SUtwo a n × Leaf SUtwo a n =>
      replaceLeaf q.1 t q.2) ((spread n SUtwo a).prod (trans n SUtwo a)) (spread n SUtwo a) := by
  let X := Leaf SUtwo a n
  let L := WilsonLeafHistory a n
  let H := WilsonThreadHistory a n
  let ρ := trans n SUtwo a
  let μ := Measure.pi (fun _ : Per n => ρ)
  let τ := Measure.pi (fun _ : Per n => threads n SUtwo a)
  let E := MeasurableEquiv.arrowProdEquivProdArrow (Leaf SUtwo a n) (Thread SUtwo a n) (Per n)
  have split : MeasurePreserving E (spread n SUtwo a) (μ.prod τ) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  have joined := split.symm E
  have a₁ := measurePreserving_prodAssoc μ τ ρ
  have a₂ := (measurePreserving_prodAssoc μ ρ τ).symm
    (MeasurableEquiv.prodAssoc : (L × X) × H ≃ᵐ L × X × H)
  have swap : MeasurePreserving Prod.swap (τ.prod ρ) (ρ.prod τ) :=
    Measure.measurePreserving_swap
  have move := (MeasurePreserving.id μ).prod swap
  have h := (leaf_history_refresh_preserving (a := a) (n := n) t).prod (MeasurePreserving.id τ)
  have : SFinite (spread n SUtwo a) := by
    unfold spread layerLaw
    infer_instance
  have result := joined.comp (h.comp (a₂.comp (move.comp (a₁.comp
    (split.prod (MeasurePreserving.id ρ))))))
  convert result using 1
  funext q i
  classical
  change replaceLeaf q.1 t q.2 i =
    (Function.update (fun j => (q.1 j).1) t q.2 i,(q.1 i).2)
  by_cases hi : i = t <;> simp [replaceLeaf,hi]

/-- Disintegration of the original finite Gibbs numerator at the
marked leaf. In particular, the normalization of the held-leaf law
is its exact marginal density times the original partition. -/
theorem circle_held_disintegration (β : ℝ) (t : Per n)
    (f : Circle SUtwo a n → ℝ) (hf : Continuous f) :
    (∫ F, bare β (chain a F) * f F ∂spread n SUtwo a) =
    ∫ x, ∫ F, circleHeldWeight β t x F * f (replaceLeaf F t x)
      ∂spread n SUtwo a ∂trans n SUtwo a := by
  let p := fun F : Circle SUtwo a n => bare β (chain a F) * f F
  have pc : Continuous p := ((bare_cont β).comp (chain_cont a)).mul hf
  let R := fun q : Circle SUtwo a n × Leaf SUtwo a n => replaceLeaf q.1 t q.2
  have hR : Continuous R := by
    apply continuous_pi
    intro i
    change Continuous (fun q : Circle SUtwo a n × Leaf SUtwo a n => replaceLeaf q.1 t q.2 i)
    by_cases hi : i = t
    · subst i
      simpa only [replaceLeaf,Function.update_self] using
        (continuous_snd.prodMk (continuous_snd.comp ((continuous_apply t).comp continuous_fst)) :
          Continuous (fun q : Circle SUtwo a n × Leaf SUtwo a n => (q.2,(q.1 t).2)))
    · simpa only [replaceLeaf,Function.update_of_ne hi,Function.comp_def] using
        ((continuous_apply i).comp continuous_fst :
          Continuous (fun q : Circle SUtwo a n × Leaf SUtwo a n => q.1 i))
  have h := circle_refresh_leaf_preserving (a := a) (n := n) t
  change (∫ F, p F ∂spread n SUtwo a) = _
  conv_lhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable pc.aestronglyMeasurable]
  have : SFinite (spread n SUtwo a) := by
    unfold spread layerLaw
    infer_instance
  exact integral_prod_symm _ ((pc.comp hR).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))


/-- Exact finite Wilson marginal of the marked spatial leaf. -/
def circleLeafMarginal (β : ℝ) (t : Per n) : Measure (Leaf SUtwo a n) :=
  (trans n SUtwo a).withDensity fun x => ENNReal.ofReal
    ((∫ F, circleHeldWeight β t x F ∂spread n SUtwo a) / partition SUtwo n β)

theorem circle_replace_leaf_joint_cont (t : Per n) :
    Continuous (fun q : Leaf SUtwo a n × Circle SUtwo a n => replaceLeaf q.2 t q.1) := by
  apply continuous_pi
  intro i
  by_cases hi : i = t
  · subst i
    simpa only [replaceLeaf,Function.update_self] using
      (continuous_fst.prodMk (continuous_snd.comp ((continuous_apply t).comp continuous_snd)) :
        Continuous (fun q : Leaf SUtwo a n × Circle SUtwo a n => (q.1,(q.2 t).2)))
  · simpa only [replaceLeaf,Function.update_of_ne hi,Function.comp_def] using
      ((continuous_apply i).comp continuous_snd :
        Continuous (fun q : Leaf SUtwo a n × Circle SUtwo a n => q.2 i))

/-- The conditioned laws integrate to the original normalized
Wilson law at every finite circumference. -/
theorem circle_held_law_disintegration (β : ℝ) (t : Per n)
    (f : Config SUtwo n → ℝ) (hf : Continuous f) :
    (∫ U, f U ∂YM.Wilson.law SUtwo n β) =
      ∫ x, ∫ F, circleHeldDensity β t x F * f (chain a (replaceLeaf F t x))
        ∂spread n SUtwo a ∂circleLeafMarginal β t := by
  let μ := spread n SUtwo a
  let Z := partition SUtwo n β
  let z := fun x : Leaf SUtwo a n => ∫ F, circleHeldWeight β t x F ∂μ
  have Zpos : 0 < Z := partition_pos β
  have zpos (x : Leaf SUtwo a n) : 0 < z x := circle_held_partition_pos β t x
  have joint : Continuous (fun q : Leaf SUtwo a n × Circle SUtwo a n =>
      circleHeldWeight β t q.1 q.2) :=
    ((bare_cont β).comp (chain_cont a)).comp (circle_replace_leaf_joint_cont t)
  have : SFinite μ := by
    unfold μ spread layerLaw
    infer_instance
  have zm : Measurable z := joint.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have mz : Measurable (fun x => ENNReal.ofReal (z x / Z)) := (zm.div_const _).ennreal_ofReal
  let g := fun U : Config SUtwo n => bare β U * f U
  have gm : Measurable g := ((bare_cont β).mul hf).measurable
  have hc := chain_volume (n := n) (G := SUtwo) a
  have changeMeasure : (∫ U, g U ∂prior SUtwo n) = ∫ F, g (chain a F) ∂μ := by
    have hgm : AEStronglyMeasurable g ((spread n SUtwo a).map (chain a)) := by
      rw [hc.map_eq]
      exact gm.aestronglyMeasurable
    rw [← hc.map_eq,integral_map hc.measurable.aemeasurable hgm]
  have dis := circle_held_disintegration (a := a) β t (fun F => f (chain a F))
    (hf.comp (chain_cont a))
  unfold YM.Wilson.law
  rw [integral_withDensity_eq_integral_toReal_smul (YM.Wilson.weight_meas β)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have weight (U : Config SUtwo n) :
      (YM.Wilson.weight β U).toReal • f U = (bare β U * f U) / Z := by
    unfold YM.Wilson.weight
    rw [ENNReal.toReal_ofReal (div_nonneg (bare_pos β U).le Zpos.le),smul_eq_mul,div_mul_eq_mul_div]
  simp_rw [weight]
  rw [integral_div]
  change (∫ U, g U ∂prior SUtwo n)/Z = _
  rw [changeMeasure]
  change (∫ F, bare β (chain a F) * f (chain a F) ∂μ) / Z = _
  rw [dis]
  change _ = ∫ x, _ ∂(trans n SUtwo a).withDensity (fun x => ENNReal.ofReal (z x / Z))
  rw [integral_withDensity_eq_integral_toReal_smul mz
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (zpos x).le Zpos.le),smul_eq_mul]
  unfold circleHeldDensity
  simp_rw [div_mul_eq_mul_div,integral_div]
  change _ / Z = (z x * (_ / z x)) / Z
  field_simp [(zpos x).ne',Zpos.ne']

end
end Foundations.Substitutions.WilsonTick
