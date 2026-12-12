import Foundations.Substitutions.WilsonTick.FieldContinuumBridgeMix
import Foundations.Substitutions.WilsonTick.FieldContinuumGaugeOrbit
import Foundations.Substitutions.WilsonTick.FieldContinuumClassVariance
import Foundations.Substitutions.WilsonTick.BridgeExchangeLoss

/-! Readout variance of a Wilson row contains the variance of its
actual middle bridge, with arbitrary cells left free and the other
middle links retained. The weighting is the original joint law. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators Quaternion

noncomputable section

variable {a : Axis} {n : Side}

theorem wilson_bridge_joint_continuous_all {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (fun p : Leaf SUtwo a n × (WilsonBridgeAux a n × Leaf SUtwo a n) =>
      wilsonBridgeJoint β p.1 p.2.1 p.2.2) := by
  let μ := trans n SUtwo a
  let h := top μ (heatR (G := SUtwo) (n := n) a β)
  let l := lam μ (heatR (G := SUtwo) (n := n) a β)
  let Z := Leaf SUtwo a n × (WilsonBridgeAux a n × Leaf SUtwo a n)
  have hc : Continuous h := heat_top_continuous (a := a) (n := n) hβ
  have H := heat_ground (G := SUtwo) (a := a) (n := n) hβ
  have cZ1 : Continuous (fun p : Z => p.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have cH : Continuous (fun p : Z => h p.2.1.1 / (l^2 * h p.1)) :=
    (hc.comp cZ1).div ((hc.comp continuous_fst).const_mul _) (fun p =>
      mul_ne_zero (pow_ne_zero _ H.lam_pos.ne') (H.weight.pos p.1).ne')
  have cW : Continuous (fun p : Leaf SUtwo a n × Leaf SUtwo a n × Thread SUtwo a n =>
      Slice.weight a β p.1 p.2.1 p.2.2) := weight_cont a β
  have cY : Continuous (fun p : Z => p.2.2) := continuous_snd.comp continuous_snd
  have cT : Continuous (fun p : Z => p.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have cA : Continuous (fun p : Z => (p.1,p.2.2,p.2.1.2.1)) :=
    continuous_fst.prodMk (cY.prodMk (continuous_fst.comp cT))
  have cB : Continuous (fun p : Z => (p.2.2,p.2.1.1,p.2.1.2.2)) :=
    cY.prodMk (cZ1.prodMk (continuous_snd.comp cT))
  exact (cH.mul ((cW.comp cA).mul (cW.comp cB))).congr (fun p =>
    (threaded_proposal_factor β p.1 p.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2).symm)

theorem wilson_bridge_joint_continuous {β : ℝ} (hβ : 0 ≤ β) (x : Leaf SUtwo a n) :
    Continuous (fun p : WilsonBridgeAux a n × Leaf SUtwo a n => wilsonBridgeJoint β x p.1 p.2) :=
  (wilson_bridge_joint_continuous_all hβ).curry_right (x := x)

theorem wilson_bridge_joint_pos {β : ℝ} (hβ : 0 ≤ β) (x : Leaf SUtwo a n)
    (q : WilsonBridgeAux a n) (Y : Leaf SUtwo a n) : 0 < wilsonBridgeJoint β x q Y := by
  rw [wilson_bridge_joint_eq_boundary]
  exact mul_pos (bridgeBoundaryWeight_pos hβ x q.1) (Real.exp_pos _)

private theorem continuous_probability_parameter_integral
    {P X : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : P × X → ℝ} (hf : Continuous f) :
    Continuous (fun p => ∫ Y, f (p,Y) ∂μ) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun p Y => f (p,Y)) hf isCompact_univ)

private theorem integral_pos_of_continuous_positive {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Continuous f) (pos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (pos x).le)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun x => (pos x).ne',measure_univ]
  exact zero_lt_one

/-- Orthogonal centering on the conditional row with the exterior
retained. The surrounding bridge density is left unnormalized. -/
private theorem normalized_leaf_prediction_min
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (w f : X → ℝ) (cw : Continuous w) (cf : Continuous f)
    (wpos : ∀ V, 0 < w V) (c : ℝ) :
    let m := (∫ V, w V*f V ∂μ)/(∫ V, w V ∂μ)
    (∫ V, w V*(f V-m)^2 ∂μ) ≤ ∫ V, w V*(f V-c)^2 ∂μ := by
  intro m
  have mass : 0 < ∫ V, w V ∂μ := integral_pos_of_continuous_positive μ w cw wpos
  have int (g : X → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have center : ∫ V, w V*(f V-m) ∂μ = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun V => w V*f V) (g := fun V => w V*m)
      (int _ (cw.mul cf)) (int _ (cw.mul_const _)),integral_mul_const]
    unfold m
    field_simp [mass.ne']
    ring
  have e (V) : w V*(f V-c)^2 =
      w V*(f V-m)^2 + 2*(m-c)*(w V*(f V-m)) + w V*(m-c)^2 := by ring
  simp_rw [e]
  rw [integral_add (f := fun V => w V*(f V-m)^2+2*(m-c)*(w V*(f V-m)))
      (g := fun V => w V*(m-c)^2)
      ((int _ (cw.mul ((cf.sub continuous_const).pow 2))).add
        (int _ ((cw.mul (cf.sub continuous_const)).const_mul _))) (int _ (cw.mul_const _)),
      integral_add (f := fun V => w V*(f V-m)^2) (g := fun V => 2*(m-c)*(w V*(f V-m)))
        (int _ (cw.mul ((cf.sub continuous_const).pow 2)))
        (int _ ((cw.mul (cf.sub continuous_const)).const_mul _)),
      integral_const_mul,center,mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun V => mul_nonneg (wpos V).le (sq_nonneg _))

/-- The actual conditional mean for the named free middle links. -/
def bridgeCellPrediction (β : ℝ) (B : Finset (Tile a n)) (x : Leaf SUtwo a n)
    (q : WilsonBridgeAux a n) (Y : Leaf SUtwo a n) (f : Leaf SUtwo a n → ℝ) : ℝ :=
  let J := fun V => wilsonBridgeJoint β x q (joinAt B V Y)
  (∫ V, J V * f (joinAt B V Y) ∂trans n SUtwo a) / ∫ V, J V ∂trans n SUtwo a

def bridgeCellPredictionLoss (β : ℝ) (B : Finset (Tile a n)) (x : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) : ℝ :=
  ∫ q, ∫ Y, ∫ V, wilsonBridgeJoint β x q (joinAt B V Y) *
    (f (joinAt B V Y) - bridgeCellPrediction β B x q Y f)^2
    ∂trans n SUtwo a ∂trans n SUtwo a ∂wilsonBridgeAuxHaar a n

/-- Recombining a conditional class with its exterior mass gives the
original Wilson bridge density at every middle configuration. -/
theorem wilson_bridge_cell_factor {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (Tile a n)) (x : Leaf SUtwo a n)
    (q : WilsonBridgeAux a n) (Y V : Leaf SUtwo a n) :
    wilsonBridgeJoint β x q (joinAt B V Y) =
      eliminateMiddle B (wilsonBridgeJoint β x q) Y *
        middleCellLaw β (endSignal x q.1 q.2.1 q.2.2) B Y V := by
  let P := threadedProposal β x q.1 q.2.1 q.2.2
  let W := threadedMiddle β x q.1 q.2.1 q.2.2
  let Z := eliminateMiddle B W Y
  have J : eliminateMiddle B (wilsonBridgeJoint β x q) Y = P*Z := by
    change (∫ U, P * W (joinAt B U Y) ∂trans n SUtwo a) =
      P * ∫ U, W (joinAt B U Y) ∂trans n SUtwo a
    exact integral_const_mul P _
  have pos : 0 < eliminateMiddle B (wilsonBridgeJoint β x q) Y := by
    apply integral_pos_of_continuous_positive (trans n SUtwo a)
    · exact ((wilson_bridge_joint_continuous hβ x).curry_right (x := q)).comp
        ((joinAt_continuous B).comp (continuous_id.prodMk continuous_const))
    · intro U
      exact wilson_bridge_joint_pos hβ x q (joinAt B U Y)
  have nz : Z ≠ 0 := fun h => pos.ne' (by rw [J,h,mul_zero])
  rw [J,← threaded_middle_cell_law]
  change P * W (joinAt B V Y) = (P * Z) * (W (joinAt B V Y) / Z)
  field_simp [nz]

/-- The conditional prediction keeps the exact cell law after the
proposal and exterior weight are canceled from its normalization. -/
theorem wilson_bridge_cell_prediction_eq {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (Tile a n)) (x : Leaf SUtwo a n)
    (q : WilsonBridgeAux a n) (Y : Leaf SUtwo a n) (f : Leaf SUtwo a n → ℝ) :
    bridgeCellPrediction β B x q Y f =
      ∫ V, middleCellLaw β (endSignal x q.1 q.2.1 q.2.2) B Y V *
        f (joinAt B V Y) ∂trans n SUtwo a := by
  let Z := eliminateMiddle B (wilsonBridgeJoint β x q) Y
  have pos : 0 < Z := by
    apply integral_pos_of_continuous_positive (trans n SUtwo a)
    · exact ((wilson_bridge_joint_continuous hβ x).curry_right (x := q)).comp
        ((joinAt_continuous B).comp (continuous_id.prodMk continuous_const))
    · intro U
      exact wilson_bridge_joint_pos hβ x q (joinAt B U Y)
  unfold bridgeCellPrediction
  change (∫ V, wilsonBridgeJoint β x q (joinAt B V Y) * f (joinAt B V Y)
    ∂trans n SUtwo a) / Z = _
  simp_rw [wilson_bridge_cell_factor hβ B x q Y, mul_assoc, integral_const_mul]
  exact mul_div_cancel_left₀ _ pos.ne'

/-- Charge a full class of orthogonal probes against the original
joint bridge on the retained exterior and at the supplied proposal. -/
theorem wilson_bridge_class_probe_charge {β : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n.val)
    (c : Flat a × (Flat a → Fin 3)) (x : Leaf SUtwo a n)
    (q : WilsonBridgeAux a n) (Y : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f)
    (probe : Tile a n → SUtwo.El → ℝ) (cp : ∀ e, Continuous (probe e))
    (centered : ∀ e, ∫ u, bridgeClassLinkDensity β (endSignal x q.1 q.2.1 q.2.2)
      c Y e u * probe e u ∂SUtwo.probHaar = 0) :
    let B := Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)
    let s := endSignal x q.1 q.2.1 q.2.2
    let F := fun V => f (joinAt B V Y) - bridgeCellPrediction β B x q Y f
    let ρ := middleCellLaw β s B Y
    let Z := eliminateMiddle B (wilsonBridgeJoint β x q) Y
    Z * ((2 * ∑ e ∈ B, ∫ V, ρ V * (F V * probe e (V e)) ∂trans n SUtwo a) -
      (∑ e ∈ B, ∫ u, bridgeClassLinkDensity β s c Y e u * (probe e u)^2 ∂SUtwo.probHaar)) ≤
      ∫ V, wilsonBridgeJoint β x q (joinAt B V Y) * (F V)^2 ∂trans n SUtwo a := by
  classical
  intro B s F ρ Z
  have fC : Continuous F :=
    (cf.comp ((joinAt_continuous B).comp (continuous_id.prodMk continuous_const))).sub
      continuous_const
  have pos : 0 ≤ Z := integral_nonneg (fun V => (wilson_bridge_joint_pos hβ x q _).le)
  have charge := mul_le_mul_of_nonneg_left
    (bridge_class_centered_probes hn β s c Y F fC probe cp centered) pos
  simp_rw [wilson_bridge_cell_factor hβ B x q Y, mul_assoc, integral_const_mul]
  exact charge

/-- Under a joint bridge, retaining any exterior and the proposal
can only reduce the averaged squared prediction loss. -/
private theorem weighted_splice_prediction_bound
    {X Q : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Q] [CompactSpace Q] [SecondCountableTopology Q] [LocallyCompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure X) (ν : Measure Q) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (splice : X × X → X) (spC : Continuous splice)
    (spH : MeasurePreserving splice (μ.prod μ) μ)
    (w : Q × X → ℝ) (wc : Continuous w) (wp : ∀ p, 0 < w p)
    (f : X → ℝ) (cf : Continuous f) (m : ℝ) :
    let J := fun p : (Q × X) × X => w (p.1.1, splice (p.1.2,p.2))
    let F := fun p : (Q × X) × X => f (splice (p.1.2,p.2))
    let M := fun p : Q × X => (∫ V, J (p,V)*F (p,V) ∂μ)/(∫ V, J (p,V) ∂μ)
    (∫ q, ∫ Y, ∫ V, J ((q,Y),V)*(F ((q,Y),V)-M (q,Y))^2 ∂μ ∂μ ∂ν) ≤
      ∫ Y, (∫ q, w (q,Y) ∂ν) * (f Y-m)^2 ∂μ := by
  intro J F M
  have spc : Continuous (fun p : (Q × X) × X => splice (p.1.2,p.2)) :=
    spC.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have jc : Continuous J := wc.comp ((continuous_fst.comp continuous_fst).prodMk spc)
  have fc : Continuous F := cf.comp spc
  have mc : Continuous M := by
    refine (continuous_probability_parameter_integral μ (jc.mul fc)).div
      (continuous_probability_parameter_integral μ jc) ?_
    intro p
    exact (integral_pos_of_continuous_positive μ (fun V => J (p,V))
      (jc.curry_right (x := p)) (fun V => wp (p.1, splice (p.2,V)))).ne'
  let C := fun p : (Q × X) × X => J p*(F p - M p.1)^2
  have cc : Continuous C := jc.mul ((fc.sub (mc.comp continuous_fst)).pow 2)
  let A := fun p : Q × X => ∫ V, C (p,V) ∂μ
  have ac : Continuous A := continuous_probability_parameter_integral μ cc
  have li : Integrable (fun q => ∫ Y, A (q,Y) ∂μ) ν :=
    Continuous.integrable_of_hasCompactSupport (continuous_probability_parameter_integral μ ac)
      (HasCompactSupport.of_compactSpace _)
  let G := fun p : Q × X => w p * (f p.2-m)^2
  have gc : Continuous G := wc.mul (((cf.comp continuous_snd).sub continuous_const).pow 2)
  have ri : Integrable (fun q => ∫ Y, G (q,Y) ∂μ) ν :=
    Continuous.integrable_of_hasCompactSupport (continuous_probability_parameter_integral μ gc)
      (HasCompactSupport.of_compactSpace _)
  have le (q : Q) : (∫ Y, A (q,Y) ∂μ) ≤ ∫ Y, G (q,Y) ∂μ := by
    let g := fun Y => G (q,Y)
    have cg : Continuous g := gc.curry_right (x := q)
    have gi : Integrable (g ∘ splice) (μ.prod μ) :=
      (cg.comp spC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have em : AEStronglyMeasurable g ((μ.prod μ).map splice) := by
      rw [spH.map_eq]
      exact cg.aestronglyMeasurable
    have hp : (∫ p, (g ∘ splice) p ∂(μ.prod μ)) = ∫ Y, g Y ∂μ := by
      calc
        _ = ∫ Y, g Y ∂(μ.prod μ).map splice := (integral_map spH.measurable.aemeasurable em).symm
        _ = _ := by rw [spH.map_eq]
    calc
      _ ≤ ∫ Y, ∫ V, g (splice (Y,V)) ∂μ ∂μ := by
        refine integral_mono
          ((ac.curry_right (x := q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Continuous.integrable_of_hasCompactSupport
            (continuous_probability_parameter_integral μ (cg.comp spC))
            (HasCompactSupport.of_compactSpace _)) ?_
        intro Y
        exact normalized_leaf_prediction_min μ (fun V => J ((q,Y),V))
          (fun V => F ((q,Y),V)) (jc.curry_right (x := (q,Y)))
          (fc.curry_right (x := (q,Y))) (fun V => wp (q,splice (Y,V))) m
      _ = _ := (integral_prod (g ∘ splice) gi).symm.trans hp
  have ji : Integrable G (ν.prod μ) :=
    gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono li ri le).trans_eq ?_
  rw [integral_integral_swap (f := fun q Y => G (q,Y)) ji]
  simp_rw [G,integral_mul_const]

/-- A whole conditional middle cell pays part of the actual physical
row variance. The proposal and exterior retain their original weights. -/
theorem wilson_bridge_cell_prediction_loss_le_row {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (Tile a n)) (x : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    bridgeCellPredictionLoss β B x f ≤
      ratio μ k h (fun Y => (f Y-ratio μ k h f x)^2) x := by
  intro μ k h
  let ν := wilsonBridgeAuxHaar a n
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let m := ratio μ k h f x
  let φ := fun Y => (f Y-m)^2
  have bound : bridgeCellPredictionLoss β B x f ≤
      ∫ Y, (∫ q, wilsonBridgeJoint β x q Y ∂ν) * φ Y ∂μ :=
    weighted_splice_prediction_bound μ ν (fun p => joinAt B p.2 p.1)
      ((joinAt_continuous B).comp continuous_swap) (joinAt_preserves_haar B)
      (fun p => wilsonBridgeJoint β x p.1 p.2)
      (wilson_bridge_joint_continuous hβ x)
      (fun p => wilson_bridge_joint_pos hβ x p.1 p.2) f cf m
  have e : (∫ Y, (∫ q, wilsonBridgeJoint β x q Y ∂ν) * φ Y ∂μ) =
      ratio μ k h φ x := by
    calc
      _ = ∫ Y, rowDensity μ k h x Y * φ Y ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun Y => congrArg (fun r => r*φ Y)
          (wilson_bridge_joint_marginal hβ x Y)
      _ = _ := integral_rowDensity_mul h φ x
  exact bound.trans_eq e

/-- Charge all spatial passes using the exact size of the native
Wilson cover. The bound is independent of the number of links. -/
theorem wilson_bridge_passes_charge {β : ℝ} (hβ : 0 ≤ β) (x : Leaf SUtwo a n)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    (∑ c : Flat a × (Flat a → Fin 3),
      bridgeCellPredictionLoss β (Finset.univ.filter
        (fun e : Tile a n => bridgeCellClass e = c)) x f) ≤
      81 * ratio μ k h (fun Y => (f Y-ratio μ k h f x)^2) x := by
  classical
  intro μ k h
  let R := ratio μ k h (fun Y => (f Y-ratio μ k h f x)^2) x
  calc
    _ ≤ ∑ _ : Flat a × (Flat a → Fin 3), R :=
      Finset.sum_le_sum fun c _ => wilson_bridge_cell_prediction_loss_le_row hβ _ x f cf
    _ = 81 * R := by rw [Finset.sum_const,Finset.card_univ,bridge_cell_class_count]; norm_num


private theorem continuous_weighted_prediction_cost
    {P X : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {J F : P × X → ℝ}
    (jc : Continuous J) (fc : Continuous F) (pos : ∀ p, 0 < J p) :
    let M := fun p => (∫ V, J (p,V)*F (p,V) ∂μ)/(∫ V, J (p,V) ∂μ)
    Continuous (fun p => ∫ V, J (p,V)*(F (p,V)-M p)^2 ∂μ) := by
  intro M
  have mc : Continuous M := by
    refine (continuous_probability_parameter_integral μ (jc.mul fc)).div
      (continuous_probability_parameter_integral μ jc) ?_
    intro p
    exact (integral_pos_of_continuous_positive μ (fun V => J (p,V))
      (jc.curry_right (x := p)) (fun V => pos (p,V))).ne'
  exact continuous_probability_parameter_integral μ (jc.mul ((fc.sub (mc.comp continuous_fst)).pow 2))

private theorem continuous_splice_prediction_loss
    {X Q : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Q] [CompactSpace Q] [SecondCountableTopology Q] [LocallyCompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure X) (ν : Measure Q) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {sp : X × X → X} (sc : Continuous sp) {w : X × (Q × X) → ℝ}
    (wc : Continuous w) (wp : ∀ p, 0 < w p) {f : X → ℝ} (fc : Continuous f) :
    let P := (X × Q) × X
    let J := fun p : P × X => w (p.1.1.1,(p.1.1.2,sp (p.1.2,p.2)))
    let F := fun p : P × X => f (sp (p.1.2,p.2))
    let M := fun p => (∫ V, J (p,V)*F (p,V) ∂μ)/(∫ V, J (p,V) ∂μ)
    Continuous (fun x => ∫ q, ∫ Y, ∫ V, J (((x,q),Y),V) *
      (F (((x,q),Y),V)-M ((x,q),Y))^2 ∂μ ∂μ ∂ν) := by
  intro P J F M
  have spc : Continuous (fun p : P × X => sp (p.1.2,p.2)) :=
    sc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have jc : Continuous J := wc.comp
    ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk spc))
  let A := fun p : P => ∫ V, J (p,V)*(F (p,V)-M p)^2 ∂μ
  have aC : Continuous A := continuous_weighted_prediction_cost μ jc (fc.comp spc)
    (fun p => wp (p.1.1.1,(p.1.1.2,sp (p.1.2,p.2))))
  let G := fun p : X × Q => ∫ Y, A (p,Y) ∂μ
  have bC : Continuous G := continuous_probability_parameter_integral μ (f := A) aC
  exact continuous_probability_parameter_integral ν (f := G) bC

/-- Continuity of the conditional cost as the original parent varies.
This permits vacuum averaging of the exact charged rows. -/
theorem wilson_bridge_cell_prediction_loss_continuous {β : ℝ} (hβ : 0 ≤ β)
    (B : Finset (Tile a n)) (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) :
    Continuous (fun x => bridgeCellPredictionLoss β B x f) :=
  continuous_splice_prediction_loss (trans n SUtwo a) (wilsonBridgeAuxHaar a n)
    (sp := fun p => joinAt B p.2 p.1) ((joinAt_continuous B).comp continuous_swap)
    (w := fun p => wilsonBridgeJoint β p.1 p.2.1 p.2.2)
    (wilson_bridge_joint_continuous_all hβ)
    (fun p => wilson_bridge_joint_pos hβ p.1 p.2.1 p.2.2) cf

theorem heat_ratio_continuous {β : ℝ} (hβ : 0 ≤ β)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) :
    Continuous (ratio (trans n SUtwo a) (heatR (G := SUtwo) a β)
      (top (trans n SUtwo a) (heatR (G := SUtwo) a β)) f) := by
  let X := Leaf SUtwo a n
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have H : Ground μ k l h := heat_ground hβ
  have kc := heatR_cont (G := SUtwo) (n := n) a β
  have hc := heat_top_continuous (a := a) (n := n) hβ
  have den : Continuous (fun p : X × X => l*h p.1) := (hc.comp continuous_fst).const_mul _
  have G : Continuous (fun p : X × X => k p.1 p.2*h p.2/(l*h p.1)*f p.2) :=
    ((kc.mul (hc.comp continuous_snd)).div den
       (fun p => mul_ne_zero H.lam_pos.ne' (H.weight.pos p.1).ne')).mul (cf.comp continuous_snd)
  exact (continuous_probability_parameter_integral μ G).congr (fun x => (H.ratio_eq f x).symm)

/-- The complete spatial pass charge survives vacuum normalization
and is controlled by the exact one-step change of readout norm. -/
theorem wilson_vacuum_passes_charge {β : ℝ} (hβ : 0 ≤ β)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let P := fun x => ∑ c : Flat a × (Flat a → Fin 3),
      bridgeCellPredictionLoss β (Finset.univ.filter
        (fun e : Tile a n => bridgeCellClass e = c)) x f
    vac μ h P ≤ 81 * (vac μ h (fun x => f x^2) -
      vac μ h (fun x => ratio μ k h f x ^ 2)) := by
  classical
  intro μ k h P
  let r := ratio μ k h f
  let D := fun x => ratio μ k h (fun Y => (f Y-r x)^2) x
  have rc : Continuous r := heat_ratio_continuous hβ f cf
  have hf : BM f := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image cf.abs).bddAbove
    exact ⟨cf.measurable,C,fun x => hC ⟨x,Set.mem_univ _,rfl⟩⟩
  have H := heat_ground (G := SUtwo) (a := a) (n := n) hβ
  have hc := heat_top_continuous (a := a) (n := n) hβ
  have pc : Continuous P := continuous_finsetSum _ fun c _ =>
    wilson_bridge_cell_prediction_loss_continuous hβ
      (Finset.univ.filter (fun e : Tile a n => bridgeCellClass e = c)) f cf
  have dc : Continuous D := by
    let X := Leaf SUtwo a n
    let l := lam μ k
    have kc := heatR_cont (G := SUtwo) (n := n) a β
    have den : Continuous (fun p : X × X => l*h p.1) := (hc.comp continuous_fst).const_mul _
    have W : Continuous (fun p : X × X => k p.1 p.2*h p.2/(l*h p.1)) :=
      (kc.mul (hc.comp continuous_snd)).div den
        (fun p => mul_ne_zero H.lam_pos.ne' (H.weight.pos p.1).ne')
    have dc' := continuous_probability_parameter_integral μ
      (W.mul (((cf.comp continuous_snd).sub (rc.comp continuous_fst)).pow 2))
    exact dc'.congr (fun x => (H.ratio_eq (fun Y => (f Y-r x)^2) x).symm)
  have le : vac μ h P ≤ 81 * vac μ h D := by
    have term : (∫ x, h x^2 * P x ∂μ) ≤ ∫ x, h x^2 * (81 * D x) ∂μ :=
      integral_mono
        ((hc.pow 2).mul pc |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hc.pow 2).mul (dc.const_mul 81) |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun x => mul_le_mul_of_nonneg_left (wilson_bridge_passes_charge hβ x f cf) (sq_nonneg _))
    unfold vac
    rw [← mul_div_assoc,← integral_const_mul]
    apply div_le_div_of_nonneg_right _ (H.sq_int_pos (μ := μ)).le
    have e : (∫ x, 81 * (h x^2 * D x) ∂μ) = ∫ x, h x^2 * (81 * D x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e]
    exact term
  have e : vac μ h D = vac μ h (fun x => f x^2) - vac μ h (fun x => r x^2) := by
    have hd := heat_vacuum_centered_loss hβ hf
    exact hd.trans (congrArg (fun g : Leaf SUtwo a n → ℝ =>
      vac μ h g - vac μ h (fun x => r x^2)) (funext fun x => (pow_two _).symm))
  exact le.trans_eq (congrArg (fun w : ℝ => 81*w) e)

/-- Summing the exact simultaneous pass charges through a whole block
costs only the two endpoint norms. Each charged row reads the actual
continuation through the earlier transfers in that block. -/
theorem wilson_block_passes_charge {β : ℝ} (hβ : 0 ≤ β)
    (f : Leaf SUtwo a n → ℝ) (cf : Continuous f) (j : ℕ) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let T := ratio μ k h
    let charge := fun φ => vac μ h (fun x => ∑ c : Flat a × (Flat a → Fin 3),
      bridgeCellPredictionLoss β (Finset.univ.filter
        (fun e : Tile a n => bridgeCellClass e = c)) x φ)
    let energy := fun φ => vac μ h (fun x => φ x^2)
    (∑ i ∈ Finset.range j, charge (T^[i] f)) ≤ 81 * (energy f - energy (T^[j] f)) := by
  classical
  intro μ k h T charge energy
  have cg (i : ℕ) : Continuous (T^[i] f) := by
    induction i with
    | zero => exact cf
    | succ i hi =>
      rw [Function.iterate_succ_apply']
      exact heat_ratio_continuous hβ _ hi
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have le : charge (T^[j] f) ≤ 81 * (energy (T^[j] f) - energy (T^[j+1] f)) := by
      rw [Function.iterate_succ_apply']
      exact wilson_vacuum_passes_charge hβ _ (cg j)
    linarith only [ih,le]


end
end Foundations.Substitutions.WilsonTick
