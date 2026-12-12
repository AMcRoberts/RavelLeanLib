import Foundations.Substitutions.WilsonTick.FieldContinuumBridgeRotation

/-! Match the full physical child by integrating over the far leaf and the
two threads of a two-slab bridge. A coupling may rearrange that auxiliary
data without changing either physical row. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Foundations.Spectral.MatchedTransport
open scoped ENNReal

noncomputable section

variable {n : Side} {a : Axis}

abbrev WilsonBridgeAux (a : Axis) (n : Side) :=
  Leaf SUtwo a n × Thread SUtwo a n × Thread SUtwo a n

def wilsonBridgeAuxHaar (a : Axis) (n : Side) : Measure (WilsonBridgeAux a n) :=
  (trans n SUtwo a).prod ((threads n SUtwo a).prod (threads n SUtwo a))

instance wilsonBridgeAuxHaar_probability (a : Axis) (n : Side) : IsProbabilityMeasure (wilsonBridgeAuxHaar a n) := by
  unfold wilsonBridgeAuxHaar
  infer_instance

/-- Full joint density on one realised bridge proposal and its child. -/
def wilsonBridgeJoint (β : ℝ) (x : Leaf SUtwo a n) (q : WilsonBridgeAux a n)
    (y : Leaf SUtwo a n) : ℝ :=
  threadedProposal β x q.1 q.2.1 q.2.2 * threadedMiddle β x q.1 q.2.1 q.2.2 y

set_option maxHeartbeats 450000 in
private theorem wilson_bridge_joint_bm {β : ℝ} (hβ : 0 ≤ β) (x : Leaf SUtwo a n) :
    BM (fun q : WilsonBridgeAux a n × Leaf SUtwo a n => wilsonBridgeJoint β x q.1 q.2) := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have hh : Ground μ k l h := heat_ground hβ
  let d := fun q : WilsonBridgeAux a n × Leaf SUtwo a n => h q.1.1 / (l^2 * h x)
  let A := fun q : WilsonBridgeAux a n × Leaf SUtwo a n => Slice.weight a β x q.2 q.1.2.1
  let B := fun q : WilsonBridgeAux a n × Leaf SUtwo a n => Slice.weight a β q.2 q.1.1 q.1.2.2
  have dBM : BM d := by
    have dh : BM (fun q : WilsonBridgeAux a n × Leaf SUtwo a n => h q.1.1) :=
      Replica.bm_comp hh.bm (measurable_fst.comp measurable_fst)
    simpa only [d,div_eq_mul_inv] using dh.mul (BM.const (l^2 * h x)⁻¹)
  have weightM : Measurable (fun (r : Leaf SUtwo a n × Leaf SUtwo a n × Thread SUtwo a n) =>
      Slice.weight a β r.1 r.2.1 r.2.2) := (weight_cont a β).measurable
  have ma : Measurable (fun q : WilsonBridgeAux a n × Leaf SUtwo a n => (x,q.2,q.1.2.1)) :=
    measurable_const.prodMk (measurable_snd.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have mb : Measurable (fun q : WilsonBridgeAux a n × Leaf SUtwo a n => (q.2,q.1.1,q.1.2.2)) :=
    measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have weightBound (r : Leaf SUtwo a n × Leaf SUtwo a n × Thread SUtwo a n) :
      |Slice.weight a β r.1 r.2.1 r.2.2| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (weight_pos a β r.1 r.2.1 r.2.2).le,
      weight_le_one hβ r.1 r.2.1 r.2.2⟩
  have aBM : BM A := by
    refine ⟨?_,1,?_⟩
    · change Measurable (fun q : WilsonBridgeAux a n × Leaf SUtwo a n =>
        Slice.weight a β x q.2 q.1.2.1)
      have am := weightM.comp ma
      exact am
    · intro q
      change |Slice.weight a β x q.2 q.1.2.1| ≤ 1
      exact weightBound (x,q.2,q.1.2.1)
  have bBM : BM B := by
    refine ⟨?_,1,?_⟩
    · change Measurable (fun q : WilsonBridgeAux a n × Leaf SUtwo a n =>
        Slice.weight a β q.2 q.1.1 q.1.2.2)
      have bm := weightM.comp mb
      exact bm
    · intro q
      change |Slice.weight a β q.2 q.1.1 q.1.2.2| ≤ 1
      exact weightBound (q.2,q.1.1,q.1.2.2)
  have eq : (fun q : WilsonBridgeAux a n × Leaf SUtwo a n => wilsonBridgeJoint β x q.1 q.2) =
      fun q => d q * (A q * B q) := by
    funext q
    exact threaded_proposal_factor β x q.2 q.1.1 q.1.2.1 q.1.2.2
  rw [eq]
  exact dBM.mul (aBM.mul bBM)

theorem wilson_bridge_joint_marginal {β : ℝ} (hβ : 0 ≤ β) (x y : Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    (∫ q, wilsonBridgeJoint β x q y ∂wilsonBridgeAuxHaar a n) = rowDensity μ k h x y := by
  intro μ k h
  let τ := threads n SUtwo a
  have bm := wilson_bridge_joint_bm (a := a) hβ x
  have outer : Integrable (fun q => wilsonBridgeJoint β x q y) (μ.prod (τ.prod τ)) :=
    (Replica.bm_comp bm (measurable_id.prodMk measurable_const)).int
  have inner (z : Leaf SUtwo a n) :
      Integrable (fun uv : Thread SUtwo a n × Thread SUtwo a n =>
        wilsonBridgeJoint β x (z,uv) y) (τ.prod τ) :=
    (Replica.bm_comp bm ((measurable_const.prodMk measurable_id).prodMk measurable_const)).int
  change (∫ q, wilsonBridgeJoint β x q y ∂(μ.prod (τ.prod τ))) = _
  rw [integral_prod _ outer]
  simp_rw [fun z => integral_prod _ (inner z)]
  exact threaded_proposal_reroot hβ x y

private theorem coupled_row_mixture {X S Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Ω]
    [Nonempty X] [Nonempty S] [Nonempty Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (α : Measure S) [IsProbabilityMeasure α]
    (ν : Measure Ω) (L R : Ω → S)
    (hl : MeasurePreserving L ν α) (hr : MeasurePreserving R ν α)
    (p q : S × X → ℝ) (hp : BM p) (hq : BM q)
    (a b : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ)
    (left : ∀ y, ∫ t, p (t,y) ∂α = a y) (right : ∀ y, ∫ t, q (t,y) ∂α = b y) :
    (∫ t, ∫ y, min (p (L t,y)) (q (R t,y)) ∂μ ∂ν) ≤ ∫ y, min (a y) (b y) ∂μ := by
  have nuProb : IsProbabilityMeasure ν := ⟨by
    have eq := Measure.map_apply (μ := ν) hl.measurable MeasurableSet.univ
    rw [Set.preimage_univ,hl.map_eq,measure_univ] at eq
    exact eq.symm⟩
  let f := fun z : Ω × X => p (L z.1,z.2)
  let g := fun z : Ω × X => q (R z.1,z.2)
  have fm : Measurable (fun z : Ω × X => (L z.1,z.2)) :=
    (hl.measurable.comp measurable_fst).prodMk measurable_snd
  have gm : Measurable (fun z : Ω × X => (R z.1,z.2)) :=
    (hr.measurable.comp measurable_fst).prodMk measurable_snd
  have fb : BM f := Replica.bm_comp hp fm
  have gb : BM g := Replica.bm_comp hq gm
  have mi : Integrable (fun z => min (f z) (g z)) (ν.prod μ) := fb.int.inf gb.int
  change (∫ t, ∫ y, min (f (t,y)) (g (t,y)) ∂μ ∂ν) ≤ _
  rw [integral_integral_swap (f := fun t y => min (f (t,y)) (g (t,y))) mi]
  apply integral_mono mi.integral_prod_right (ha.inf hb)
  intro y
  change (∫ t, min (f (t,y)) (g (t,y)) ∂ν) ≤ min (a y) (b y)
  have fl : Integrable (fun t => p (t,y)) α :=
    (Replica.bm_comp hp (measurable_id.prodMk measurable_const)).int
  have gr : Integrable (fun t => q (t,y)) α :=
    (Replica.bm_comp hq (measurable_id.prodMk measurable_const)).int
  have lf : (∫ t, f (t,y) ∂ν) = a y := by
    change (∫ t, p (L t,y) ∂ν) = _
    have hm : AEStronglyMeasurable (fun t => p (t,y)) (ν.map L) := by
      rw [hl.map_eq]
      exact fl.aestronglyMeasurable
    rw [← integral_map hl.measurable.aemeasurable hm, hl.map_eq, left]
  have rg : (∫ t, g (t,y) ∂ν) = b y := by
    change (∫ t, q (R t,y) ∂ν) = _
    have hm : AEStronglyMeasurable (fun t => q (t,y)) (ν.map R) := by
      rw [hr.map_eq]
      exact gr.aestronglyMeasurable
    rw [← integral_map hr.measurable.aemeasurable hm, hr.map_eq, right]
  rw [← lf,← rg]
  exact mix_child_match _ _ (hl.integrable_comp_of_integrable fl) (hr.integrable_comp_of_integrable gr)

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]

set_option backward.isDefEq.respectTransparency false in
/-- Pair the auxiliary futures and gauge frames before comparing the
middle children. The integrated common mass is available to the true
physical rows for every coupling of the reference auxiliary law. -/
theorem wilson_row_common_from_coupled_bridges {β : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) (ν : Measure Ω)
    (left right : Ω → WilsonBridgeAux a n)
    (hl : MeasurePreserving left ν (wilsonBridgeAuxHaar a n))
    (hr : MeasurePreserving right ν (wilsonBridgeAuxHaar a n)) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    (∫ t, ∫ y, min (wilsonBridgeJoint β x (left t) y) (wilsonBridgeJoint β w (right t) y)
      ∂μ ∂ν) ≤ rowCommon μ k h (x,w) := by
  intro μ k h
  have intRow (V : Leaf SUtwo a n) : Integrable (rowDensity μ k h V) μ :=
    ((slab_bounds hβ).rowDensity_bm (μ := μ) (heat_ground hβ).bm V).int
  exact coupled_row_mixture μ (wilsonBridgeAuxHaar a n) ν left right hl hr _ _
    (wilson_bridge_joint_bm hβ x) (wilson_bridge_joint_bm hβ w)
    _ _ (intRow x) (intRow w) (wilson_bridge_joint_marginal hβ x) (wilson_bridge_joint_marginal hβ w)


/-- Simultaneously rotate the far leaf and middle child. The same
relative rotation is transported through the two retained threads. -/
def bridgeRotateJoint (x w : Leaf SUtwo a n)
    (p : WilsonBridgeAux a n × Leaf SUtwo a n) :
    WilsonBridgeAux a n × Leaf SUtwo a n :=
  (bridgeRotateProposal x w p.1,
    bridgeRotateLeaf (bridgeRelativeRotation x w p.1.2.1) p.2)

theorem bridge_rotate_joint_preserving (x w : Leaf SUtwo a n) :
    let ν := (wilsonBridgeAuxHaar a n).prod (trans n SUtwo a)
    MeasurePreserving (bridgeRotateJoint x w) ν ν := by
  intro ν
  have h : MeasurePreserving (bridgeRotateProposal x w) (wilsonBridgeAuxHaar a n)
      (wilsonBridgeAuxHaar a n) := bridge_rotate_proposal_preserving x w
  have measurableChild : Measurable (fun p : WilsonBridgeAux a n × Leaf SUtwo a n =>
      bridgeRotateLeaf (bridgeRelativeRotation x w p.1.2.1) p.2) := by
    apply measurable_pi_lambda
    intro e
    have eval (i : Row a n) :
        Measurable (fun p : WilsonBridgeAux a n × Leaf SUtwo a n => p.1.2.1 i) :=
      (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have in' (Y : Leaf SUtwo a n) :
        Measurable (fun p : WilsonBridgeAux a n × Leaf SUtwo a n => repaint a Y p.1.2.1⁻¹ e) := by
      simp only [repaint,Pi.inv_apply,inv_inv]
      exact ((eval _).inv.mul measurable_const).mul (eval _)
    exact ((in' w).mul (in' x).inv).mul ((measurable_pi_apply _).comp measurable_snd)
  exact h.skew_product measurableChild (Filter.Eventually.of_forall fun q =>
    (bridge_rotate_leaf_preserving (bridgeRelativeRotation x w q.2.1)).map_eq)

private theorem wilson_bridge_joint_integral_readout {β : ℝ} (hβ : 0 ≤ β)
    (X : Leaf SUtwo a n) {f : Leaf SUtwo a n → ℝ} (hf : BM f) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    (∫ p : WilsonBridgeAux a n × Leaf SUtwo a n, wilsonBridgeJoint β X p.1 p.2 * f p.2
      ∂((wilsonBridgeAuxHaar a n).prod μ)) = ratio μ k h f X := by
  intro μ k h
  have hh := wilson_bridge_joint_bm (a := a) hβ X
  have fBM : BM (fun p : WilsonBridgeAux a n × Leaf SUtwo a n => f p.2) :=
    Replica.bm_comp hf measurable_snd
  have int := (hh.mul fBM).int (μ := (wilsonBridgeAuxHaar a n).prod μ)
  have : SFinite (wilsonBridgeAuxHaar a n) := by
    unfold wilsonBridgeAuxHaar
    infer_instance
  rw [integral_prod_symm _ int]
  simp_rw [integral_mul_const, wilson_bridge_joint_marginal hβ X]
  exact integral_rowDensity_mul h f X

/-- Transfer the rotated comparison to the original physical row.
The overlap is taken under the full bridge joint densities, retaining
the auxiliary proposal weights. The transported test is exactly the
same test when it reads outside the edited links. -/
theorem wilson_physical_readout_from_joint_rotation
    {β : ℝ} (hβ : 0 ≤ β) (x w : Leaf SUtwo a n) (B : Finset (Tile a n))
    (agree : ∀ e ∉ B, x e = w e) {f : Leaf SUtwo a n → ℝ} (hf : BM f)
    (exterior : ∀ Y Z : Leaf SUtwo a n, (∀ e ∉ B, Y e = Z e) → f Y = f Z)
    {lo hi c : ℝ} (bounds : ∀ Y, lo ≤ f Y ∧ f Y ≤ hi) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let ν := (wilsonBridgeAuxHaar a n).prod μ
    let p := fun q : WilsonBridgeAux a n × Leaf SUtwo a n => wilsonBridgeJoint β x q.1 q.2
    let q := fun t : WilsonBridgeAux a n × Leaf SUtwo a n =>
      let v := bridgeRotateJoint x w t
      wilsonBridgeJoint β w v.1 v.2
    c ≤ (∫ t, min (p t) (q t) ∂ν) →
    |ratio μ k h f w - ratio μ k h f x| ≤ (1-c)*(hi-lo) := by
  intro μ k h ν p q common
  let T := bridgeRotateJoint x w
  let P := WilsonBridgeAux a n × Leaf SUtwo a n
  let D := fun t : P => wilsonBridgeJoint β w t.1 t.2
  let F := fun t : P => f t.2
  have bmD : BM D := wilson_bridge_joint_bm hβ w
  have bmP : BM p := wilson_bridge_joint_bm hβ x
  have pres : MeasurePreserving T ν ν := bridge_rotate_joint_preserving x w
  have bmQ : BM q := Replica.bm_comp bmD pres.measurable
  have bmF : BM F := Replica.bm_comp hf measurable_snd
  have fixed (t : P) : F (T t) = F t := by
    apply exterior
    intro e he
    simp [T,bridgeRotateJoint,bridgeRotateLeaf,bridgeRelativeRotation,repaint,agree e he]
  have transport (g : P → ℝ) (hg : Measurable g) :
      (∫ t, g (T t) ∂ν) = ∫ t, g t ∂ν := by
    rw [← integral_map pres.measurable.aemeasurable
      (by rw [pres.map_eq]; exact hg.aestronglyMeasurable),pres.map_eq]
  have eP : (∫ t, p t * F t ∂ν) = ratio μ k h f x :=
    wilson_bridge_joint_integral_readout hβ x hf
  have eQ : (∫ t, q t * F t ∂ν) = ratio μ k h f w := by
    have e := transport (fun t => D t * F t) (bmD.1.mul bmF.1)
    change (∫ t, q t * F (T t) ∂ν) = _ at e
    simp_rw [fixed] at e
    exact e.trans (wilson_bridge_joint_integral_readout hβ w hf)
  have mass (Y : Leaf SUtwo a n) :
      (∫ t : P, wilsonBridgeJoint β Y t.1 t.2 ∂ν) = 1 := by
    have e := wilson_bridge_joint_integral_readout (f := fun _ => 1) hβ Y (BM.const 1)
    simp only [mul_one] at e
    rw [e,← integral_rowDensity_mul]
    simp only [mul_one]
    exact (slab_bounds hβ).rowDensity_one (μ := μ) (heat_ground hβ).weight Y
  have pMass : ∫ t, p t ∂ν = 1 := mass x
  have qMass : ∫ t, q t ∂ν = 1 := (transport D bmD.1).trans (mass w)
  rw [← eP,← eQ]
  exact Foundations.Spectral.MatchedExchange.oscillation_of_overlap p q F bmP.int bmQ.int
    (bmP.mul bmF).int (bmQ.mul bmF).int pMass qMass
    ((bounds x).1.trans (bounds x).2) (fun t => bounds t.2) common


/-- The factor at the two outer leaves of the actual bridge joint
density. It retains the vacuum ground-state ratio. -/
def bridgeBoundaryWeight (β : ℝ) (x z : Leaf SUtwo a n) : ℝ :=
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  (h z / (l^2*h x)) * (evenPart a β x * evenPart a β z *
    Real.exp (-β * (2 * Fintype.card (Tile a n))))

theorem bridgeBoundaryWeight_pos {β : ℝ} (hβ : 0 ≤ β) (x z : Leaf SUtwo a n) :
    0 < bridgeBoundaryWeight β x z := by
  have h := heat_ground (G := SUtwo) (n := n) (a := a) hβ
  unfold bridgeBoundaryWeight evenPart
  exact mul_pos (div_pos (h.weight.pos z) (mul_pos (pow_pos h.lam_pos 2) (h.weight.pos x)))
    (by positivity)

theorem wilson_bridge_joint_eq_boundary (β : ℝ) (x : Leaf SUtwo a n)
    (q : WilsonBridgeAux a n) (y : Leaf SUtwo a n) :
    wilsonBridgeJoint β x q y = bridgeBoundaryWeight β x q.1 *
      Real.exp (middleScore β (endSignal x q.1 q.2.1 q.2.2) y) := by
  unfold wilsonBridgeJoint
  rw [threaded_proposal_factor,threaded_middle_factor]
  unfold bridgeBoundaryWeight
  ring

/-- The full rotated bridge density has an exact action ratio. The
conditional spatial action and the outer Wilson vacuum weights are
the only factors in this ratio. -/
theorem wilson_bridge_joint_rotation_ratio {β : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) (p : WilsonBridgeAux a n × Leaf SUtwo a n) :
    let q := bridgeRotateJoint x w p
    wilsonBridgeJoint β w q.1 q.2 =
      wilsonBridgeJoint β x p.1 p.2 *
        ((bridgeBoundaryWeight β w q.1.1 / bridgeBoundaryWeight β x p.1.1) *
        Real.exp (-(β*(potential a q.2 - potential a p.2)))) := by
  intro q
  have rot := bridge_rotation_middle_score β x w p.2 p.1.1 p.1.2.1 p.1.2.2
  change middleScore β (endSignal w q.1.1 q.1.2.1 q.1.2.2) q.2 =
    middleScore β (endSignal x p.1.1 p.1.2.1 p.1.2.2) p.2 -
      β * (potential a q.2 - potential a p.2) at rot
  rw [wilson_bridge_joint_eq_boundary,wilson_bridge_joint_eq_boundary,
    rot,sub_eq_add_neg,Real.exp_add]
  field_simp [(bridgeBoundaryWeight_pos hβ x p.1.1).ne']


private theorem wilson_bridge_joint_lower {β : ℝ} (hβ : 0 ≤ β) (x : Leaf SUtwo a n) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : WilsonBridgeAux a n × Leaf SUtwo a n,
      c ≤ wilsonBridgeJoint β x p.1 p.2 := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  let δ := Real.exp (-β * slabRange a n)
  have hh : Ground μ k l h := heat_ground hβ
  obtain ⟨m,hm,hmin⟩ := hh.low
  have den : 0 < l^2 * h x := mul_pos (pow_pos hh.lam_pos _) (hh.weight.pos _)
  refine ⟨(m/(l^2*h x))*δ^2, mul_pos (div_pos hm den) (pow_pos (Real.exp_pos _) _),?_⟩
  intro p
  rw [wilsonBridgeJoint,threaded_proposal_factor]
  change _ ≤ h p.1.1 / (l^2 * h x) *
    (Slice.weight a β x p.2 p.1.2.1 * Slice.weight a β p.2 p.1.1 p.1.2.2)
  exact mul_le_mul (div_le_div_of_nonneg_right (hmin _) den.le)
    (by
      rw [pow_two]
      exact mul_le_mul (weight_low hβ x p.2 p.1.2.1) (weight_low hβ p.2 p.1.1 p.1.2.2)
        (Real.exp_pos _).le (weight_pos a β x p.2 p.1.2.1).le)
    (sq_nonneg _) (div_nonneg (hh.weight.pos _).le den.le)

/-- After the complete change of variables the proposal weights
normalize exactly. A single inverse-likelihood moment on the full
joint law bounds the difference of the physical exterior readouts. -/
theorem wilson_physical_readout_from_inverse_moment
    {β : ℝ} (hβ : 0 ≤ β) (x w : Leaf SUtwo a n) (B : Finset (Tile a n))
    (agree : ∀ e ∉ B, x e = w e) {f : Leaf SUtwo a n → ℝ} (hf : BM f)
    (exterior : ∀ Y Z : Leaf SUtwo a n, (∀ e ∉ B, Y e = Z e) → f Y = f Z)
    {lo hi L : ℝ} (bounds : ∀ Y, lo ≤ f Y ∧ f Y ≤ hi) (L0 : 0 ≤ L) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let ν := (wilsonBridgeAuxHaar a n).prod μ
    let p := fun q : WilsonBridgeAux a n × Leaf SUtwo a n => wilsonBridgeJoint β x q.1 q.2
    let q := fun t : WilsonBridgeAux a n × Leaf SUtwo a n =>
      let v := bridgeRotateJoint x w t
      wilsonBridgeJoint β w v.1 v.2
    (∫ t, p t ^ 2 / q t ∂ν) ≤ L →
    |ratio μ k h f w - ratio μ k h f x| ≤ (1 - 1/(1+L))*(hi-lo) := by
  intro μ k h ν p q budget
  let P := WilsonBridgeAux a n × Leaf SUtwo a n
  let T := bridgeRotateJoint x w
  let D := fun t : P => wilsonBridgeJoint β w t.1 t.2
  let R := fun t : P => q t / p t
  have pres : MeasurePreserving T ν ν := bridge_rotate_joint_preserving x w
  have bD : BM D := wilson_bridge_joint_bm hβ w
  have bp : BM p := wilson_bridge_joint_bm hβ x
  have bq : BM q := Replica.bm_comp bD pres.measurable
  obtain ⟨cx,hcx,lx⟩ := wilson_bridge_joint_lower hβ x
  obtain ⟨cw,hcw,lw⟩ := wilson_bridge_joint_lower hβ w
  have hP (t : P) : 0 < p t := hcx.trans_le (lx t)
  have hQ (t : P) : 0 < q t := hcw.trans_le (lw (T t))
  have eq (t : P) : p t * R t = q t := by
    unfold R
    rw [mul_div_left_comm,div_self (hP t).ne',mul_one]
  have eqInv (t : P) : p t / R t = p t^2 / q t := by
    unfold R
    rw [div_div_eq_mul_div,pow_two]
  have ii : Integrable (fun t => p t / R t) ν := by
    simp_rw [eqInv]
    obtain ⟨C,hC⟩ := bp.2
    refine Integrable.of_bound (((bp.1.pow_const 2).div bq.1).aestronglyMeasurable) (C^2/cw)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (hQ t).le)]
    exact div_le_div₀ (sq_nonneg _) (by
      rw [← sq_abs (p t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2) hcw (lw (T t))
  have mass (Y : Leaf SUtwo a n) :
      (∫ t : P, wilsonBridgeJoint β Y t.1 t.2 ∂ν) = 1 := by
    have e := wilson_bridge_joint_integral_readout (f := fun _ => 1) hβ Y (BM.const 1)
    simp only [mul_one] at e
    rw [e,← integral_rowDensity_mul]
    simp only [mul_one]
    exact (slab_bounds hβ).rowDensity_one (μ := μ) (heat_ground hβ).weight Y
  have pm : ∫ t, p t ∂ν = 1 := mass x
  have ip : Integrable (fun t => p t * R t) ν := by simpa only [eq] using bq.int (μ := ν)
  have hlo := Foundations.Spectral.MatchedExchange.overlap_of_likelihood_moments p R bp.int ip ii (fun t => (hP t).le)
    (fun t => div_pos (hQ t) (hP t)) pm zero_lt_one L0 (by
      simp_rw [one_mul,eqInv]
      exact budget)
  simp only [div_one,eq] at hlo
  exact wilson_physical_readout_from_joint_rotation hβ x w B agree hf exterior bounds hlo

/-- The physical one-child law before taking the gauge quotient. -/
def wilsonPhysicalChildLaw (β : ℝ) (X : Leaf SUtwo a n) : Measure (Leaf SUtwo a n) :=
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  μ.withDensity (fun Y => ENNReal.ofReal (rowDensity μ k (top μ k) X Y))

/-- Pair a bridge with its relative rotation and retain their common
weight. Both children come from the same auxiliary draw. -/
def wilsonRotatedBridgePair (β : ℝ) (x w : Leaf SUtwo a n) :
    Measure (Leaf SUtwo a n × Leaf SUtwo a n) :=
  let ν := (wilsonBridgeAuxHaar a n).prod (trans n SUtwo a)
  let T := bridgeRotateJoint x w
  let c := fun p : WilsonBridgeAux a n × Leaf SUtwo a n =>
    ENNReal.ofReal (min (wilsonBridgeJoint β x p.1 p.2)
      (wilsonBridgeJoint β w (T p).1 (T p).2))
  (ν.withDensity c).map (fun p => (p.2, (T p).2))

private theorem wilson_bridge_child_measure {β : ℝ} (hβ : 0 ≤ β)
    (x : Leaf SUtwo a n) :
    let ν := (wilsonBridgeAuxHaar a n).prod (trans n SUtwo a)
    (ν.withDensity (fun p => ENNReal.ofReal (wilsonBridgeJoint β x p.1 p.2))).map Prod.snd =
      wilsonPhysicalChildLaw β x := by
  intro ν
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let d := fun p : WilsonBridgeAux a n × Leaf SUtwo a n => wilsonBridgeJoint β x p.1 p.2
  let r := rowDensity μ k h x
  ext S hS
  change (ν.withDensity (fun p => ENNReal.ofReal (d p))).map Prod.snd S =
    μ.withDensity (fun Y => ENNReal.ofReal (r Y)) S
  rw [Measure.map_apply measurable_snd hS, withDensity_apply _ (measurable_snd hS),
    withDensity_apply _ hS, ← lintegral_indicator (measurable_snd hS), ← lintegral_indicator hS]
  let f : Leaf SUtwo a n → ℝ := S.indicator (fun _ => 1)
  have bf : BM f := ⟨measurable_const.indicator hS,1,fun v => by
    by_cases hv : v ∈ S <;> simp [f,hv]⟩
  have f0 (Y : Leaf SUtwo a n) : 0 ≤ f Y := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have g0 (p : WilsonBridgeAux a n × Leaf SUtwo a n) : 0 ≤ d p := by
    unfold d wilsonBridgeJoint
    rw [threaded_proposal_factor]
    exact mul_nonneg (div_nonneg ((heat_ground hβ).weight.pos _).le
      (mul_nonneg (sq_nonneg _) ((heat_ground hβ).weight.pos _).le))
      (mul_nonneg (weight_pos _ _ _ _ _).le (weight_pos _ _ _ _ _).le)
  have r0 (Y : Leaf SUtwo a n) : 0 ≤ r Y :=
    (slab_bounds hβ).rowDensity_nonneg (heat_ground hβ).weight x Y
  have eq₁ (p : WilsonBridgeAux a n × Leaf SUtwo a n) :
      (Prod.snd ⁻¹' S).indicator (fun p => ENNReal.ofReal (d p)) p =
        ENNReal.ofReal (d p * f p.2) := by
    by_cases e : p.2 ∈ S <;> simp [Set.indicator, f, e]
  have eq₂ (Y : Leaf SUtwo a n) :
      S.indicator (fun Y => ENNReal.ofReal (r Y)) Y = ENNReal.ofReal (r Y * f Y) := by
    by_cases e : Y ∈ S <;> simp [Set.indicator, f, e]
  simp_rw [eq₁,eq₂]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((wilson_bridge_joint_bm hβ x).mul (Replica.bm_comp bf measurable_snd)).int
      (Filter.Eventually.of_forall fun p => mul_nonneg (g0 p) (f0 p.2)),
    ← ofReal_integral_eq_lintegral_ofReal
      (((slab_bounds hβ).rowDensity_bm (heat_ground hβ).bm x).mul bf).int
      (Filter.Eventually.of_forall fun Y => mul_nonneg (r0 Y) (f0 Y)),
    wilson_bridge_joint_integral_readout hβ x bf, integral_rowDensity_mul]

private theorem map_pulled_density {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {T : P → P} (hT : MeasurePreserving T ν ν) {g : P → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (fun p => g (T p))).map T = ν.withDensity g := by
  ext S hS
  rw [Measure.map_apply hT.measurable hS, withDensity_apply _ (hT.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (hT.measurable hS), ← lintegral_indicator hS]
  change (∫⁻ p, S.indicator g (T p) ∂ν) = ∫⁻ p, S.indicator g p ∂ν
  rw [← lintegral_map (hg.indicator hS) hT.measurable, hT.map_eq]

/-- The obvious shared-draw pair is a genuine subcoupling of the two
physical rows. Restricting to the common bridge weight keeps the
correct marginals even when the two Wilson densities differ. -/
theorem wilson_rotated_bridge_pair_marginals {β : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) :
    (wilsonRotatedBridgePair β x w).map Prod.fst ≤ wilsonPhysicalChildLaw β x ∧
    (wilsonRotatedBridgePair β x w).map Prod.snd ≤ wilsonPhysicalChildLaw β w := by
  let ν := (wilsonBridgeAuxHaar a n).prod (trans n SUtwo a)
  let T := bridgeRotateJoint x w
  let p := fun u : WilsonBridgeAux a n × Leaf SUtwo a n => ENNReal.ofReal (wilsonBridgeJoint β x u.1 u.2)
  let q := fun u : WilsonBridgeAux a n × Leaf SUtwo a n => ENNReal.ofReal (wilsonBridgeJoint β w u.1 u.2)
  let c := fun u : WilsonBridgeAux a n × Leaf SUtwo a n =>
    ENNReal.ofReal (min (wilsonBridgeJoint β x u.1 u.2) (wilsonBridgeJoint β w (T u).1 (T u).2))
  let F := fun u : WilsonBridgeAux a n × Leaf SUtwo a n => (u.2,(T u).2)
  have ht : MeasurePreserving T ν ν := bridge_rotate_joint_preserving x w
  have mf : Measurable F := measurable_snd.prodMk (measurable_snd.comp ht.measurable)
  have l : ν.withDensity c ≤ ν.withDensity p :=
    withDensity_mono (Filter.Eventually.of_forall fun u => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have r : ν.withDensity c ≤ ν.withDensity (fun u => q (T u)) :=
    withDensity_mono (Filter.Eventually.of_forall fun u => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have mq : Measurable q := (wilson_bridge_joint_bm hβ w).1.ennreal_ofReal
  change ((ν.withDensity c).map F).map Prod.fst ≤ _ ∧ ((ν.withDensity c).map F).map Prod.snd ≤ _
  rw [Measure.map_map measurable_fst mf, Measure.map_map measurable_snd mf]
  change (ν.withDensity c).map Prod.snd ≤ _ ∧ (ν.withDensity c).map (Prod.snd ∘ T) ≤ _
  constructor
  · exact (Measure.map_mono l measurable_snd).trans_eq (wilson_bridge_child_measure hβ x)
  · rw [← Measure.map_map measurable_snd ht.measurable]
    apply (Measure.map_mono (Measure.map_mono r ht.measurable) measurable_snd).trans
    rw [map_pulled_density ht mq]
    exact (wilson_bridge_child_measure hβ w).le

/-- The shared bridge draw can move disagreement only on links where
the incoming parents already disagree. -/
theorem wilson_rotated_bridge_pair_link_agreement (β : ℝ) (x w : Leaf SUtwo a n)
    (e : Tile a n) (same : x e = w e) :
    ∀ᵐ t ∂wilsonRotatedBridgePair β x w, t.1 e = t.2 e := by
  unfold wilsonRotatedBridgePair
  have ht := bridge_rotate_joint_preserving x w
  have mf : Measurable (fun p : WilsonBridgeAux a n × Leaf SUtwo a n => (p.2,(bridgeRotateJoint x w p).2)) :=
    measurable_snd.prodMk (measurable_snd.comp ht.measurable)
  apply (ae_map_iff mf.aemeasurable
    (measurableSet_eq_fun ((measurable_pi_apply e).comp measurable_fst)
      ((measurable_pi_apply e).comp measurable_snd))).2
  filter_upwards with p
  change p.2 e = (bridgeRotateJoint x w p).2 e
  simp [bridgeRotateJoint,bridgeRotateLeaf,bridgeRelativeRotation,repaint,same]

/-- The retained mass is exactly the common part of the two full
bridge weights pulled back to the shared draw. -/
theorem wilson_rotated_bridge_pair_mass {β : ℝ} (hβ : 0 ≤ β) (x w : Leaf SUtwo a n) :
    let ν := (wilsonBridgeAuxHaar a n).prod (trans n SUtwo a)
    let T := bridgeRotateJoint x w
    let c := fun p : WilsonBridgeAux a n × Leaf SUtwo a n =>
      min (wilsonBridgeJoint β x p.1 p.2) (wilsonBridgeJoint β w (T p).1 (T p).2)
    wilsonRotatedBridgePair β x w Set.univ = ENNReal.ofReal (∫ p, c p ∂ν) := by
  intro ν T c
  have ht : MeasurePreserving T ν ν := bridge_rotate_joint_preserving x w
  have mf : Measurable (fun p : WilsonBridgeAux a n × Leaf SUtwo a n => (p.2,(T p).2)) :=
    measurable_snd.prodMk (measurable_snd.comp ht.measurable)
  have hp := wilson_bridge_joint_bm hβ x
  have hq := Replica.bm_comp (wilson_bridge_joint_bm hβ w) ht.measurable
  obtain ⟨_,c₀,cmin⟩ := wilson_bridge_joint_lower hβ x
  obtain ⟨_,d₀,dmin⟩ := wilson_bridge_joint_lower hβ w
  unfold wilsonRotatedBridgePair
  rw [Measure.map_apply mf MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (hp.int.inf hq.int)
    (Filter.Eventually.of_forall fun p =>
      le_min (c₀.le.trans (cmin p)) (d₀.le.trans (dmin (T p))))).symm

theorem wilson_physical_child_probability {β : ℝ} (hβ : 0 ≤ β) (x : Leaf SUtwo a n) :
    IsProbabilityMeasure (wilsonPhysicalChildLaw β x) := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let r := rowDensity μ k h x
  have B := slab_bounds (G := SUtwo) (n := n) (a := a) hβ
  have G := heat_ground (G := SUtwo) (n := n) (a := a) hβ
  constructor
  change μ.withDensity (fun Y => ENNReal.ofReal (r Y)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (B.rowDensity_bm G.bm x).int
      (Filter.Eventually.of_forall fun Y => B.rowDensity_nonneg G.weight x Y),
    B.rowDensity_one G.weight, ENNReal.ofReal_one]

private theorem complete_subcoupling {Y : Type*} [MeasurableSpace Y] (u v : Measure Y)
    [IsProbabilityMeasure u] [IsProbabilityMeasure v] (c : Measure (Y × Y))
    (cx : c.map Prod.fst ≤ u) (cy : c.map Prod.snd ≤ v) :
    ∃ π : Measure (Y × Y), c ≤ π ∧ π.map Prod.fst = u ∧ π.map Prod.snd = v := by
  let r := u - c.map Prod.fst
  let s := v - c.map Prod.snd
  have : IsFiniteMeasure (c.map Prod.fst) := isFiniteMeasure_of_le u cx
  have : IsFiniteMeasure (c.map Prod.snd) := isFiniteMeasure_of_le v cy
  have er : r + c.map Prod.fst = u := Measure.sub_add_cancel_of_le cx
  have es : s + c.map Prod.snd = v := Measure.sub_add_cancel_of_le cy
  have counts : s Set.univ = r Set.univ := by
    unfold s r
    rw [Measure.sub_apply MeasurableSet.univ cy, Measure.sub_apply MeasurableSet.univ cx,
      show v Set.univ = 1 from measure_univ, show u Set.univ = 1 from measure_univ,
      Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ]
  let m := r Set.univ
  by_cases m0 : m = 0
  · have r0 : r = 0 := Measure.measure_univ_eq_zero.mp m0
    have s0 : s = 0 := Measure.measure_univ_eq_zero.mp (counts.trans m0)
    rw [r0,zero_add] at er
    rw [s0,zero_add] at es
    exact ⟨c,le_rfl,er,es⟩
  let fill : Measure (Y × Y) := m⁻¹ • (r.prod s)
  have finite : m ≠ ∞ := measure_ne_top r Set.univ
  have first : fill.map Prod.fst = r := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS]
    change (m⁻¹ • r.prod s) (Prod.fst ⁻¹' S) = r S
    rw [show Prod.fst ⁻¹' S = S ×ˢ Set.univ by ext p; simp,
      Measure.smul_apply, Measure.prod_prod, smul_eq_mul, counts]
    change m⁻¹ * (r S * m) = r S
    rw [mul_comm (r S) m, ENNReal.inv_mul_cancel_left m0 finite]
  have second : fill.map Prod.snd = s := by
    ext S hS
    rw [Measure.map_apply measurable_snd hS]
    change (m⁻¹ • r.prod s) (Prod.snd ⁻¹' S) = s S
    rw [show Prod.snd ⁻¹' S = Set.univ ×ˢ S by ext p; simp,
      Measure.smul_apply, Measure.prod_prod, smul_eq_mul]
    exact ENNReal.inv_mul_cancel_left m0 finite
  refine ⟨fill+c, ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_left bot_le
  · rw [Measure.map_add _ _ measurable_fst, first, er]
  · rw [Measure.map_add _ _ measurable_snd, second, es]

/-- The shared-draw match extends to a coupling with the exact two
physical child marginals. Only the remaining unpaired weight needs
the independent product. -/
theorem wilson_rotated_bridge_pair_completion {β : ℝ} (hβ : 0 ≤ β) (x w : Leaf SUtwo a n) :
    ∃ π : Measure (Leaf SUtwo a n × Leaf SUtwo a n),
      wilsonRotatedBridgePair β x w ≤ π ∧
      π.map Prod.fst = wilsonPhysicalChildLaw β x ∧ π.map Prod.snd = wilsonPhysicalChildLaw β w := by
  have := wilson_physical_child_probability hβ x
  have := wilson_physical_child_probability hβ w
  obtain ⟨left,right⟩ := wilson_rotated_bridge_pair_marginals hβ x w
  exact complete_subcoupling _ _ _ left right

end
end Foundations.Substitutions.WilsonTick
