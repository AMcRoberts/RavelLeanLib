import Foundations.Substitutions.WilsonTick.FieldContinuumBlockMatch
import Foundations.Substitutions.WilsonTick.FieldContinuumPinnedExchange
import Mathlib.Topology.Bases

/-! The Wilson return carrier modulo the independent gauge frames of
the two leaves. Taking the quotient commutes with the physical rows,
the common-child match, and every residual cut. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped BigOperators ENNReal

noncomputable section

variable {n : Side} {a : Axis}

def gaugeLeafSetoid (a : Axis) (n : Side) : Setoid (Leaf SUtwo a n) where
  r X Y := ∃ s : Thread SUtwo a n, repaint a Y s = X
  iseqv := by
    constructor
    · intro x
      exact ⟨1,repaint_one a x⟩
    · rintro x y ⟨s,hs⟩
      refine ⟨s⁻¹,?_⟩
      rw [← hs,repaint_split,inv_mul_cancel,repaint_one]
    · rintro x y z ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s*t,by rw [← repaint_split,ht,hs]⟩

/-- The physical leaf retains its full gauge orbit. -/
abbrev GaugeLeaf (a : Axis) (n : Side) := Quotient (gaugeLeafSetoid a n)

def gaugeLeaf (X : Leaf SUtwo a n) : GaugeLeaf a n := Quotient.mk _ X

theorem gauge_leaf_quotient : IsOpenQuotientMap (gaugeLeaf (a := a) (n := n)) := by
  refine ⟨Quotient.mk_surjective,continuous_quot_mk,?_⟩
  intro V hv
  change IsOpen ((gaugeLeaf (a := a) (n := n)) ⁻¹' (gaugeLeaf '' V))
  have eq : gaugeLeaf ⁻¹' (gaugeLeaf (a := a) (n := n) '' V) =
      ⋃ s : Thread SUtwo a n, (fun X => repaint a X s) ⁻¹' V := by
    ext X
    constructor
    · rintro ⟨Y,hy,eq⟩
      obtain ⟨s,hs⟩ := Quotient.exact eq
      exact Set.mem_iUnion.mpr ⟨s,by change repaint a X s ∈ V; rwa [hs]⟩
    · intro hx
      obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
      exact ⟨repaint a X s,hs,Quotient.sound ⟨s,rfl⟩⟩
  rw [eq]
  exact isOpen_iUnion fun s => hv.preimage
    ((repaint_cont (G := SUtwo) (n := n) a).comp (continuous_id.prodMk continuous_const))

instance gaugeLeafNonempty : Nonempty (GaugeLeaf a n) := ⟨gaugeLeaf 1⟩

instance gaugeLeafSecondCountable : SecondCountableTopology (GaugeLeaf a n) :=
  TopologicalSpace.Quotient.secondCountableTopology gauge_leaf_quotient.isOpenMap

instance gaugeLeafMeasurableSpace : MeasurableSpace (GaugeLeaf a n) :=
  borel (GaugeLeaf a n)

instance gaugeLeafBorelSpace : BorelSpace (GaugeLeaf a n) := ⟨rfl⟩

def gaugeLeafHaar (a : Axis) (n : Side) : Measure (GaugeLeaf a n) :=
  (trans n SUtwo a).map gaugeLeaf

theorem gauge_leaf_haar_preserving :
    MeasurePreserving (gaugeLeaf (a := a) (n := n)) (trans n SUtwo a) (gaugeLeafHaar a n) :=
  ⟨gauge_leaf_quotient.continuous.measurable,rfl⟩

instance gaugeLeafHaarProbability : IsProbabilityMeasure (gaugeLeafHaar a n) := by
  refine ⟨?_⟩
  rw [gaugeLeafHaar,Measure.map_apply gauge_leaf_haar_preserving.measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

private theorem heat_independent_orbits (β : ℝ) {x x' y y' : Leaf SUtwo a n}
    (hx : (gaugeLeafSetoid a n).r x x') (hy : (gaugeLeafSetoid a n).r y y') :
    heatR a β x y = heatR a β x' y' := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  change repaint a x' u = x at hu
  change repaint a y' v = y at hv
  rw [← hu,← hv,heat_source_orbit,heat_repaint]

def gaugeLeafHeat (β : ℝ) (x y : GaugeLeaf a n) : ℝ :=
  Quotient.liftOn₂ x y (heatR a β) (fun _ _ _ _ hx hy => heat_independent_orbits β hx hy)

theorem gauge_leaf_heat_lift (β : ℝ) (x y : Leaf SUtwo a n) :
    gaugeLeafHeat β (gaugeLeaf x) (gaugeLeaf y) = heatR a β x y := rfl

theorem gauge_leaf_heat_cont (β : ℝ) :
    Continuous (Function.uncurry (gaugeLeafHeat (n := n) (a := a) β)) := by
  apply ((gauge_leaf_quotient (a := a) (n := n)).prodMap gauge_leaf_quotient).continuous_comp_iff.mp
  exact heatR_cont (G := SUtwo) (n := n) a β

theorem gauge_leaf_heat_symm (β : ℝ) (x y : GaugeLeaf a n) :
    gaugeLeafHeat β x y = gaugeLeafHeat β y x := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact heatR_symm a β _ _

theorem gauge_leaf_heat_bounds {β : ℝ} (hβ : 0 ≤ β) :
    Bounds (gaugeLeafHeat (a := a) (n := n) β) (Real.exp (-β*slabRange a n)) := by
  have hb := slab_bounds (G := SUtwo) (a := a) (n := n) hβ
  refine ⟨(gauge_leaf_heat_cont (a := a) (n := n) β).measurable.stronglyMeasurable,hb.pos,?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact hb.low _ _
  · intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact hb.high _ _

/-- The existing Wilson ground function is continuous and descends
to the gauge orbit without a choice of representative. -/
theorem heat_top_continuous {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (top (trans n SUtwo a) (heatR (G := SUtwo) a β)) := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have g : Ground μ k l h := heat_ground hβ
  have hk := slab_bounds (G := SUtwo) (n := n) (a := a) hβ
  obtain ⟨C,hC⟩ := g.bm.2
  have opC : Continuous (op μ k h) := by
    unfold op
    exact continuous_of_dominated (μ := μ)
      (fun x => (hk.row_meas x |>.measurable.mul g.bm.1).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hk.abs_le_one x y)).trans (hC y))
      (integrable_const C)
      (Eventually.of_forall fun y =>
        ((heatR_cont a β).comp (continuous_id.prodMk (continuous_const (y := y)))).mul continuous_const)
  have eq : h = fun x => op μ k h x / l := by
    funext x
    rw [g.eigen,mul_comm,mul_div_cancel_right₀ _ g.lam_pos.ne']
  change Continuous h
  rw [eq]
  exact opC.div_const _

def gaugeLeafGround {β : ℝ} (hβ : 0 ≤ β) (x : GaugeLeaf a n) : ℝ :=
  Quotient.liftOn x (top (trans n SUtwo a) (heatR (G := SUtwo) a β)) (by
    intro X Y h
    obtain ⟨s,hs⟩ := h
    change repaint a Y s = X at hs
    rw [← hs,top_repaint hβ])

theorem gauge_leaf_ground_lift {β : ℝ} (hβ : 0 ≤ β) (x : Leaf SUtwo a n) :
    gaugeLeafGround hβ (gaugeLeaf x) = top (trans n SUtwo a) (heatR a β) x := rfl

theorem gauge_leaf_ground_cont {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (gaugeLeafGround (a := a) (n := n) hβ) :=
  gauge_leaf_quotient.continuous_comp_iff.mp (heat_top_continuous (a := a) (n := n) hβ)

def physicalLeafEigenvalue (a : Axis) (n : Side) (β : ℝ) : ℝ :=
  lam (trans n SUtwo a) (heatR a β)

theorem gauge_leaf_ground_normalized {β : ℝ} (hβ : 0 ≤ β) :
    Ground (gaugeLeafHaar a n) (gaugeLeafHeat β) (physicalLeafEigenvalue a n β)
      (gaugeLeafGround hβ) := by
  let μ := trans n SUtwo a
  let h := top μ (heatR (G := SUtwo) (n := n) a β)
  have g : Ground μ (heatR a β) (physicalLeafEigenvalue a n β) h := heat_ground hβ
  obtain ⟨C,hC⟩ := g.bm.2
  obtain ⟨c,hc,hlo⟩ := g.low
  refine ⟨⟨(gauge_leaf_ground_cont (a := a) (n := n) hβ).measurable,C,?_⟩,⟨c,hc,?_⟩,g.lam_pos,?_⟩
  · intro x
    induction x using Quotient.inductionOn
    exact hC _
  · intro x
    induction x using Quotient.inductionOn
    exact hlo _
  · intro x
    induction x using Quotient.inductionOn with
    | h x =>
      change op (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ) (gaugeLeaf x) =
        physicalLeafEigenvalue a n β * gaugeLeafGround hβ (gaugeLeaf x)
      unfold op gaugeLeafHaar
      have hm : Continuous (fun y => gaugeLeafHeat β (gaugeLeaf x) y * gaugeLeafGround hβ y) :=
        ((gauge_leaf_heat_cont (a := a) (n := n) β).comp
          (continuous_const (y := gaugeLeaf x) |>.prodMk continuous_id)).mul (gauge_leaf_ground_cont hβ)
      rw [integral_map gauge_leaf_haar_preserving.measurable.aemeasurable hm.aestronglyMeasurable]
      exact g.eigen x

theorem gauge_leaf_physical_row {β : ℝ} (hβ : 0 ≤ β) (x y : Leaf SUtwo a n) :
    rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
      (gaugeLeaf x) (gaugeLeaf y) =
    rowDensity (trans n SUtwo a) (heatR a β) (top (trans n SUtwo a) (heatR a β)) x y := by
  rw [rowDensity,rowDensity,(gauge_leaf_ground_normalized hβ).eigen,(heat_ground hβ).eigen]
  rfl


section Residual

variable {β : ℝ} (hβ : 0 ≤ β)

local notation "μ₀" => trans n SUtwo a
local notation "μ₁" => gaugeLeafHaar a n
local notation "k₀" => heatR (G := SUtwo) (n := n) a β
local notation "k₁" => gaugeLeafHeat (n := n) (a := a) β
local notation "h₀" => top μ₀ k₀
local notation "h₁" => gaugeLeafGround (a := a) (n := n) hβ

theorem gauge_leaf_common_lift (x y : Leaf SUtwo a n) :
    rowCommon μ₁ k₁ h₁ (gaugeLeaf x,gaugeLeaf y) = rowCommon μ₀ k₀ h₀ (x,y) := by
  let f := fun z : GaugeLeaf a n =>
    min (rowDensity μ₁ k₁ h₁ (gaugeLeaf x) z) (rowDensity μ₁ k₁ h₁ (gaugeLeaf y) z)
  have g := gauge_leaf_ground_normalized (n := n) (a := a) hβ
  have B := gauge_leaf_heat_bounds (n := n) (a := a) hβ
  have m : Measurable f := ((B.rowDensity_bm (μ := μ₁) g.bm (gaugeLeaf x)).1).min
    ((B.rowDensity_bm (μ := μ₁) g.bm (gaugeLeaf y)).1)
  change (∫ z, f z ∂μ₁) = _
  unfold gaugeLeafHaar
  rw [integral_map gauge_leaf_haar_preserving.measurable.aemeasurable m.aestronglyMeasurable]
  unfold f rowCommon
  simp only [gauge_leaf_physical_row hβ]

private theorem gauge_leaf_residual_pair_lift (p q : Leaf SUtwo a n × Leaf SUtwo a n) :
    residualWilsonPair μ₁ k₁ h₁ (Prod.map gaugeLeaf gaugeLeaf p) (Prod.map gaugeLeaf gaugeLeaf q) =
      residualWilsonPair μ₀ k₀ h₀ p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,w⟩
  unfold residualWilsonPair rowRemainder
  simp only [Prod.map,gauge_leaf_common_lift hβ,gauge_leaf_physical_row hβ]

theorem gauge_leaf_residual_step_lift {f : GaugeLeaf a n × GaugeLeaf a n → ℝ} (hf : BM f)
    (p : Leaf SUtwo a n × Leaf SUtwo a n) :
    residualWilsonStep μ₁ k₁ h₁ f (Prod.map gaugeLeaf gaugeLeaf p) =
      residualWilsonStep μ₀ k₀ h₀ (fun q => f (Prod.map gaugeLeaf gaugeLeaf q)) p := by
  let g := fun z : GaugeLeaf a n × GaugeLeaf a n =>
    residualWilsonPair μ₁ k₁ h₁ (Prod.map gaugeLeaf gaugeLeaf p) z * f z
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have gm : Measurable g :=
    ((G.residual_pair_measurable B).comp (measurable_const (a := Prod.map gaugeLeaf gaugeLeaf p) |>.prodMk measurable_id)).mul hf.1
  have pres := gauge_leaf_haar_preserving (a := a) (n := n)
  have pairPres := pres.prod pres
  unfold residualWilsonStep
  change (∫ z, g z ∂(Measure.prod μ₁ μ₁)) = _
  rw [← pairPres.map_eq]
  rw [integral_map pairPres.measurable.aemeasurable
    (by rw [pairPres.map_eq]; exact gm.aestronglyMeasurable)]
  unfold g
  simp_rw [gauge_leaf_residual_pair_lift hβ]

/-- The entire first-exit mass uses the quotient carrier. Projecting at
an intermediate cut is exactly the same as projecting at the start. -/
theorem gauge_leaf_survival_lift (j : ℕ) (p : Leaf SUtwo a n × Leaf SUtwo a n) :
    residualWilsonSurvival μ₁ k₁ h₁ j (Prod.map gaugeLeaf gaugeLeaf p) =
      residualWilsonSurvival μ₀ k₀ h₀ j p := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
    have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
    have eq : (fun q : Leaf SUtwo a n × Leaf SUtwo a n =>
      residualWilsonSurvival μ₁ k₁ h₁ j (Prod.map gaugeLeaf gaugeLeaf q)) =
      residualWilsonSurvival μ₀ k₀ h₀ j := funext ih
    unfold residualWilsonSurvival
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change residualWilsonStep μ₁ k₁ h₁ (residualWilsonSurvival μ₁ k₁ h₁ j)
      (Prod.map gaugeLeaf gaugeLeaf p) =
      residualWilsonStep μ₀ k₀ h₀ (residualWilsonSurvival μ₀ k₀ h₀ j) p
    rw [gauge_leaf_residual_step_lift hβ (G.residual_survival_bm B j)]
    exact congrArg (fun f => residualWilsonStep μ₀ k₀ h₀ f p) eq

/-- The coverage quantifier in `match_soon` is equivalent on the
physical orbit space. Gauge frames carry no extra survivors. -/
theorem gauge_leaf_match_soon_equiv (K : ℕ) (q : ℝ) :
    (∀ p : GaugeLeaf a n × GaugeLeaf a n, ∃ j ≤ K, residualWilsonSurvival μ₁ k₁ h₁ j p ≤ q) ↔
      ∀ p : Leaf SUtwo a n × Leaf SUtwo a n, ∃ j ≤ K, residualWilsonSurvival μ₀ k₀ h₀ j p ≤ q := by
  constructor
  · intro h p
    obtain ⟨d,hd,m⟩ := h (Prod.map gaugeLeaf gaugeLeaf p)
    exact ⟨d,hd,(gauge_leaf_survival_lift hβ d p).symm.le.trans m⟩
  · intro h p
    rcases p with ⟨x,y⟩
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        obtain ⟨d,hd,m⟩ := h (x,y)
        exact ⟨d,hd,(gauge_leaf_survival_lift hβ d (x,y)).le.trans m⟩


theorem gauge_leaf_row_cont :
    Continuous (Function.uncurry (rowDensity μ₁ k₁ h₁)) := by
  let l := physicalLeafEigenvalue a n β
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have gh := gauge_leaf_ground_cont (a := a) (n := n) hβ
  have eq : Function.uncurry (rowDensity μ₁ k₁ h₁) =
      fun p : GaugeLeaf a n × GaugeLeaf a n => k₁ p.1 p.2 * h₁ p.2 / (l * h₁ p.1) := by
    funext p
    unfold Function.uncurry rowDensity l
    rw [G.eigen]
  rw [eq]
  exact ((gauge_leaf_heat_cont β).mul (gh.comp continuous_snd)).div
    (continuous_const.mul (gh.comp continuous_fst))
      (fun p => mul_ne_zero G.lam_pos.ne' (G.weight.pos p.1).ne')

private theorem gauge_leaf_residual_step_cont {f : GaugeLeaf a n × GaugeLeaf a n → ℝ}
    (hf : Continuous f) (f0 : ∀ p, 0 ≤ f p) (f1 : ∀ p, f p ≤ 1) :
    Continuous (residualWilsonStep μ₁ k₁ h₁ f) := by
  let Y := GaugeLeaf a n
  let R := Y × Y
  let row := rowDensity μ₁ k₁ h₁
  let c := rowCommon μ₁ k₁ h₁
  let T := residualWilsonStep μ₁ k₁ h₁
  let D := fun p : R => 1 - c p
  let ar := fun y : R × Y => row y.1.1 y.2
  let br := fun y : R × Y => row y.1.2 y.2
  let m := Measure.prod μ₁ μ₁
  let num := fun p : R => ∫ q : R,
    rowRemainder μ₁ k₁ h₁ p.1 p.2 q.1 * rowRemainder μ₁ k₁ h₁ p.2 p.1 q.2 * f q ∂m
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have rowC := gauge_leaf_row_cont (n := n) (a := a) hβ
  obtain ⟨M,hM⟩ := (G.row_joint_bm B).2
  have M0 := (abs_nonneg _).trans (hM (Classical.choice inferInstance))
  have aC : Continuous ar := rowC.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have bC : Continuous br := rowC.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have cC : Continuous c := by
    unfold c rowCommon
    apply continuous_of_dominated (bound := fun _ : Y => M)
    · intro p
      exact ((aC.min bC).comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    · intro p
      exact Eventually.of_forall fun y => by
        change ‖min (row p.1 y) (row p.2 y)‖ ≤ M
        rw [Real.norm_eq_abs,abs_of_nonneg
          (le_min (B.rowDensity_nonneg (μ := μ₁) G.weight _ _) (B.rowDensity_nonneg (μ := μ₁) G.weight _ _))]
        exact (min_le_left _ _).trans (le_abs_self _ |>.trans (hM (p.1,y)))
    · exact integrable_const M
    · exact Eventually.of_forall fun y =>
        (aC.min bC).comp (continuous_id.prodMk continuous_const)
  have dC : Continuous D := continuous_const.sub cC
  have rC : Continuous (fun p : R × Y => rowRemainder μ₁ k₁ h₁ p.1.1 p.1.2 p.2) :=
    aC.sub (aC.min bC)
  have lC : Continuous (fun p : R × Y => rowRemainder μ₁ k₁ h₁ p.1.2 p.1.1 p.2) :=
    bC.sub (bC.min aC)
  have U (p q z : Y) : ‖rowRemainder μ₁ k₁ h₁ p q z‖ ≤ M := by
    have nn₀ := B.rowDensity_nonneg (μ := μ₁) G.weight p z
    have nn₁ := B.rowDensity_nonneg (μ := μ₁) G.weight q z
    unfold rowRemainder
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact (sub_le_self _ (le_min nn₀ nn₁)).trans ((le_abs_self _).trans (hM (p,z)))
  have nC : Continuous num := by
    have full : Continuous (fun z : R × R =>
        rowRemainder μ₁ k₁ h₁ z.1.1 z.1.2 z.2.1 *
          rowRemainder μ₁ k₁ h₁ z.1.2 z.1.1 z.2.2 * f z.2) :=
      ((rC.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        (lC.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mul
        (hf.comp continuous_snd)
    unfold num
    apply continuous_of_dominated (bound := fun _ : R => M*M)
    · intro p
      exact (full.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    · intro p
      exact Eventually.of_forall fun q => by
        rw [norm_mul,norm_mul,Real.norm_eq_abs (f q),abs_of_nonneg (f0 q)]
        exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (f1 q)).trans
          (mul_le_mul (U _ _ _) (U _ _ _) (norm_nonneg _) M0)
    · exact integrable_const _
    · exact Eventually.of_forall fun q => full.comp (continuous_id.prodMk continuous_const)
  have divEq (p : R) : T f p = num p / D p := by
    unfold T num D residualWilsonStep residualWilsonPair
    simp_rw [div_mul_eq_mul_div,integral_div]
    rfl
  have fBM : BM f := ⟨hf.measurable,1,fun p => by
    rw [abs_of_nonneg (f0 p)]
    exact f1 p⟩
  have t0 (p : R) : 0 ≤ T f p :=
    integral_nonneg fun q => mul_nonneg (B.residual_pair_nonneg (μ := μ₁) G.weight p q) (f0 q)
  have tBound (p : R) : T f p ≤ D p := by
    have e := B.residual_step_mono (μ := μ₁) G.weight fBM (BM.const 1) f1 p
    change T f p ≤ ∫ q : R, residualWilsonPair μ₁ k₁ h₁ p q * 1 ∂m at e
    simp only [mul_one] at e
    exact e.trans_eq (B.residual_pair_mass (μ := μ₁) G.weight p)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases z : D p = 0
  · have zero : T f p = 0 := le_antisymm ((tBound p).trans_eq z) (t0 p)
    have dt : Tendsto D (𝓝 p) (𝓝 (0 : ℝ)) := z ▸ dC.continuousAt.tendsto
    change Tendsto (T f) (𝓝 p) (𝓝 (T f p))
    rw [zero]
    exact squeeze_zero t0 tBound dt
  · have e : T f = fun p => num p / D p := funext divEq
    change ContinuousAt (T f) p
    rw [e]
    exact nC.continuousAt.div dC.continuousAt z

private theorem gauge_leaf_survival_nonnegative (j : ℕ) (p : GaugeLeaf a n × GaugeLeaf a n) :
    0 ≤ residualWilsonSurvival μ₁ k₁ h₁ j p := by
  induction j generalizing p with
  | zero => exact zero_le_one
  | succ j ih =>
    unfold residualWilsonSurvival
    rw [Function.iterate_succ_apply']
    exact integral_nonneg fun q => mul_nonneg
      ((gauge_leaf_heat_bounds hβ).residual_pair_nonneg (μ := μ₁)
        (gauge_leaf_ground_normalized hβ).weight p q) (ih q)

theorem gauge_leaf_survival_continuous (j : ℕ) :
    Continuous (residualWilsonSurvival μ₁ k₁ h₁ j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
    have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
    unfold residualWilsonSurvival
    rw [Function.iterate_succ_apply']
    exact gauge_leaf_residual_step_cont hβ ih (gauge_leaf_survival_nonnegative hβ j)
      (fun p => G.residual_survival_decreasing B p (Nat.zero_le j))

/-- The finite-subcover version of Pisot uniform return depth, on
the actual gauge quotient. Strict local loss over all parents gives
one depth on a compact carrier. The depth is for this cutoff. -/
theorem gauge_leaf_uniform_return_on_compact
    (S : Set (GaugeLeaf a n × GaugeLeaf a n)) (compact : IsCompact S) (q : ℝ)
    (matched : ∀ p ∈ S, ∃ j, residualWilsonSurvival μ₁ k₁ h₁ j p < q) :
    ∃ K : ℕ, ∀ p ∈ S, residualWilsonSurvival μ₁ k₁ h₁ K p < q := by
  let U := fun j : ℕ => {p | residualWilsonSurvival μ₁ k₁ h₁ j p < q}
  have openU (j : ℕ) : IsOpen (U j) :=
    isOpen_lt (gauge_leaf_survival_continuous hβ j) continuous_const
  have cover : S ⊆ ⋃ j, U j := fun p hp => Set.mem_iUnion.mpr (matched p hp)
  obtain ⟨T,hT⟩ := compact.elim_finite_subcover U openU cover
  refine ⟨T.sup id,fun p hp => ?_⟩
  obtain ⟨j,hj,loss⟩ := Set.mem_iUnion₂.mp (hT hp)
  exact lt_of_le_of_lt ((gauge_leaf_ground_normalized hβ).residual_survival_decreasing
    (gauge_leaf_heat_bounds hβ) p (Finset.le_sup (f := id) hj)) loss


end Residual

/-- On the physical quotient, the new matched mass is precisely the
overlap formed by the two old remainders at the glued boundary. -/
theorem gauge_leaf_block_common_glue {β : ℝ} (hβ : 0 ≤ β) (j m : ℕ)
    (x y : GaugeLeaf a n) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m
    rowCommon μ (kpow μ k (m + (j + 1))) h (x,y) =
      rowCommon μ L h (x,y) + ∫ z, min (r z) (s z) ∂μ :=
  (gauge_leaf_ground_normalized hβ).block_common_glue_mass (gauge_leaf_heat_bounds hβ) j m x y


/-- Common mass newly formed on the physical quotient is controlled
by the loss of the residual source label in the glued histories. -/
theorem gauge_leaf_block_source_variance {β : ℝ} (hβ : 0 ≤ β) (j m : ℕ)
    (x y : GaugeLeaf a n) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m
    let gain := rowCommon μ (kpow μ k (m + (j + 1))) h (x,y) - rowCommon μ L h (x,y)
    let error := ∫ z, wilsonSourceVariance (r z) (s z) ∂μ
    2 * gain ≤ error ∧ error ≤ 4 * gain :=
  (gauge_leaf_ground_normalized hβ).block_common_glue_source_variance (gauge_leaf_heat_bounds hβ)
    j m x y

set_option maxHeartbeats 1000000 in
/-- The common-chart propagation of a physical boundary density
agrees with forward propagation on the gauge quotient. The reversal
uses the same Wilson vacuum on both kernels. -/
theorem gauge_leaf_temporal_boundary_density {β : ℝ} (hβ : 0 ≤ β)
    {f : GaugeLeaf a n → ℝ} (hf : BM f) (Z : Leaf SUtwo a n) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    temporalBoundaryDensity β (fun X => f (gaugeLeaf X)) Z =
      advanceWilsonDensity μ k h f 0 (gaugeLeaf Z) := by
  let ν := trans n SUtwo a
  let u := heatR (G := SUtwo) (n := n) a β
  let v := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
  let H := top ν u
  let eigenvalue := lam ν u
  have gu : Ground ν u eigenvalue H := heat_ground hβ
  have gv : Ground ν v eigenvalue H := temporal_kernel_ground hβ
  let F := fun X : Leaf SUtwo a n => f (gaugeLeaf X) / (H X)^2
  have bF : BM F := by
    obtain ⟨C,hC⟩ := hf.2
    obtain ⟨c,hc,hlo⟩ := gu.low
    refine ⟨(hf.1.comp gauge_leaf_haar_preserving.measurable).div (gu.bm.1.pow_const _),
      C / c^2, fun X => ?_⟩
    change |f (gaugeLeaf X) / (H X)^2| ≤ C/c^2
    rw [abs_div, abs_of_nonneg (sq_nonneg (H X))]
    exact (div_le_div_of_nonneg_right (hC _) (sq_nonneg (H X))).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hC (gaugeLeaf X)))
        (sq_pos_of_pos hc) ((sq_le_sq₀ hc.le (gu.weight.pos X).le).2 (hlo X)))
  have inv (s : Thread SUtwo a n) (X : Leaf SUtwo a n) : F (repaint a X s) = F X := by
    have orbit : gaugeLeaf (repaint a X s) = gaugeLeaf X := Quotient.sound ⟨s,rfl⟩
    have hH : H (repaint a X s) = H X := top_repaint (a := a) (n := n) hβ X s
    simp only [F,orbit,hH]
  have rev (k : Leaf SUtwo a n → Leaf SUtwo a n → ℝ) (ground : Ground ν k eigenvalue H)
      (sym : ∀ X Y, k X Y = k Y X) (X : Leaf SUtwo a n) :
      f (gaugeLeaf X) * rowDensity ν k H X Z = (H Z)^2 * (rowDensity ν k H Z X * F X) := by
    unfold rowDensity F
    rw [ground.eigen, ground.eigen, sym X Z]
    field_simp [gu.lam_pos.ne', (gu.weight.pos X).ne', (gu.weight.pos Z).ne']
  have sym (X Y : Leaf SUtwo a n) : v X Y = v Y X := by
    simpa only [v,inv_one] using (Slice.weight_reflect a β X Y 1).symm
  have left : temporalBoundaryDensity β (fun X => f (gaugeLeaf X)) Z =
      (H Z)^2 * ∫ X, temporalRow β Z X * F X ∂ν := by
    unfold temporalBoundaryDensity
    simp_rw [temporal_row_ground_density]
    change (∫ X, f (gaugeLeaf X) * rowDensity ν v H X Z ∂ν) =
      H Z ^ 2 * ∫ X, rowDensity ν v H Z X * F X ∂ν
    simp_rw [rev v gv sym, integral_const_mul]
  have right : advanceWilsonDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ) f 0
      (gaugeLeaf Z) = (H Z)^2 * ratio ν u H F Z := by
    let W := fun X : GaugeLeaf a n => f X *
      rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ) X (gaugeLeaf Z)
    have g := gauge_leaf_ground_normalized (a := a) (n := n) hβ
    have gm := (gauge_leaf_heat_bounds (a := a) (n := n) hβ).blockDensity_joint g 0
    have row : Measurable (fun X : GaugeLeaf a n =>
         rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ) X (gaugeLeaf Z)) :=
      gm.1.comp (measurable_id.prodMk measurable_const)
    change (∫ X, W X ∂gaugeLeafHaar a n) = _
    have wm : Measurable W := hf.1.mul row
    unfold gaugeLeafHaar
    rw [integral_map gauge_leaf_haar_preserving.measurable.aemeasurable wm.aestronglyMeasurable]
    simp only [W, gauge_leaf_physical_row hβ]
    change (∫ X, f (gaugeLeaf X) * rowDensity ν u H X Z ∂ν) = _
    simp_rw [rev u gu (heatR_symm a β), integral_const_mul, integral_rowDensity_mul]
  dsimp only
  rw [left, right, temporal_ratio_eq hβ Z bF inv]

/-- A finite mixed action controls how much the physical endpoint can
change its prediction of the incoming residual label. -/
theorem gauge_leaf_source_prediction_change {β B : ℝ} (hβ : 0 ≤ β) (B0 : 0 ≤ B)
    {f g : GaugeLeaf a n → ℝ} (hf : BM f) (hg : BM g)
    (f0 : ∀ X, 0 ≤ f X) (g0 : ∀ W, 0 ≤ g W) (Y Z : Leaf SUtwo a n)
    (contact : ∀ X W, f (gaugeLeaf X) ≠ 0 → g (gaugeLeaf W) ≠ 0 →
      |β * stripContact X W Y Z| ≤ B) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let r := advanceWilsonDensity μ k h f 0
    let s := advanceWilsonDensity μ k h g 0
    let P := fun U => wilsonSourcePrediction (r U) (s U)
    0 < r (gaugeLeaf Y) + s (gaugeLeaf Y) → 0 < r (gaugeLeaf Z) + s (gaugeLeaf Z) →
      |P (gaugeLeaf Z) - P (gaugeLeaf Y)| ≤ ((Real.exp B - 1)/2) * (1 - (P (gaugeLeaf Y))^2) := by
  have pres := gauge_leaf_haar_preserving (a := a) (n := n)
  have F := Replica.bm_comp hf pres.measurable
  have G := Replica.bm_comp hg pres.measurable
  have e := temporal_boundary_prediction_change hβ B0 F G
    (fun X => f0 (gaugeLeaf X)) (fun X => g0 (gaugeLeaf X)) Y Z contact
  dsimp only at e ⊢
  simp_rw [gauge_leaf_temporal_boundary_density hβ hf,
    gauge_leaf_temporal_boundary_density hβ hg] at e
  exact e

private theorem source_prediction_defect_chain (P cost : ℕ → ℝ) (N : ℕ)
    (cost0 : ∀ j < N, 0 ≤ cost j)
    (step : ∀ j < N, |P (j+1) - P j| ≤
      ((Real.exp (cost j)-1)/2) * (1-(P j)^2)) :
    1-P N ≤ Real.exp (∑ j ∈ Finset.range N, cost j) * (1-P 0) := by
  have one (j : ℕ) (hj : j < N) :
      1-P (j+1) ≤ Real.exp (cost j) * (1-P j) := by
    have e := step j hj
    have a : 0 ≤ (Real.exp (cost j)-1)/2 := by
      linarith only [Real.one_le_exp (cost0 j hj)]
    have c : 1-(P j)^2 ≤ 2*(1-P j) := by nlinarith only [sq_nonneg (1-P j)]
    have b := (abs_le.mp (e.trans (mul_le_mul_of_nonneg_left c a))).1
    linarith only [b]
  suffices ∀ j ≤ N, 1-P j ≤ Real.exp (∑ i ∈ Finset.range j, cost i) * (1-P 0) from
    this N le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    calc
      _ ≤ Real.exp (cost j) * (1-P j) := one j hj
      _ ≤ Real.exp (cost j) * (Real.exp (∑ i ∈ Finset.range j, cost i) * (1-P 0)) :=
        mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (Real.exp_pos _).le
      _ = _ := by rw [Finset.sum_range_succ, Real.exp_add]; ring

/-- The accumulated mixed action, rather than the number of edits,
controls the change away from a nearly certain incoming sign. -/
theorem gauge_leaf_source_prediction_chain {β : ℝ} (hβ : 0 ≤ β)
    {f g : GaugeLeaf a n → ℝ} (hf : BM f) (hg : BM g)
    (f0 : ∀ X, 0 ≤ f X) (g0 : ∀ W, 0 ≤ g W)
    (Z : ℕ → Leaf SUtwo a n) (cost : ℕ → ℝ) (N : ℕ)
    (cost0 : ∀ j < N, 0 ≤ cost j)
    (contact : ∀ j < N, ∀ X W, f (gaugeLeaf X) ≠ 0 → g (gaugeLeaf W) ≠ 0 →
      |β * stripContact X W (Z j) (Z (j+1))| ≤ cost j) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let r := advanceWilsonDensity μ k h f 0
    let s := advanceWilsonDensity μ k h g 0
    let P := fun j => wilsonSourcePrediction (r (gaugeLeaf (Z j))) (s (gaugeLeaf (Z j)))
    (∀ j ≤ N, 0 < r (gaugeLeaf (Z j)) + s (gaugeLeaf (Z j))) →
    1-P N ≤ Real.exp (∑ j ∈ Finset.range N, cost j) * (1-P 0) := by
  intro μ k h r s P live
  exact source_prediction_defect_chain P cost N cost0 (fun j hj =>
    gauge_leaf_source_prediction_change hβ (cost0 j hj) hf hg f0 g0
      (Z j) (Z (j+1)) (contact j hj) (live j hj.le) (live (j+1) hj))

/-- Along a path of actual physical boundaries, only the two conditional
mean mixed actions at each edit are needed to bound source prediction.
The forward and reverse means use the original, possibly different
ancestor laws at their respective endpoints. -/
theorem gauge_leaf_source_prediction_chain_of_means {β : ℝ} (hβ : 0 ≤ β)
    {f g : GaugeLeaf a n → ℝ} (hf : BM f) (hg : BM g)
    (f0 : ∀ X, 0 ≤ f X) (g0 : ∀ W, 0 ≤ g W)
    (Z : ℕ → Leaf SUtwo a n) (cost : ℕ → ℝ) (N : ℕ)
    (cost0 : ∀ j < N, 0 ≤ cost j)
    (mf : ∀ j < N, temporalMeanContact β (fun X => f (gaugeLeaf X))
      (fun W => g (gaugeLeaf W)) (Z j) (Z (j+1)) ≤ cost j)
    (mr : ∀ j < N, temporalMeanContact β (fun X => f (gaugeLeaf X))
      (fun W => g (gaugeLeaf W)) (Z (j+1)) (Z j) ≤ cost j) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let r := advanceWilsonDensity μ k h f 0
    let s := advanceWilsonDensity μ k h g 0
    let P := fun j => wilsonSourcePrediction (r (gaugeLeaf (Z j))) (s (gaugeLeaf (Z j)))
    (∀ j ≤ N, 0 < r (gaugeLeaf (Z j)) + s (gaugeLeaf (Z j))) →
    1-P N ≤ Real.exp (∑ j ∈ Finset.range N, cost j) * (1-P 0) := by
  intro μ k h r s P live
  have pres := gauge_leaf_haar_preserving (a := a) (n := n)
  have F := Replica.bm_comp hf pres.measurable
  have G := Replica.bm_comp hg pres.measurable
  apply source_prediction_defect_chain P cost N cost0
  intro j hj
  have e := temporal_boundary_prediction_change_of_means hβ (cost0 j hj) F G
    (fun X => f0 (gaugeLeaf X)) (fun X => g0 (gaugeLeaf X)) (Z j) (Z (j+1)) (mf j hj) (mr j hj)
  dsimp only at e
  simp_rw [gauge_leaf_temporal_boundary_density hβ hf,
    gauge_leaf_temporal_boundary_density hβ hg] at e
  exact e (live j hj.le) (live (j+1) hj)

/-- Wilson's reciprocal two-slab bridge gives the same middle
physical boundary in both orientations. Its retained endpoint flow
is a lower bound on newly matched residual mass. -/
theorem gauge_leaf_block_gain_of_reciprocal_bridges {β : ℝ} (hβ : 0 ≤ β) (j : ℕ)
    (x y : GaugeLeaf a n) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    (∫ p : GaugeLeaf a n × GaugeLeaf a n,
      min (r p.1 * rowDensity μ (kpow μ k 1) h p.1 p.2)
        (s p.2 * rowDensity μ (kpow μ k 1) h p.2 p.1) ∂(μ.prod μ)) ≤
      rowCommon μ (kpow μ k (j+1)) h (x,y) - rowCommon μ L h (x,y) :=
  (gauge_leaf_ground_normalized hβ).block_common_gain_of_reciprocal_bridges
    (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) j x y

/-- The reciprocal Wilson pairing on the physical quotient uses two
slabs of equal, arbitrary depth and yields their actual common
midpoint law when another block is appended. -/
theorem gauge_leaf_block_gain_of_reciprocal_slabs {β : ℝ} (hβ : 0 ≤ β) (j m : ℕ)
    (x y : GaugeLeaf a n) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    let K := kpow μ k (m + (m+1))
    (∫ p : GaugeLeaf a n × GaugeLeaf a n,
      min (r p.1 * rowDensity μ K h p.1 p.2)
        (s p.2 * rowDensity μ K h p.2 p.1) ∂(μ.prod μ)) ≤
      rowCommon μ (kpow μ k (m + (j+1))) h (x,y) - rowCommon μ L h (x,y) :=
  (gauge_leaf_ground_normalized hβ).block_common_gain_of_reciprocal_blocks
    (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) j m x y

/-- The reciprocal match on the physical Wilson quotient is paid
by actual vacuum bridges crossing both residual level sets. -/
theorem gauge_leaf_block_gain_of_residual_level_sets {β : ℝ} (hβ : 0 ≤ β) (j m : ℕ)
    (x y : GaugeLeaf a n) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    let ν := reciprocalVacuumSlabLaw μ k (physicalLeafEigenvalue a n β) h m
    (∫ t in Set.Ioi (0 : ℝ), ν.real
      {p | t < r p.1 / (h p.1)^2 ∧ t < s p.2 / (h p.2)^2}) ≤
      rowCommon μ (kpow μ k (m + (j+1))) h (x,y) - rowCommon μ L h (x,y) :=
  (gauge_leaf_ground_normalized hβ).block_common_gain_of_level_set_flow
    (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) j m x y

/-- The maximal separated family and its insertion test for the
actual physical Wilson rows at every re-cut. Eta is the minimum
unconditional vacuum mass retained when conditioning a branch. -/
theorem gauge_leaf_vacuum_forced_match_at_recut {β η : ℝ} (hβ : 0 ≤ β)
    (η0 : 0 < η) (η1 : η ≤ 1) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let P := ratio μ k h
    let A : Set (GaugeLeaf a n → ℝ) := IsWilsonVacuumBranch μ h (1/η)
    ∃ S : Finset (GaugeLeaf a n → ℝ), (↑S : Set (GaugeLeaf a n → ℝ)) ⊆ A ∧
      (S.card : ℝ) ≤ 2/η ∧
      ∀ m u, u ∈ A → ∃ f ∈ S, ∃ d : ℕ,
        η/2 ≤ vac μ h (fun p => min ((P^[d]) u p) ((P^[m+d]) f p)) := by
  intro μ k h P A
  have b : (1 : ℝ) ≤ 1/η := (le_div_iff₀ η0).2 (by simpa using η1)
  obtain ⟨S, hs, count, forced⟩ :=
    (gauge_leaf_ground_normalized (a := a) (n := n) hβ).vacuum_branch_forced_match_at_recut
      (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) b
  have e : 1 / (2*(1/η)) = η/2 := by field_simp
  refine ⟨S, hs, count.trans_eq (by ring), ?_⟩
  intro m u hu
  obtain ⟨f, hf, d, hfd⟩ := forced m u hu
  exact ⟨f,hf,d,e.symm.le.trans hfd⟩

/-- Each branch kept by a bounded selector of the native vacuum is
a valid insertion candidate, with its mass explicitly retained. -/
theorem gauge_leaf_forced_match_of_retained_selector {β η : ℝ} (hβ : 0 ≤ β)
    (η0 : 0 < η) (η1 : η ≤ 1) :
    let μ := gaugeLeafHaar a n
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let P := ratio μ (gaugeLeafHeat (a := a) (n := n) β) h
    ∃ S : Finset (GaugeLeaf a n → ℝ), (S.card : ℝ) ≤ 2/η ∧
      (∀ f ∈ S, IsWilsonVacuumBranch μ h (1/η) f) ∧
      ∀ (m : ℕ) (u : GaugeLeaf a n → ℝ), BM u →
        (∀ p, 0 ≤ u p) → (∀ p, u p ≤ 1) → η ≤ vac μ h u →
        ∃ f ∈ S, ∃ d : ℕ, η/2 ≤
          vac μ h (fun p => min ((P^[d]) (fun x => u x / vac μ h u) p) ((P^[m+d]) f p)) := by
  intro μ h P
  obtain ⟨S, sub, card, forced⟩ :=
    gauge_leaf_vacuum_forced_match_at_recut (a := a) (n := n) hβ η0 η1
  refine ⟨S, card, fun _ hf => sub hf, fun m u bu u0 u1 mass => ?_⟩
  exact forced m _ (vacuum_branch_of_retained_weight η0 bu u0 u1 mass)


/-- A single maximal family works across the physical re-cuts in
one prescribed time window. Its return deadline depends only on
the retained mass floor and the length of that time window. -/
theorem gauge_leaf_vacuum_bounded_match_at_recut {β η : ℝ} (hβ : 0 ≤ β)
    (η0 : 0 < η) (η1 : η ≤ 1) (K : ℕ) (packing : 2/η ≤ (K : ℝ)) (m : ℕ) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let P := ratio μ k h
    let A : Set (GaugeLeaf a n → ℝ) := IsWilsonVacuumBranch μ h (1/η)
    ∃ S : Finset (GaugeLeaf a n → ℝ), (↑S : Set (GaugeLeaf a n → ℝ)) ⊆ A ∧
      (S.card : ℝ) ≤ 2/η ∧
      ∀ s ≤ m, ∀ u ∈ A, ∃ f ∈ S, ∃ d ≤ K*m,
        η/2 ≤ vac μ h (fun p => min ((P^[d]) u p) ((P^[s+d]) f p)) := by
  intro μ k h P A
  have one : (1 : ℝ) ≤ 1/η := (le_div_iff₀ η0).2 (by simpa using η1)
  have hp : 2*(1/η) ≤ (K : ℝ) := by
    simpa only [mul_one_div] using packing
  obtain ⟨S,hS,card,paid⟩ :=
    (gauge_leaf_ground_normalized (a := a) (n := n) hβ).vacuum_branch_bounded_match_at_recut
      (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) one K hp m
  refine ⟨S,hS,by simpa only [mul_one_div] using card,?_⟩
  intro s hs u hu
  obtain ⟨f,hf,d,hd,hmatch⟩ := paid s hs u hu
  refine ⟨f,hf,d,hd,?_⟩
  have e : 1/(2*(1/η)) = η/2 := by field_simp
  exact e.symm.le.trans hmatch

/-- A branch selected from the stationary vacuum is a legal parent
for the bounded re-cut match, with its retained mass explicit. -/
theorem gauge_leaf_bounded_match_of_retained_selector {β η : ℝ} (hβ : 0 ≤ β)
    (η0 : 0 < η) (η1 : η ≤ 1) (K : ℕ) (packing : 2/η ≤ (K : ℝ)) (m : ℕ) :
    let μ := gaugeLeafHaar a n
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let P := ratio μ (gaugeLeafHeat (a := a) (n := n) β) h
    ∃ S : Finset (GaugeLeaf a n → ℝ), (S.card : ℝ) ≤ 2/η ∧
      (∀ f ∈ S, IsWilsonVacuumBranch μ h (1/η) f) ∧
      ∀ s ≤ m, ∀ (u : GaugeLeaf a n → ℝ), BM u →
        (∀ p, 0 ≤ u p) → (∀ p, u p ≤ 1) → η ≤ vac μ h u →
        ∃ f ∈ S, ∃ d ≤ K*m, η/2 ≤
          vac μ h (fun p => min ((P^[d]) (fun x => u x / vac μ h u) p) ((P^[s+d]) f p)) := by
  intro μ h P
  obtain ⟨S,hS,card,paid⟩ := gauge_leaf_vacuum_bounded_match_at_recut
    (a := a) (n := n) hβ η0 η1 K packing m
  refine ⟨S,card,fun _ hf => hS hf,?_⟩
  intro s hs u ub u0 u1 hu
  exact paid s hs _ (vacuum_branch_of_retained_weight η0 ub u0 u1 hu)

/-- Extract actual insertion candidates from the weighted pinned
physical parent laws, or certify that the weighted signed
readout is already below the requested threshold. -/
theorem gauge_leaf_pinned_branch_dichotomy {β η : ℝ} (hβ : 0 ≤ β)
    (η0 : 0 < η) (j : ℕ) {w : GaugeLeaf a n × GaugeLeaf a n → ℝ}
    (wb : BM w) (w0 : ∀ p, 0 ≤ w p) (w1 : ∀ p, w p ≤ 1) :
    let μ := gaugeLeafHaar a n
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let k := gaugeLeafHeat (a := a) (n := n) β
    let ν := wilsonVacuumLaw μ h
    let K := kpow μ k j
    let a₀ := averagedPinnedSelector μ k h j w
    let b₀ := averagedPinnedSelector μ k h j (fun p => w p.swap)
    let t := vac μ h a₀
    ((∀ (f : GaugeLeaf a n → ℝ) (F : ℝ), BM f → (∀ z, |f z| ≤ F) → 0 ≤ F →
      |∫ p, w p * (ratio μ K h f p.1 - ratio μ K h f p.2) ∂ν.prod ν| ≤ 2*F*η)) ∨
    (η ≤ t ∧ IsWilsonVacuumBranch μ h (1/η) (fun z => a₀ z / t) ∧
      IsWilsonVacuumBranch μ h (1/η) (fun z => b₀ z / t)) :=
  (gauge_leaf_ground_normalized hβ).averaged_pinned_branch_dichotomy
    (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) j wb w0 w1 η0


/-- Use one finite family on the two true retained branches. A small
remaining mass already bounds every tested physical readout. If it
is large, each normalized residual branch matches a family member
within the same bounded re-cut window. -/
theorem gauge_leaf_retained_branches_bounded_recut {β η : ℝ} (hβ : 0 ≤ β)
    (η0 : 0 < η) (η1 : η ≤ 1) (K : ℕ) (packing : 2/η ≤ (K : ℝ)) (m : ℕ) :
    let μ := gaugeLeafHaar a n
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let k := gaugeLeafHeat (a := a) (n := n) β
    let ν := wilsonVacuumLaw μ h
    let P := ratio μ k h
    ∃ S : Finset (GaugeLeaf a n → ℝ), (S.card : ℝ) ≤ 2/η ∧
      (∀ f ∈ S, IsWilsonVacuumBranch μ h (1/η) f) ∧
      ∀ (j : ℕ) (w : GaugeLeaf a n × GaugeLeaf a n → ℝ),
        BM w → (∀ p, 0 ≤ w p) → (∀ p, w p ≤ 1) →
        let L := kpow μ k j
        let a₀ := averagedPinnedSelector μ k h j w
        let b₀ := averagedPinnedSelector μ k h j (fun p => w p.swap)
        let t := vac μ h a₀
        (∀ (f : GaugeLeaf a n → ℝ) (F : ℝ), BM f → (∀ z, |f z| ≤ F) → 0 ≤ F →
          |∫ p, w p * (ratio μ L h f p.1 - ratio μ L h f p.2) ∂ν.prod ν| ≤ 2*F*η) ∨
        (η ≤ t ∧ ∀ u : GaugeLeaf a n → ℝ,
          (u = (fun z => a₀ z / t) ∨ u = (fun z => b₀ z / t)) →
          ∀ s ≤ m, ∃ f ∈ S, ∃ d ≤ K*m,
             η/2 ≤ vac μ h (fun p => min ((P^[d]) u p) ((P^[s+d]) f p))) := by
  intro μ h k ν P
  obtain ⟨S,hs,card,paid⟩ := gauge_leaf_vacuum_bounded_match_at_recut
    (a := a) (n := n) hβ η0 η1 K packing m
  refine ⟨S,card,fun f hf => hs hf,?_⟩
  intro j w wb w0 w1 L a₀ b₀ t
  rcases gauge_leaf_pinned_branch_dichotomy hβ η0 j wb w0 w1 with small|large
  · exact Or.inl small
  · obtain ⟨ht,ha,hb⟩ := large
    refine Or.inr ⟨ht,?_⟩
    intro u hu s hs'
    rcases hu with h|h
    · subst u
      exact paid s hs' _ ha
    · subst u
      exact paid s hs' _ hb

/-- A matched candidate member at the physical re-cut either comes
from the opposite residual law or pays the overlap with the
specified different member on the original side. -/
theorem gauge_leaf_gain_of_recut_member_cover {β : ℝ} (hβ : 0 ≤ β)
    (j m : ℕ) (x y : GaugeLeaf a n) {candidate sameSide : GaugeLeaf a n → ℝ}
    (cb : BM candidate) (c0 : ∀ p, 0 ≤ candidate p)
    (sb : BM sameSide) (s0 : ∀ p, 0 ≤ sameSide p) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let a₀ := rowRemainder μ L h x y
    let b₀ := rowRemainder μ L h y x
    let T := fun f => advanceWilsonDensity μ k h f m
    (∀ p, candidate p ≤ b₀ p + sameSide p) →
    (∫ z, min (T a₀ z) (T candidate z) ∂μ) -
      (∫ z, min (T a₀ z) (T sameSide z) ∂μ) ≤
    rowCommon μ (kpow μ k (m + (j+1))) h (x,y) - rowCommon μ L h (x,y) :=
  (gauge_leaf_ground_normalized hβ).block_gain_of_recut_member_cover
    (gauge_leaf_heat_bounds hβ) j m x y cb c0 sb s0

/-- Follow the forced match back to the original physical re-cut.
The retained mass pays for a gain between the original rows or for
an excess on the chosen child, after unused candidate mass is spent. -/
theorem gauge_leaf_bounded_match_pays_gain_or_excess {β η : ℝ} (hβ : 0 ≤ β)
    (η0 : 0 < η) (η1 : η ≤ 1) (K : ℕ) (packing : 2/η ≤ (K : ℝ)) (m : ℕ) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let P := ratio μ k h
    let A : Set (GaugeLeaf a n → ℝ) := IsWilsonVacuumBranch μ h (1/η)
    let density := fun (t : ℝ) (f : GaugeLeaf a n → ℝ) z =>
      (t / (∫ p, h p^2 ∂μ)) * h z^2 * f z
    ∃ S : Finset (GaugeLeaf a n → ℝ), (↑S : Set (GaugeLeaf a n → ℝ)) ⊆ A ∧
      (S.card : ℝ) ≤ 2/η ∧
      ∀ (j : ℕ) (x y : GaugeLeaf a n) (s : ℕ), s ≤ m →
        ∀ (t : ℝ), 0 ≤ t → ∀ u ∈ A,
        let L := kpow μ k j
        let a₀ := rowRemainder μ L h x y
        let b₀ := rowRemainder μ L h y x
        (∀ z, density t u z ≤ a₀ z) →
        ∃ f ∈ S, ∃ d ≤ K*(m+1),
          let candidate := density t ((P^[s]) f)
          let T := fun g => advanceWilsonDensity μ k h g d
          let full := fun z => min (T a₀ z) (T candidate z)
          t*(η/2) ≤
            (rowCommon μ (kpow μ k (d+(j+1))) h (x,y) - rowCommon μ L h (x,y)) +
              (∫ z, max 0 (T (wilsonMemberExcess candidate b₀) z - (T candidate z - full z)) ∂μ) := by
  intro μ k h P A density
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have symm := gauge_leaf_heat_symm (a := a) (n := n) β
  obtain ⟨S,hS,card,matchSoon⟩ := gauge_leaf_vacuum_bounded_match_at_recut
    (a := a) (n := n) hβ η0 η1 K packing (m+1)
  refine ⟨S,hS,card,?_⟩
  intro j x y s hs t t0 u hu L a₀ b₀ left
  have stable (v : GaugeLeaf a n → ℝ) (hv : v ∈ A) : P v ∈ A := by
    refine ⟨B.ratio_bm G.weight hv.1,?_,?_⟩
    · intro z
      have hstay := B.ratio_stays (μ := μ) G.weight hv.1 (c := 0) (D := 1/η)
        (fun p => (hv.2.1 p).1) (fun p => by simpa using (hv.2.1 p).2) z
      simpa using hstay
    · change vac μ h (ratio μ k h v) = 1
      unfold vac
      rw [G.stationary B symm hv.1]
      exact hv.2.2
  obtain ⟨f,hf,d,hd,hit⟩ := matchSoon (s+1) (Nat.succ_le_succ hs) (P u) (stable u hu)
  change η/2 ≤ vac μ h (fun p => min ((P^[d]) (P u) p) ((P^[s+1+d]) f p)) at hit
  rw [← Function.iterate_succ_apply,show s+1+d = s+(d+1) by omega] at hit
  refine ⟨f,hf,d,hd,?_⟩
  intro candidate T full
  have iterated (i : ℕ) : (P^[i]) f ∈ A := by
    induction i with
    | zero => exact hS hf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact stable _ ih
  let g := (P^[s]) f
  have gb : BM g := (iterated s).1
  have Z0 : 0 < (∫ p, h p^2 ∂μ) := G.sq_int_pos
  let c := t / (∫ p, h p^2 ∂μ)
  have c0 : 0 ≤ c := div_nonneg t0 Z0.le
  have gb0 (z) : 0 ≤ g z := ((iterated s).2.1 z).1
  have densityBM {v : GaugeLeaf a n → ℝ} (vb : BM v) : BM (density t v) :=
    ((BM.const c).mul G.sq_bm).mul vb
  have cb : BM candidate := densityBM gb
  have cb0 (z) : 0 ≤ candidate z := mul_nonneg (mul_nonneg c0 (sq_nonneg _)) (gb0 z)
  have ub := densityBM hu.1
  have ab := B.block_residual_bm (μ := μ) G.weight x y j
  have rightIter : (P^[d+1]) g = (P^[s+(d+1)]) f := by
    change (P^[d+1]) ((P^[s]) f) = _
    rw [← Function.iterate_add_apply,Nat.add_comm (d+1) s]
  have child (z) : min (T (density t u) z) (T candidate z) =
      c * (h z^2 * min ((P^[d+1]) u z) ((P^[s+(d+1)]) f z)) := by
    change min (advanceWilsonDensity μ k h (density t u) d z)
      (advanceWilsonDensity μ k h (density t g) d z) = _
    rw [G.advance_scaled_vacuum_branch B symm t d hu.1,
      G.advance_scaled_vacuum_branch B symm t d gb,rightIter,
      ← mul_min_of_nonneg _ _ (mul_nonneg c0 (sq_nonneg _)),mul_assoc]
  have mass : (∫ z, min (T (density t u) z) (T candidate z) ∂μ) =
      t * vac μ h (fun p => min ((P^[d+1]) u p) ((P^[s+(d+1)]) f p)) := by
    simp_rw [child]
    rw [integral_const_mul]
    unfold vac
    change (_ / _) * _ = _
    ring
  have below : (∫ z, min (T (density t u) z) (T candidate z) ∂μ) ≤ ∫ z, full z ∂μ :=
    integral_mono ((B.advanceWilsonDensity_bm G ub d).int.inf (B.advanceWilsonDensity_bm G cb d).int)
      ((B.advanceWilsonDensity_bm G ab d).int.inf (B.advanceWilsonDensity_bm G cb d).int)
      (fun z => min_le_min_right _ (G.advance_owned_density_mono B d ub ab left z))
  have paid := G.block_gain_after_recut_ownership B j d x y cb cb0
  dsimp only at paid
  have total := (mul_le_mul_of_nonneg_left hit t0).trans (mass.symm.le.trans below)
  linarith only [paid,total]

/-- One temporal row projected to the physical quotient is exactly
the frame-independent Wilson row. -/
theorem gauge_leaf_temporal_row_projection {β : ℝ} (hβ : 0 ≤ β)
    (f : GaugeLeaf a n → ℝ) (fb : BM f) (x : Leaf SUtwo a n) :
    (∫ y, temporalRow β x y * f (gaugeLeaf y) ∂trans n SUtwo a) =
      ∫ y, rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
        (gaugeLeaf x) y * f y ∂gaugeLeafHaar a n := by
  let μ := trans n SUtwo a
  let ν := gaugeLeafHaar a n
  let h := gaugeLeafGround (a := a) (n := n) hβ
  have pres := gauge_leaf_haar_preserving (a := a) (n := n)
  have fb' := Replica.bm_comp fb pres.measurable
  have inv (s : Thread SUtwo a n) (y : Leaf SUtwo a n) :
      f (gaugeLeaf (repaint a y s)) = f (gaugeLeaf y) := by
    have e : gaugeLeaf (repaint a y s) = gaugeLeaf y := Quotient.sound ⟨s,rfl⟩
    rw [e]
  rw [← temporal_ratio_eq hβ x fb' inv, ← integral_rowDensity_mul]
  simp_rw [← gauge_leaf_physical_row hβ]
  let F := fun y => rowDensity ν (gaugeLeafHeat β) h (gaugeLeaf x) y * f y
  have Fb : BM F :=
    ((gauge_leaf_heat_bounds hβ).rowDensity_bm (μ := ν) (gauge_leaf_ground_normalized hβ).bm _).mul fb
  change (∫ y, F (gaugeLeaf y) ∂μ) = ∫ y, F y ∂ν
  have fm : AEStronglyMeasurable F (μ.map gaugeLeaf) := by
    rw [pres.map_eq]
    exact Fb.1.aestronglyMeasurable
  rw [← integral_map pres.measurable.aemeasurable fm, pres.map_eq]

/-- The actual product of the two frame-independent physical rows. -/
def gaugeLeafPairRow {β : ℝ} (hβ : 0 ≤ β)
    (p q : GaugeLeaf a n × GaugeLeaf a n) : ℝ :=
  let μ := gaugeLeafHaar a n
  let k := gaugeLeafHeat (a := a) (n := n) β
  let h := gaugeLeafGround (a := a) (n := n) hβ
  rowDensity μ k h p.1 q.1 * rowDensity μ k h p.2 q.2

theorem gauge_leaf_pair_row_bm {β : ℝ} (hβ : 0 ≤ β) :
    BM (Function.uncurry (gaugeLeafPairRow (a := a) (n := n) hβ)) := by
  let R := rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
  have b : BM (Function.uncurry R) :=
    (gauge_leaf_ground_normalized hβ).row_joint_bm (gauge_leaf_heat_bounds hβ)
  exact (Replica.bm_comp b (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (Replica.bm_comp b (measurable_fst.snd.prodMk measurable_snd.snd))

theorem gauge_leaf_pair_row_pos {β : ℝ} (hβ : 0 ≤ β)
    (p q : GaugeLeaf a n × GaugeLeaf a n) : 0 < gaugeLeafPairRow hβ p q := by
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  change 0 < rowDensity _ _ _ p.1 q.1 * rowDensity _ _ _ p.2 q.2
  unfold rowDensity
  exact mul_pos (div_pos (mul_pos (B.pos.trans_le (B.low _ _)) (G.weight.pos _)) (B.op_pos G.weight _))
    (div_pos (mul_pos (B.pos.trans_le (B.low _ _)) (G.weight.pos _)) (B.op_pos G.weight _))

/-- Pin both original parents and project the entire native
history. All bounded path tests, including joint endpoint marks,
are integrated by the actual physical pair rows. -/
theorem gauge_leaf_pinned_history_integral {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (p : WilsonSlicePair a n)
    (f : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ) (fb : BM f) :
    let μ := trans n SUtwo a
    let ν := gaugeLeafHaar a n
    let π := Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf
    (∫ q : Fin N → WilsonSlicePair a n, wilsonHistoryDensity (wilsonDirectPairRow β) p q *
      f (fun j => π (q j)) ∂(Measure.pi (fun _ => μ.prod μ))) =
    ∫ q, wilsonHistoryDensity (gaugeLeafPairRow hβ) (π p) q * f q
      ∂(Measure.pi (fun _ => ν.prod ν)) := by
  intro μ ν π
  have pm := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have pairm : Measurable π := (pm.comp measurable_fst).prodMk (pm.comp measurable_snd)
  have singleB : BM (Function.uncurry (temporalRow (a := a) (n := n) β)) :=
    temporal_row_bm_joint hβ
  let J := rowDensity ν (gaugeLeafHeat β) (gaugeLeafGround hβ)
  have jb : BM (Function.uncurry J) :=
    (gauge_leaf_ground_normalized hβ).row_joint_bm (gauge_leaf_heat_bounds hβ)
  refine wilson_history_projected_integral (μ.prod μ) (ν.prod ν) _ _
    (direct_pair_row_bm hβ) (gauge_leaf_pair_row_bm hβ) π pairm ?_ N p f fb
  intro g gb x
  exact projected_pair_row_integral μ ν (temporalRow β) J singleB jb gaugeLeaf pm
    (gauge_leaf_temporal_row_projection hβ) g gb x

/-- Path-level ownership after projection is exact. Both sides
are probability densities of histories with the given actual
parents, before applying any collar selection. -/
theorem gauge_leaf_pinned_history_measure {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (p : WilsonSlicePair a n) :
    let μ := trans n SUtwo a
    let ν := gaugeLeafHaar a n
    let π := Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf
    let before := (Measure.pi (fun _ : Fin N => μ.prod μ)).withDensity
      (fun q => ENNReal.ofReal (wilsonHistoryDensity (wilsonDirectPairRow β) p q))
    let after := (Measure.pi (fun _ : Fin N => ν.prod ν)).withDensity
      (fun q => ENNReal.ofReal (wilsonHistoryDensity (gaugeLeafPairRow hβ) (π p) q))
    before.map (fun q j => π (q j)) = after := by
  intro μ ν π before after
  let M := Measure.pi (fun _ : Fin N => μ.prod μ)
  let V := Measure.pi (fun _ : Fin N => ν.prod ν)
  let P := fun q : Fin N → WilsonSlicePair a n => fun j => π (q j)
  let K := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
  let J := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) (π p)
  have pm := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have Pm : Measurable P := measurable_pi_lambda _ fun j =>
    ((pm.comp measurable_fst).prodMk (pm.comp measurable_snd)).comp (measurable_pi_apply j)
  have kb : BM K := by
    have b := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have jb : BM J := by
    have b := history_density_bm (gaugeLeafPairRow hβ) (π p) (gauge_leaf_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have j0 (q) : 0 ≤ J q := Finset.prod_nonneg fun _ _ => (gauge_leaf_pair_row_pos hβ _ _).le
  change (M.withDensity (fun q => ENNReal.ofReal (K q))).map P =
    V.withDensity (fun q => ENNReal.ofReal (J q))
  ext E hE
  rw [Measure.map_apply Pm hE, withDensity_apply _ (Pm hE), withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal kb.int.integrableOn
      (Eventually.of_forall (direct_path_nonneg hβ p)),
    ← ofReal_integral_eq_lintegral_ofReal jb.int.integrableOn (Eventually.of_forall j0)]
  let w := E.indicator (fun _ => (1:ℝ))
  have wb : BM w := by
    refine ⟨measurable_const.indicator hE,1,fun q => ?_⟩
    by_cases hq : q ∈ E <;> simp [w,hq,Set.indicator_of_mem,Set.indicator_of_notMem]
  have g := gauge_leaf_pinned_history_integral hβ N p w wb
  change (∫ q, K q * w (P q) ∂M) = ∫ q, J q * w q ∂V at g
  have e₁ (q) : K q * w (P q) = (P ⁻¹' E).indicator K q := by
    by_cases hq : P q ∈ E
    · rw [show w (P q) = 1 from Set.indicator_of_mem hq _, mul_one,
        Set.indicator_of_mem (show q ∈ P ⁻¹' E from hq) _]
    · rw [show w (P q) = 0 from Set.indicator_of_notMem hq _, mul_zero,
        Set.indicator_of_notMem (show q ∉ P ⁻¹' E from hq) _]
  have e₂ (q) : J q * w q = E.indicator J q := by
    by_cases hq : q ∈ E <;> simp [w,hq,Set.indicator_of_mem,Set.indicator_of_notMem]
  simp_rw [e₁,e₂] at g
  rw [integral_indicator (Pm hE), integral_indicator hE] at g
  exact congrArg ENNReal.ofReal g


/-- The quotient strip exchange has the exact physical likelihood
ratio. The action is the log ratio of the two re-pairings of the
positive heat rows at the two end cuts. -/
theorem gauge_leaf_pinned_strip_log_density {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (p : GaugeLeaf a n × GaugeLeaf a n)
    (q : Fin N → GaugeLeaf a n × GaugeLeaf a n) {s t : Fin N} (hst : s < t) :
    let R := rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
    wilsonHistoryDensity (gaugeLeafPairRow hβ) p (pairedPathStripExchange s t q) =
      Real.exp (-pairedPathStripAction R p q s t) * wilsonHistoryDensity (gaugeLeafPairRow hβ) p q := by
  intro R
  have hk := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have pos (x y : GaugeLeaf a n) : 0 < R x y := by
    unfold R rowDensity
    exact div_pos (mul_pos (hk.pos.trans_le (hk.low x y)) (G.weight.pos y))
      (hk.op_pos G.weight x)
  exact paired_path_strip_log_density pos p q hst

set_option maxHeartbeats 800000 in
/-- At a cut the common law of the physical two-sheet assignments
dominates the projected common mass of the temporal assignments.
An overlap gain caused by integrating the gauges belongs to the
same physical child, not to an auxiliary history. -/
theorem gauge_leaf_common_pair_dominates_temporal {β : ℝ} (hβ : 0 ≤ β)
    (p : WilsonSlicePair a n) :
    let μ := trans n SUtwo a
    let ν := gaugeLeafHaar a n
    let π := Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf
    (∫ q, min (wilsonDirectPairRow β p q) (wilsonDirectPairRow β p.swap q) ∂μ.prod μ) ≤
      ∫ q, min (gaugeLeafPairRow hβ (π p) q) (gaugeLeafPairRow hβ (π p.swap) q) ∂ν.prod ν := by
  intro μ ν π
  have pm := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have pairm : Measurable π := (pm.comp measurable_fst).prodMk (pm.comp measurable_snd)
  have dB := direct_pair_row_bm (a := a) (n := n) hβ
  have gB := gauge_leaf_pair_row_bm (a := a) (n := n) hβ
  have block (x : WilsonSlicePair a n) (F : GaugeLeaf a n × GaugeLeaf a n → ℝ) (Fb : BM F) :
      (∫ q, wilsonDirectPairRow β x q * F (π q) ∂μ.prod μ) =
        ∫ q, gaugeLeafPairRow hβ (π x) q * F q ∂ν.prod ν := by
    let R := rowDensity ν (gaugeLeafHeat β) (gaugeLeafGround hβ)
    have b : BM (Function.uncurry R) :=
      (gauge_leaf_ground_normalized hβ).row_joint_bm (gauge_leaf_heat_bounds hβ)
    exact projected_pair_row_integral μ ν (temporalRow β) R (temporal_row_bm_joint hβ) b
      gaugeLeaf pm (gauge_leaf_temporal_row_projection hβ) F Fb x
  have d₁ : BM (wilsonDirectPairRow β p) := by
    exact Replica.bm_comp (φ := fun q : WilsonSlicePair a n => (p,q)) dB
      (measurable_const.prodMk measurable_id)
  have d₂ : BM (wilsonDirectPairRow β p.swap) := by
    exact Replica.bm_comp (φ := fun q : WilsonSlicePair a n => (p.swap,q)) dB
      (measurable_const.prodMk measurable_id)
  have g₁ : BM (gaugeLeafPairRow hβ (π p)) := by
    exact Replica.bm_comp (φ := fun q : GaugeLeaf a n × GaugeLeaf a n => (π p,q)) gB
      (measurable_const.prodMk measurable_id)
  have g₂ : BM (gaugeLeafPairRow hβ (π p.swap)) := by
    exact Replica.bm_comp (φ := fun q : GaugeLeaf a n × GaugeLeaf a n => (π p.swap,q)) gB
      (measurable_const.prodMk measurable_id)
  exact projected_common_mass_le (μ := μ.prod μ) (ν := ν.prod ν)
    π pairm d₁ d₂ g₁ g₂ (block p) (block p.swap)

/-- Deletion accounting holds in the physical path law itself. The
cut cost is the true projected log likelihood, so a choice of raw
gauge can no longer lower the resulting payment. -/
theorem gauge_leaf_strip_match_after_removal {β ε : ℝ} (hβ : 0 ≤ β) (ε0 : 0 ≤ ε)
    {N : ℕ} (p : GaugeLeaf a n × GaugeLeaf a n) {s t : Fin N} (hst : s < t)
    {E : Set (Fin N → GaugeLeaf a n × GaugeLeaf a n)} (hE : MeasurableSet E)
    {r : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ} (rb : BM r) (r0 : ∀ q, 0 ≤ r q)
    (sub : ∀ q, r q ≤ wilsonHistoryDensity (gaugeLeafPairRow hβ) p q) :
    let μ := gaugeLeafHaar a n
    let R := rowDensity μ (gaugeLeafHeat β) (gaugeLeafGround hβ)
    let ν := Measure.pi (fun _ : Fin N => μ.prod μ)
    let T := pairedPathStripExchange s t
    let d := wilsonHistoryDensity (gaugeLeafPairRow hβ) p
    (∀ q ∈ E, pairedPathStripAction R p q s t ≤ ε) →
    Real.exp (-ε) * (∫ q in E, d q ∂ν) ≤
      (∫ q in E, min (r q) (r (T q)) ∂ν) + 2 * ∫ q, (d q-r q) ∂ν := by
  intro μ R ν T d cap
  have db : BM d := by
    have b := history_density_bm (gaugeLeafPairRow hβ) p (gauge_leaf_pair_row_bm hβ)
      (fun _ => (1 : ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have pres : MeasurePreserving T ν ν := paired_path_strip_preserving μ s t
  refine retained_strip_match_after_removal pres hE db rb r0 sub
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ε0)) ?_
  intro q hq
  have law := gauge_leaf_pinned_strip_log_density hβ p q hst
  change d (T q) = Real.exp (-(pairedPathStripAction R p q s t)) * d q at law
  rw [law]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (cap q hq))) ((r0 q).trans (sub q))


/-- A change of the temporal frame is invisible on a physical
history, slice by slice. -/
private theorem gauge_leaf_pinned_repaint_invisible {N : ℕ} (u : Thread SUtwo a n)
    (q : Fin N → WilsonSlicePair a n) :
    (fun j => Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (pinnedStripRepaint u q j)) =
      fun j => Prod.map gaugeLeaf gaugeLeaf (q j) := by
  funext j
  have e : gaugeLeaf (repaint a (q j).2 u) = gaugeLeaf (q j).2 := Quotient.sound ⟨u,rfl⟩
  exact Prod.ext rfl e

theorem gauge_leaf_transported_strip_projection {N : ℕ} (u : Thread SUtwo a n)
    (s t : Fin N) (q : Fin N → WilsonSlicePair a n) :
    (fun j => Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf
      (exchangeTransportedPinnedStrip u s t q j)) =
    pairedPathStripExchange s t (fun j => Prod.map gaugeLeaf gaugeLeaf (q j)) := by
  have middle (v : Fin N → WilsonSlicePair a n) :
      (fun j => Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf
        (exchangePinnedHistory (pinnedTimeStrip s t) v j)) =
      pairedPathStripExchange s t (fun j => Prod.map gaugeLeaf gaugeLeaf (v j)) := by
    funext j
    let p : WilsonSlicePair a n := (1,1)
    have e := pinned_time_strip_slice p v s t j.succ
    simp only [Fin.cons_succ] at e
    unfold pairedPathStripExchange
    rw [e]
    split_ifs <;> rfl
  unfold exchangeTransportedPinnedStrip
  simp only [Function.comp_apply, gauge_leaf_pinned_repaint_invisible, middle]

private theorem pinned_strip_repaint_inverse {N : ℕ} (u : Thread SUtwo a n)
    (q : Fin N → WilsonSlicePair a n) :
    pinnedStripRepaint u (pinnedStripRepaint u⁻¹ q) = q := by
  funext j
  simp [pinnedStripRepaint, pinnedStripRepaintPair, repaint_split, mul_inv_cancel, repaint_one]

private theorem transported_pinned_strip_involutive {N : ℕ} (u : Thread SUtwo a n)
    (s t : Fin N) : Function.Involutive (exchangeTransportedPinnedStrip u s t) := by
  intro q
  unfold exchangeTransportedPinnedStrip
  simp only [Function.comp_apply]
  have e (v : Fin N → WilsonSlicePair a n) :
      pinnedStripRepaint u⁻¹ (pinnedStripRepaint u v) = v := by
    simpa only [inv_inv] using pinned_strip_repaint_inverse u⁻¹ v
  rw [e, pinned_time_strip_involutive, pinned_strip_repaint_inverse]

set_option maxHeartbeats 800000 in
/-- A Haar-preserving involutive lift gives the exact exchanged
physical path law for tests on all slices. -/
theorem gauge_leaf_lifted_strip_integral {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (s t : Fin N) (p : WilsonSlicePair a n)
    (T : (Fin N → WilsonSlicePair a n) → Fin N → WilsonSlicePair a n)
    (invT : Function.Involutive T) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p)
    MeasurePreserving T μ μ →
    (∀ q, π (T q) = pairedPathStripExchange s t (π q)) →
    ∀ f : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ, BM f →
      (∫ q, d (T q) * f (π q) ∂μ) =
        ∫ q, g (pairedPathStripExchange s t q) * f q ∂ν := by
  intro μ ν π d g tpres projects f fb
  let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
  have pm := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have pmb : Measurable π := measurable_pi_lambda _ fun j =>
    ((pm.comp measurable_fst).prodMk (pm.comp measurable_snd)).comp (measurable_pi_apply j)
  have spres : MeasurePreserving S ν ν := paired_path_strip_preserving (gaugeLeafHaar a n) s t
  have db : BM d := by
    have b := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have gb : BM g := by
    have b := history_density_bm (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p)
      (gauge_leaf_pair_row_bm hβ) (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have left (f) (fb : BM f) : (∫ q, d q * f (π q) ∂μ) = ∫ q, g q*f q ∂ν :=
    gauge_leaf_pinned_history_integral hβ N p f fb
  let A := fun q => d (T q) * f (π q)
  let B := fun q => g (S q) * f q
  have Ab : Measurable A := (db.1.comp tpres.measurable).mul (fb.1.comp pmb)
  have Bb : Measurable B := (gb.1.comp spres.measurable).mul fb.1
  have invS := paired_path_strip_involutive (X := GaugeLeaf a n) s t
  have moveA : (∫ q, A (T q) ∂μ) = ∫ q, A q ∂μ := by
    have m : AEStronglyMeasurable A (μ.map T) := by
      rw [tpres.map_eq]
      exact Ab.aestronglyMeasurable
    rw [← integral_map tpres.measurable.aemeasurable m, tpres.map_eq]
  have moveB : (∫ q, B (S q) ∂ν) = ∫ q, B q ∂ν := by
    have m : AEStronglyMeasurable B (ν.map S) := by
      rw [spres.map_eq]
      exact Bb.aestronglyMeasurable
    rw [← integral_map spres.measurable.aemeasurable m, spres.map_eq]
  have ea (q) : A (T q) = d q * f (S (π q)) := by
    change d (T (T q)) * f (π (T q)) = _
    have et : T (T q) = q := invT q
    have ep : π (T q) = S (π q) := projects q
    rw [et, ep]
  have eb (q) : B (S q) = g q * f (S q) := by
    change g (S (S q)) * f (S q) = _
    have es : S (S q) = q := invS q
    rw [es]
  change (∫ q, A q ∂μ) = ∫ q, B q ∂ν
  rw [← moveA, ← moveB]
  simp_rw [ea, eb]
  exact left (f ∘ S) (Replica.bm_comp fb spres.measurable)

/-- The transported exchanged history projects to the exchanged
physical history, including tests of both sheets and all their slices. -/
theorem gauge_leaf_transported_strip_integral {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (u : Thread SUtwo a n) (s t : Fin N) (p : WilsonSlicePair a n) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p)
    ∀ f : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ, BM f →
      (∫ q, d (exchangeTransportedPinnedStrip u s t q) * f (π q) ∂μ) =
        ∫ q, g (pairedPathStripExchange s t q) * f q ∂ν := by
  exact gauge_leaf_lifted_strip_integral hβ s t p (exchangeTransportedPinnedStrip u s t)
    (transported_pinned_strip_involutive u s t) (exchange_transported_pinned_strip_preserving u s t)
    (gauge_leaf_transported_strip_projection u s t)

/-- A frame selected from the actual temporal exterior still
projects the exchanged pair to the same physical history law. -/
theorem gauge_leaf_exterior_selected_strip_integral {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (s t : Fin N) (p : WilsonSlicePair a n)
    (U : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Thread SUtwo a n) (Um : Measurable U) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p)
    ∀ f : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ, BM f →
      (∫ q, d (exchangeTransportedPinnedStrip (U (pinnedTimeStripExterior p s t q)) s t q) * f (π q) ∂μ) =
        ∫ q, g (pairedPathStripExchange s t q) * f q ∂ν := by
  intro μ ν π d g
  let u := fun q => U (pinnedTimeStripExterior p s t q)
  let T := fun q => exchangeTransportedPinnedStrip (u q) s t q
  have fixed (q) : u (T q) = u q :=
    congrArg U (exchange_transported_pinned_strip_exterior (u q) p q s t)
  have invT : Function.Involutive T := by
    intro q
    change exchangeTransportedPinnedStrip (u (T q)) s t (T q) = q
    rw [fixed q]
    exact transported_pinned_strip_involutive (u q) s t q
  have proj (q) : π (T q) = pairedPathStripExchange s t (π q) :=
    gauge_leaf_transported_strip_projection (u q) s t q
  exact gauge_leaf_lifted_strip_integral hβ s t p T invT
    (exterior_selected_strip_preserving p s t U Um) proj

set_option maxHeartbeats 800000 in
/-- The physical common mass of a pinned strip is at least the
common mass obtained with any fixed transported temporal frame.
This compares both complete history laws, with the same original
pins and the same two cut indices. -/
theorem gauge_leaf_strip_common_dominates_transported {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (u : Thread SUtwo a n) (s t : Fin N) (p : WilsonSlicePair a n) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p)
    (∫ q, min (d q) (d (exchangeTransportedPinnedStrip u s t q)) ∂μ) ≤
      ∫ q, min (g q) (g (pairedPathStripExchange s t q)) ∂ν := by
  intro μ ν d g
  let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
    Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
  let T := exchangeTransportedPinnedStrip u s t
  let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
  have pm := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have pmb : Measurable π := measurable_pi_lambda _ fun j =>
    ((pm.comp measurable_fst).prodMk (pm.comp measurable_snd)).comp (measurable_pi_apply j)
  have tpres : MeasurePreserving T μ μ := exchange_transported_pinned_strip_preserving u s t
  have spres : MeasurePreserving S ν ν := paired_path_strip_preserving (gaugeLeafHaar a n) s t
  have db : BM d := by
    have b := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have gb : BM g := by
    have b := history_density_bm (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p)
      (gauge_leaf_pair_row_bm hβ) (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have left (f) (fb : BM f) : (∫ q, d q * f (π q) ∂μ) = ∫ q, g q*f q ∂ν :=
    gauge_leaf_pinned_history_integral hβ N p f fb
  have right (f) (fb : BM f) : (∫ q, d (T q) * f (π q) ∂μ) = ∫ q, g (S q)*f q ∂ν :=
    gauge_leaf_transported_strip_integral hβ u s t p f fb
  exact projected_common_mass_le π pmb db (Replica.bm_comp db tpres.measurable)
    gb (Replica.bm_comp gb spres.measurable) left right


end
end Foundations.Substitutions.WilsonTick
