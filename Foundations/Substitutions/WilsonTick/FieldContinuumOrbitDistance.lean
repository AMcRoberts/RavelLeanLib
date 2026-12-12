import Foundations.Substitutions.WilsonTick.FieldContinuumCollarRecurrence
import Foundations.Substitutions.WilsonTick.ReturnPathExtension
import Foundations.Substitutions.WilsonTick.ReturnTraceThermal

/-! Normalize two physical source leaves in a common gauge frame.
The relative discrepancy is the attained minimum over the frames,
and directly controls common Wilson child mass. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology YM YM.Lattice YM.Slice YM.Wilson YM.Next.Foundations Orient Doeblin
open scoped Quaternion BigOperators

noncomputable section

variable {a : Axis} {n : Side}

private theorem source_discrepancy_nonneg (x y : Leaf SUtwo a n) :
    0 ≤ sourceDiscrepancy x y := Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem source_discrepancy_symm (x y : Leaf SUtwo a n) :
    sourceDiscrepancy x y = sourceDiscrepancy y x :=
  Finset.sum_congr rfl fun _ _ => norm_sub_rev _ _

private theorem source_discrepancy_triangle (x y z : Leaf SUtwo a n) :
    sourceDiscrepancy x z ≤ sourceDiscrepancy x y + sourceDiscrepancy y z := by
  unfold sourceDiscrepancy
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by
    rw [show ((lift (x e) : ℍ[ℝ]) - (lift (z e) : ℍ[ℝ])) =
      ((lift (x e) : ℍ[ℝ]) - (lift (y e) : ℍ[ℝ])) +
        ((lift (y e) : ℍ[ℝ]) - (lift (z e) : ℍ[ℝ])) by abel]
    exact norm_add_le _ _

private theorem source_discrepancy_repaint (x y : Leaf SUtwo a n) (s : Thread SUtwo a n) :
    sourceDiscrepancy (repaint a x s) (repaint a y s) = sourceDiscrepancy x y := by
  unfold sourceDiscrepancy
  apply Finset.sum_congr rfl
  intro e _
  simp only [repaint,lift_mul]
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,lift_norm,lift_norm,mul_one,one_mul]

private theorem source_discrepancy_zero_iff (x y : Leaf SUtwo a n) :
    sourceDiscrepancy x y = 0 ↔ x = y := by
  constructor
  · intro z
    funext e
    apply lift_inj
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp z e (Finset.mem_univ _)
  · rintro rfl
    simp [sourceDiscrepancy]

private theorem repaint_continuous_in_frame (y : Leaf SUtwo a n) :
    Continuous (fun s : Thread SUtwo a n => repaint a y s) := by
  apply continuous_pi
  intro e
  change Continuous (fun s : Thread SUtwo a n => s e.1 * y e * (s (forward a e.1 e.2))⁻¹)
  exact ((continuous_apply e.1).mul continuous_const).mul (continuous_apply _).inv

/-- The metric discrepancy of the representatives after optimizing
their relative spatial frame. -/
def orbitSourceDiscrepancy (x y : Leaf SUtwo a n) : ℝ :=
  sInf (Set.range fun s : Thread SUtwo a n => sourceDiscrepancy x (repaint a y s))

private theorem orbit_source_discrepancy_bddBelow (x y : Leaf SUtwo a n) :
    BddBelow (Set.range fun s : Thread SUtwo a n => sourceDiscrepancy x (repaint a y s)) :=
  ⟨0,by rintro _ ⟨s,rfl⟩; exact source_discrepancy_nonneg _ _⟩

theorem orbit_source_discrepancy_le (x y : Leaf SUtwo a n) (s : Thread SUtwo a n) :
    orbitSourceDiscrepancy x y ≤ sourceDiscrepancy x (repaint a y s) :=
  csInf_le (orbit_source_discrepancy_bddBelow x y) (Set.mem_range_self s)

theorem orbit_source_discrepancy_attains (x y : Leaf SUtwo a n) :
    ∃ s : Thread SUtwo a n, sourceDiscrepancy x (repaint a y s) = orbitSourceDiscrepancy x y := by
  let f := fun s : Thread SUtwo a n => sourceDiscrepancy x (repaint a y s)
  have cont : Continuous f := by
    unfold f sourceDiscrepancy
    apply continuous_finsetSum
    intro e _
    have h : Continuous (fun s : Thread SUtwo a n => (lift (repaint a y s e) : ℍ[ℝ])) :=
      (continuous_subtype_val.comp lift_cont).comp
        ((continuous_apply e).comp (repaint_continuous_in_frame y))
    exact (continuous_const.sub h).norm
  obtain ⟨s,_,least⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cont.continuousOn
  refine ⟨s, le_antisymm ?_ (orbit_source_discrepancy_le x y s)⟩
  apply le_csInf (Set.range_nonempty f)
  rintro _ ⟨q,rfl⟩
  exact least (Set.mem_univ q)

theorem orbit_source_discrepancy_nonneg (x y : Leaf SUtwo a n) :
    0 ≤ orbitSourceDiscrepancy x y := by
  obtain ⟨s,hs⟩ := orbit_source_discrepancy_attains x y
  rw [← hs]
  exact source_discrepancy_nonneg _ _

theorem orbit_source_discrepancy_zero_iff (x y : Leaf SUtwo a n) :
    orbitSourceDiscrepancy x y = 0 ↔ gaugeLeaf x = gaugeLeaf y := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := orbit_source_discrepancy_attains x y
    rw [h,source_discrepancy_zero_iff] at hs
    exact Quotient.sound ⟨s,hs.symm⟩
  · intro h
    obtain ⟨s,hs⟩ := Quotient.exact h
    change repaint a y s = x at hs
    have e := orbit_source_discrepancy_le x y s
    rw [hs,show sourceDiscrepancy x x = 0 by simp [sourceDiscrepancy]] at e
    exact le_antisymm e (orbit_source_discrepancy_nonneg x y)

theorem orbit_source_discrepancy_symm (x y : Leaf SUtwo a n) :
    orbitSourceDiscrepancy x y = orbitSourceDiscrepancy y x := by
  have b (x y : Leaf SUtwo a n) : orbitSourceDiscrepancy x y ≤ orbitSourceDiscrepancy y x := by
    obtain ⟨s,hs⟩ := orbit_source_discrepancy_attains y x
    refine (orbit_source_discrepancy_le x y s⁻¹).trans_eq ?_
    rw [← hs, ← source_discrepancy_repaint x (repaint a y s⁻¹) s,
      repaint_split,mul_inv_cancel,repaint_one,source_discrepancy_symm]
  exact le_antisymm (b x y) (b y x)

theorem orbit_source_discrepancy_triangle (x y z : Leaf SUtwo a n) :
    orbitSourceDiscrepancy x z ≤ orbitSourceDiscrepancy x y + orbitSourceDiscrepancy y z := by
  obtain ⟨s,hs⟩ := orbit_source_discrepancy_attains x y
  obtain ⟨t,ht⟩ := orbit_source_discrepancy_attains y z
  rw [← hs,← ht]
  refine (orbit_source_discrepancy_le x z (s*t)).trans ?_
  rw [← repaint_split]
  have tr := source_discrepancy_triangle x (repaint a y s) (repaint a (repaint a z t) s)
  rwa [source_discrepancy_repaint] at tr

/-- The actual quotient row loses a controlled amount at one cut
from the minimum relative source discrepancy. -/
theorem gauge_leaf_match_from_orbit_discrepancy {β : ℝ} (hβ : 0 ≤ β)
    (x y : Leaf SUtwo a n) :
    Real.exp (-2*(β*orbitSourceDiscrepancy x y)) ≤
      rowCommon (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
        (gaugeLeaf x,gaugeLeaf y) := by
  obtain ⟨s,hs⟩ := orbit_source_discrepancy_attains x y
  rw [← hs,gauge_leaf_common_lift hβ]
  exact physical_row_common_ge_orbit hβ x y s


/-- Perturbations in the two source frames can be charged separately,
before changing representatives. -/
theorem orbit_source_discrepancy_perturbation (x y u v : Leaf SUtwo a n) :
    |orbitSourceDiscrepancy x y - orbitSourceDiscrepancy u v| ≤
      sourceDiscrepancy x u + sourceDiscrepancy y v := by
  have major (x y : Leaf SUtwo a n) : orbitSourceDiscrepancy x y ≤ sourceDiscrepancy x y := by
    simpa only [repaint_one] using orbit_source_discrepancy_le x y 1
  have p := orbit_source_discrepancy_triangle x u y
  have q := orbit_source_discrepancy_triangle u v y
  have r := orbit_source_discrepancy_triangle u x v
  have s := orbit_source_discrepancy_triangle x y v
  have xy := major x u
  have yz := major y v
  rw [orbit_source_discrepancy_symm v y] at q
  rw [orbit_source_discrepancy_symm u x] at r
  exact abs_le.mpr ⟨by linarith only [r,s,xy,yz],by linarith only [p,q,xy,yz]⟩

theorem orbit_source_discrepancy_representatives (x y u v : Leaf SUtwo a n)
    (hx : gaugeLeaf x = gaugeLeaf u) (hy : gaugeLeaf y = gaugeLeaf v) :
    orbitSourceDiscrepancy x y = orbitSourceDiscrepancy u v := by
  have a := (orbit_source_discrepancy_zero_iff x u).mpr hx
  have b := (orbit_source_discrepancy_zero_iff y v).mpr hy
  have p := orbit_source_discrepancy_triangle x u y
  have q := orbit_source_discrepancy_triangle u v y
  have r := orbit_source_discrepancy_triangle u x v
  have s := orbit_source_discrepancy_triangle x y v
  rw [orbit_source_discrepancy_symm v y] at q
  rw [orbit_source_discrepancy_symm u x] at r
  linarith only [a,b,p,q,r,s]

/-- The metric on physical source types. A zero distance is exactly
one type. -/
def gaugeLeafDistance (x y : GaugeLeaf a n) : ℝ :=
  Quotient.liftOn₂ x y orbitSourceDiscrepancy fun _ _ _ _ e f =>
    orbit_source_discrepancy_representatives _ _ _ _ (Quotient.sound e) (Quotient.sound f)

theorem gauge_leaf_distance_lift (x y : Leaf SUtwo a n) :
    gaugeLeafDistance (gaugeLeaf x) (gaugeLeaf y) = orbitSourceDiscrepancy x y := rfl

theorem gauge_leaf_distance_zero_iff (x y : GaugeLeaf a n) :
    gaugeLeafDistance x y = 0 ↔ x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact orbit_source_discrepancy_zero_iff _ _

theorem gauge_leaf_distance_continuous :
    Continuous (Function.uncurry (gaugeLeafDistance (a := a) (n := n))) := by
  apply ((gauge_leaf_quotient (a := a) (n := n)).prodMap gauge_leaf_quotient).continuous_comp_iff.mp
  change Continuous (fun (p : Leaf SUtwo a n × Leaf SUtwo a n) =>
    orbitSourceDiscrepancy p.1 p.2)
  rw [continuous_iff_continuousAt]
  intro p
  have D : Continuous (fun q : Leaf SUtwo a n × Leaf SUtwo a n =>
      sourceDiscrepancy q.1 p.1 + sourceDiscrepancy q.2 p.2) := by
    have raw (y : Leaf SUtwo a n) : Continuous (fun x => sourceDiscrepancy x y) := by
      unfold sourceDiscrepancy
      apply continuous_finsetSum
      intro e _
      exact (((continuous_subtype_val.comp lift_cont).comp (continuous_apply e)).sub
        continuous_const).norm
    exact ((raw p.1).comp continuous_fst).add ((raw p.2).comp continuous_snd)
  have d0 : sourceDiscrepancy p.1 p.1 + sourceDiscrepancy p.2 p.2 = 0 := by simp [sourceDiscrepancy]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have eq : ∀ᶠ (q : Leaf SUtwo a n × Leaf SUtwo a n) in 𝓝 p, dist (sourceDiscrepancy q.1 p.1 + sourceDiscrepancy q.2 p.2) 0 < ε := by
    have dc : ContinuousAt (fun q : Leaf SUtwo a n × Leaf SUtwo a n =>
      sourceDiscrepancy q.1 p.1 + sourceDiscrepancy q.2 p.2) p := D.continuousAt
    have h := (Metric.tendsto_nhds.mp dc.tendsto) ε hε
    rw [d0] at h
    exact h
  filter_upwards [eq] with q hq
  rw [Real.dist_eq,sub_zero] at hq
  rw [Real.dist_eq]
  exact (orbit_source_discrepancy_perturbation q.1 q.2 p.1 p.2).trans_lt
    ((le_abs_self _).trans_lt hq)

/-- The matching neighborhood is an open set of actual gauge types
and its one-cut loss bound is uniform over the choice of frame. -/
theorem gauge_leaf_close_type_match {β b : ℝ} (hβ : 0 ≤ β)
    (x y : GaugeLeaf a n) (close : β * gaugeLeafDistance x y ≤ b) :
    Real.exp (-2*b) ≤ rowCommon (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ) (x,y) := by
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact (Real.exp_le_exp.mpr (by
        change β * orbitSourceDiscrepancy x y ≤ b at close
        linarith only [close])).trans (gauge_leaf_match_from_orbit_discrepancy hβ x y)


/-- The explicit one-cut matching region in physical source types. -/
def gaugeLeafMatchingNeighborhood (a : Axis) (n : Side) (β : ℝ) :
    Set (GaugeLeaf a n × GaugeLeaf a n) :=
  {p | β*gaugeLeafDistance p.1 p.2 < 1}

theorem gauge_leaf_matching_neighborhood_open (β : ℝ) :
    IsOpen (gaugeLeafMatchingNeighborhood a n β) :=
  isOpen_lt (continuous_const.mul gauge_leaf_distance_continuous) continuous_const

/-- Reaching the explicit gauge matching region removes a fixed
fraction of the first-entrance mass under the physical transfer. -/
theorem gauge_leaf_loss_from_entrance {β : ℝ} (hβ : 0 ≤ β) (j : ℕ)
    (p : GaugeLeaf a n × GaugeLeaf a n) :
    Real.exp (-2) * residualFirstEntrance (gaugeLeafHaar a n) (gaugeLeafHeat β)
      (gaugeLeafGround hβ) (gaugeLeafMatchingNeighborhood a n β) j p ≤
        1 - residualWilsonSurvival (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ) j p := by
  have g := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  apply g.residual_loss_from_first_entrance B (gauge_leaf_matching_neighborhood_open β).measurableSet
  intro P near
  simpa only [mul_one] using gauge_leaf_close_type_match hβ P.1 P.2 (LT.lt.le near)


private theorem gauge_leaf_distance_triangle (x y z : GaugeLeaf a n) :
    gaugeLeafDistance x z ≤ gaugeLeafDistance x y + gaugeLeafDistance y z := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  induction z using Quotient.inductionOn
  exact orbit_source_discrepancy_triangle _ _ _

private theorem gauge_leaf_distance_symm (x y : GaugeLeaf a n) :
    gaugeLeafDistance x y = gaugeLeafDistance y x := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact orbit_source_discrepancy_symm _ _

/-- Every physical source has a finite geometric name recording its
admissible charts. Sharing a chart guarantees a one-cut match, with a
mass bound independent of the number of charts. -/
theorem gauge_leaf_finite_matching_charts {β : ℝ} (hβ : 0 < β) :
    ∃ (centers : Finset (GaugeLeaf a n))
      (name : GaugeLeaf a n → (↑centers → Bool)),
      Measurable name ∧ (∀ x, ∃ i, name x i = true) ∧
      ∀ x y i, name x i = true → name y i = true →
        Real.exp (-2) ≤ rowCommon (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ.le) (x,y) := by
  classical
  let ρ : ℝ := 1/(2*β)
  have ρpos : 0 < ρ := by unfold ρ; positivity
  let U := fun y : GaugeLeaf a n => {x | gaugeLeafDistance x y < ρ}
  have openU (y : GaugeLeaf a n) : IsOpen (U y) :=
    isOpen_lt (gauge_leaf_distance_continuous.comp
      (continuous_id.prodMk (continuous_const (y := y)))) continuous_const
  have cover : (Set.univ : Set (GaugeLeaf a n)) ⊆ ⋃ y, U y := by
    intro x _
    apply Set.mem_iUnion.mpr
    refine ⟨x,?_⟩
    change gaugeLeafDistance x x < ρ
    rwa [(gauge_leaf_distance_zero_iff x x).mpr rfl]
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U openU cover
  let name := fun (x : GaugeLeaf a n) (i : ↑S) => if x ∈ U i.val then true else false
  refine ⟨S,name,?_,?_,?_⟩
  · apply measurable_pi_lambda
    intro i
    exact measurable_const.piecewise (openU i.val).measurableSet measurable_const
  · intro x
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    exact ⟨⟨i,hi⟩,by simp [name,hx]⟩
  · intro x y i hx hy
    have mem (z : GaugeLeaf a n) (hz : name z i = true) : gaugeLeafDistance z i.val < ρ := by
      change z ∈ U i.val
      by_contra h
      simp [name,h] at hz
    have d := gauge_leaf_distance_triangle x i.val y
    rw [gauge_leaf_distance_symm i.val y] at d
    have close : β * gaugeLeafDistance x y ≤ 1 := by
      have b : gaugeLeafDistance x y ≤ 2*ρ := by linarith only [d,mem x hx,mem y hy]
      have e : β*(2*ρ)=1 := by unfold ρ; field_simp [hβ.ne']
      exact (mul_le_mul_of_nonneg_left b hβ.le).trans_eq e
    simpa only [mul_one] using gauge_leaf_close_type_match hβ.le x y close

/-- Wilson's next common descendant can be paid directly by the
mean relative gauge distance of paired unmatched parents. No
comparison of paths between all possible finished boundaries is needed. -/
theorem gauge_leaf_gain_of_parent_pairing {β : ℝ} (hβ : 0 ≤ β) (j : ℕ)
    (x y : GaugeLeaf a n) (π : Measure (GaugeLeaf a n × GaugeLeaf a n)) [IsProbabilityMeasure π] :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let rest := 1 - rowCommon μ L h (x,y)
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    0 ≤ rest →
    (∀ z, rest * (∫ p, rowDensity μ k h p.1 z ∂π) = advanceWilsonDensity μ k h r 0 z) →
    (∀ z, rest * (∫ p, rowDensity μ k h p.2 z ∂π) = advanceWilsonDensity μ k h s 0 z) →
    rest * Real.exp (-(2*β*(∫ p, gaugeLeafDistance p.1 p.2 ∂π))) ≤
      rowCommon μ (kpow μ k (j+1)) h (x,y) - rowCommon μ L h (x,y) := by
  intro μ k h L rest r s rest0 left right
  let T := GaugeLeaf a n
  let d (p : T × T) := 2 * β * gaugeLeafDistance p.1 p.2
  let M := ∫ p, d p ∂π
  let c := rowCommon μ k h
  have dC : Continuous d := gauge_leaf_distance_continuous.const_mul _
  have iD : Integrable d π := dC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iE : Integrable (fun p => Real.exp (-d p)) π :=
    (Real.continuous_exp.comp dC.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have iC : Integrable c π := by
    let A := fun p : (T × T) × T => rowDensity μ k h p.1.1 p.2
    let D := fun p : (T × T) × T => rowDensity μ k h p.1.2 p.2
    have jb := G.row_joint_bm B
    have aBM : BM A := Replica.bm_comp jb (measurable_fst.fst.prodMk measurable_snd)
    have bBM : BM D := Replica.bm_comp jb (measurable_fst.snd.prodMk measurable_snd)
    exact ((aBM.int (μ := π.prod μ)).inf bBM.int).integral_prod_left
  have point (p : T × T) : Real.exp (-d p) ≤ c p := by
    unfold d c
    simpa only [mul_assoc, neg_mul] using
      gauge_leaf_close_type_match hβ p.1 p.2 (b := β * gaugeLeafDistance p.1 p.2) le_rfl
  have tangent (p : T × T) : Real.exp (-M) * (1+M-d p) ≤ Real.exp (-d p) := by
    have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M-d p)) (Real.exp_pos (-M)).le
    rw [← Real.exp_add, show -M + (M-d p) = -d p by ring] at t
    simpa only [add_comm (M-d p) 1, add_sub_assoc] using t
  have J := integral_mono (((integrable_const (μ := π) (1+M)).sub iD).const_mul (Real.exp (-M)))
    iE tangent
  rw [integral_const_mul] at J
  change Real.exp (-M) * (∫ p, (1+M)-d p ∂π) ≤ _ at J
  rw [integral_sub (integrable_const (μ := π) (1+M)) iD,
    integral_const, probReal_univ, one_smul] at J
  change Real.exp (-M) * (1+M-M) ≤ _ at J
  rw [add_sub_cancel_right, mul_one] at J
  have hC := J.trans (integral_mono iE iC point)
  have gain := G.block_common_gain_of_parent_matching B j 0 x y π rest0 left right
  have eq : M = 2*β*(∫ p : T × T, gaugeLeafDistance p.1 p.2 ∂π) := integral_const_mul _ _
  rw [← eq]
  apply (mul_le_mul_of_nonneg_left hC rest0).trans
  rw [Nat.zero_add] at gain
  exact gain

/-- The geometric parent-matching estimate applies to ordinary
couplings of the normalized physical residual laws. -/
theorem gauge_leaf_gain_of_residual_coupling {β : ℝ} (hβ : 0 ≤ β) (j : ℕ)
    (x y : GaugeLeaf a n) (π : Measure (GaugeLeaf a n × GaugeLeaf a n)) [IsProbabilityMeasure π] :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let rest := 1 - rowCommon μ L h (x,y)
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    0 < rest →
    π.map Prod.fst = μ.withDensity (fun u => ENNReal.ofReal (r u / rest)) →
    π.map Prod.snd = μ.withDensity (fun u => ENNReal.ofReal (s u / rest)) →
    rest * Real.exp (-(2*β*(∫ p, gaugeLeafDistance p.1 p.2 ∂π))) ≤
      rowCommon μ (kpow μ k (j+1)) h (x,y) - rowCommon μ L h (x,y) := by
  intro μ k h L rest r s rest0 first second
  let T := GaugeLeaf a n
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have measurableOld (u : T) : Measurable (rowDensity μ L h u) :=
    ((B.kpow_bounds (μ := μ) j).rowDensity_bm G.bm u).1
  have fmeas (u v : T) : Measurable (rowRemainder μ L h u v) :=
    (measurableOld u).sub ((measurableOld u).min (measurableOld v))
  have col (z : T) : Measurable (fun u => rowDensity μ k h u z) :=
    (gauge_leaf_row_cont hβ).measurable.comp (measurable_id.prodMk measurable_const)
  have marg (a : T → ℝ) (ma : Measurable a) (a0 : ∀ u, 0 ≤ a u)
      (proj : T × T → T) (mp : Measurable proj)
      (hp : π.map proj = μ.withDensity (fun u => ENNReal.ofReal (a u / rest))) (z : T) :
      rest * (∫ p, rowDensity μ k h (proj p) z ∂π) = advanceWilsonDensity μ k h a 0 z := by
    let F := fun u => rowDensity μ k h u z
    have aa : Measurable (fun u => ENNReal.ofReal (a u / rest)) :=
      (ma.div_const rest).ennreal_ofReal
    change rest * (∫ p, F (proj p) ∂π) = _
    rw [← integral_map mp.aemeasurable (col z).aestronglyMeasurable, hp,
      integral_withDensity_eq_integral_toReal_smul aa
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
    simp only [ENNReal.toReal_ofReal (div_nonneg (a0 _) rest0.le), smul_eq_mul]
    unfold advanceWilsonDensity
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    change rest * (a u / rest * F u) = a u * F u
    field_simp [rest0.ne']
  apply gauge_leaf_gain_of_parent_pairing hβ j x y π rest0.le
  · exact marg r (fmeas x y) (fun _ => sub_nonneg.mpr (min_le_left _ _))
      Prod.fst measurable_fst first
  · exact marg s (fmeas y x) (fun _ => sub_nonneg.mpr (min_le_left _ _))
      Prod.snd measurable_snd second

/-- A physical chart supplies one reference child law simultaneously
for all its parents, with the relative frame optimized first. -/
theorem gauge_leaf_reference_child_minorization {β R : ℝ} (hβ : 0 ≤ β)
    (p ref z : GaugeLeaf a n) (near : β * gaugeLeafDistance p ref ≤ R) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    Real.exp (-2*R) * rowDensity μ k h ref z ≤ rowDensity μ k h p z := by
  induction p using Quotient.inductionOn with
  | h p =>
    induction ref using Quotient.inductionOn with
    | h ref =>
      induction z using Quotient.inductionOn with
      | h z =>
        change Real.exp (-2*R) * rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β)
          (gaugeLeafGround hβ) (gaugeLeaf ref) (gaugeLeaf z) ≤
          rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ) (gaugeLeaf p) (gaugeLeaf z)
        rw [gauge_leaf_physical_row hβ ref z,gauge_leaf_physical_row hβ p z]
        obtain ⟨s,hs⟩ := orbit_source_discrepancy_attains ref p
        have nd : β * sourceDiscrepancy ref (repaint a p s) ≤ R := by
          rw [hs,orbit_source_discrepancy_symm]
          exact near
        have pos := (slab_bounds (a := a) (n := n) (G := SUtwo) hβ).rowDensity_nonneg
          (μ := trans n SUtwo a) (heat_ground hβ).weight ref z
        have lo := (physical_close_match hβ ref (repaint a p s) z).trans (min_le_right _ _)
        rw [physical_row_source_orbit] at lo
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [nd])) pos).trans lo

/-- Actual gauge charts have a continuous fractional assignment. The
same chart supplies both histories with one reference law. -/
theorem gauge_leaf_reference_charts {β R : ℝ} (R0 : 0 < R) :
    ∃ (S : Finset (GaugeLeaf a n)) (chart : (↑S : Type) → GaugeLeaf a n → ℝ),
      (∀ i, Continuous (chart i)) ∧ (∀ i x, 0 ≤ chart i x) ∧
      (∀ x, ∑ i, chart i x = 1) ∧
      ∀ i x, 0 < chart i x → β * gaugeLeafDistance x i.val ≤ R := by
  classical
  let U (y : GaugeLeaf a n) := {x | β * gaugeLeafDistance x y < R}
  have openU (y : GaugeLeaf a n) : IsOpen (U y) := isOpen_lt
    ((gauge_leaf_distance_continuous.comp
      (continuous_id.prodMk (continuous_const (y := y)))).const_mul β) continuous_const
  have cover : (Set.univ : Set (GaugeLeaf a n)) ⊆ ⋃ y, U y := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change β * gaugeLeafDistance x x < R
    rw [(gauge_leaf_distance_zero_iff x x).mpr rfl, mul_zero]
    exact R0
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U openU cover
  let w (i : (↑S : Type)) (x : GaugeLeaf a n) := max (R - β * gaugeLeafDistance x i.val) 0
  let total (x : GaugeLeaf a n) := ∑ i, w i x
  have w0 (i : (↑S : Type)) (x : GaugeLeaf a n) : 0 ≤ w i x := le_max_right _ _
  have wC (i : (↑S : Type)) : Continuous (w i) :=
    (continuous_const.sub ((gauge_leaf_distance_continuous.comp
      (continuous_id.prodMk (continuous_const (y := i.val)))).const_mul β)).max continuous_const
  have t0 (x : GaugeLeaf a n) : 0 < total x := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    let i : (↑S : Type) := ⟨y,hy⟩
    have hxy' : β * gaugeLeafDistance x y < R := hxy
    have wi : 0 < w i x := (sub_pos.mpr hxy').trans_le (le_max_left _ _)
    exact wi.trans_le (Finset.single_le_sum (fun i _ => w0 i x) (Finset.mem_univ i))
  let chart i x := w i x / total x
  refine ⟨S,chart,?_,?_,?_,?_⟩
  · intro i
    exact (wC i).div (continuous_finsetSum _ (fun j _ => wC j)) (fun x => (t0 x).ne')
  · exact fun i x => div_nonneg (w0 i x) (t0 x).le
  · intro x
    unfold chart
    rw [← Finset.sum_div]
    exact div_self (t0 x).ne'
  · intro i x pos
    have num : 0 < w i x := by
      by_contra! h
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h (t0 x).le)) pos
    change 0 < max (R - β * gaugeLeafDistance x i.val) 0 at num
    by_contra! h
    have e : max (R - β * gaugeLeafDistance x i.val) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr h.le)
    rw [e] at num
    exact (lt_irrefl _ num)

/-- Fix the reference charts before propagating either parent law.
The chart masses, computed from the actual remainders, determine a
matching gain for every pair of starting leaves and every depth. -/
theorem gauge_leaf_chart_gain {β R : ℝ} (hβ : 0 ≤ β) (R0 : 0 < R) :
    ∃ (S : Finset (GaugeLeaf a n)) (chart : (↑S : Type) → GaugeLeaf a n → ℝ),
      (∀ i, Continuous (chart i)) ∧
      (∀ i x, 0 ≤ chart i x) ∧ (∀ x, ∑ i, chart i x = 1) ∧
      ∀ j (x y : GaugeLeaf a n),
        let μ := gaugeLeafHaar a n
        let k := gaugeLeafHeat (a := a) (n := n) β
        let h := gaugeLeafGround (a := a) (n := n) hβ
        let L := kpow μ k j
        let r := rowRemainder μ L h x y
        let s := rowRemainder μ L h y x
        Real.exp (-2*R) * (∑ i, min (chartWeight μ chart r i) (chartWeight μ chart s i)) ≤
          rowCommon μ (kpow μ k (j+1)) h (x,y) - rowCommon μ L h (x,y) := by
  obtain ⟨S,chart,cc,c0,sums,near⟩ := gauge_leaf_reference_charts (a := a) (n := n) (β := β) R0
  have cb (i : (↑S : Type)) : BM (chart i) := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image (cc i).abs).bddAbove
    exact ⟨(cc i).measurable,C,fun x => hC ⟨x,Set.mem_univ _,rfl⟩⟩
  refine ⟨S,chart,cc,c0,sums,?_⟩
  intro j x y
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have h := G.block_gain_of_reference_charts B chart (fun i => i.val)
    (fun _ => Real.exp (-2*R)) cb c0 sums (fun _ => (Real.exp_pos _).le)
    (fun i x z ht => gauge_leaf_reference_child_minorization hβ x i.val z (near i x ht)) j x y
  simpa only [Finset.mul_sum] using h


/-- The geometric chart discrepancy at the actual re-cut pays a common
child of the two original residual laws. The old matched density
cancels from the signed chart reads. -/
theorem gauge_leaf_delayed_chart_gain {β R : ℝ} (hβ : 0 ≤ β) (R0 : 0 < R) :
    ∃ (S : Finset (GaugeLeaf a n)) (chart : (↑S : Type) → GaugeLeaf a n → ℝ),
      (∀ i, Continuous (chart i)) ∧
      (∀ i x, 0 ≤ chart i x) ∧ (∀ x, ∑ i, chart i x = 1) ∧
      ∀ j m (x y : GaugeLeaf a n),
        let μ := gaugeLeafHaar a n
        let k := gaugeLeafHeat (a := a) (n := n) β
        let h := gaugeLeafGround (a := a) (n := n) hβ
        let L := kpow μ k j
        let K := kpow μ k (m+(j+1))
        let Δ := fun z => rowDensity μ K h x z - rowDensity μ K h y z
        Real.exp (-2*R) * ((1-rowCommon μ L h (x,y)) - (∑ i, |chartWeight μ chart Δ i|)/2) ≤
          rowCommon μ (kpow μ k ((m+1)+(j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  obtain ⟨S,chart,cc,c0,sums,near⟩ := gauge_leaf_reference_charts (a := a) (n := n) (β := β) R0
  have cb (i : (↑S : Type)) : BM (chart i) := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image (cc i).abs).bddAbove
    exact ⟨(cc i).measurable,C,fun x => hC ⟨x,Set.mem_univ _,rfl⟩⟩
  refine ⟨S,chart,cc,c0,sums,?_⟩
  intro j m x y
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have B := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have h := G.block_gain_of_recut_reference_charts B chart (fun i => i.val)
    (fun _ => Real.exp (-2*R)) cb c0 sums (fun _ => (Real.exp_pos _).le)
    (fun i x z ht => gauge_leaf_reference_child_minorization hβ x i.val z (near i x ht)) j m x y
  have defect := G.recut_chart_overlap_eq_discrepancy B chart cb sums j m x y
  dsimp only at h defect ⊢
  rw [← Finset.mul_sum,defect] at h
  exact h


/-- The Wilson counterpart of matching a descendant for each local
type. Allocate the original residual rows to source types, locate
the matching part of each pair at its own re-cut, then charge all
the matches at the common block endpoint. -/
theorem gauge_leaf_block_gain_of_typed_returns {β R : ℝ} (hβ : 0 ≤ β)
    {I : Type*} [Fintype I]
    (chart : I → GaugeLeaf a n → ℝ) (cb : ∀ i, BM (chart i))
    (c0 : ∀ i z, 0 ≤ chart i z) (sums : ∀ z, ∑ i, chart i z = 1)
    (accept : I → GaugeLeaf a n → ℝ) (ab : ∀ i, BM (accept i))
    (a0 : ∀ i z, 0 ≤ accept i z) (a1 : ∀ i z, accept i z ≤ 1)
    (ref : I → GaugeLeaf a n)
    (near : ∀ i z, 0 < accept i z → β * gaugeLeafDistance z (ref i) ≤ R)
    (j : ℕ) (x y : GaugeLeaf a n) (depth : I → ℕ) (K : ℕ) (depth_le : ∀ i, depth i ≤ K) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    let left := fun i => advanceWilsonDensity μ k h (fun z => chart i z*r z) (depth i)
    let right := fun i => advanceWilsonDensity μ k h (fun z => chart i z*s z) (depth i)
    Real.exp (-2*R) * ∑ i, min (chartWeight μ accept (left i) i) (chartWeight μ accept (right i) i) ≤
      rowCommon μ (kpow μ k ((K+1)+(j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro μ k h L r s left right
  let X := GaugeLeaf a n
  let leftBranch (i : I) (z : X) := chart i z*r z
  let rightBranch (i : I) (z : X) := chart i z*s z
  let α := Real.exp (-2*R)
  have α0 : 0 ≤ α := (Real.exp_pos _).le
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have hk := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have ha (i : I) : BM (leftBranch i) := (cb i).mul (hk.block_residual_bm G.weight x y j)
  have hb (i : I) : BM (rightBranch i) := (cb i).mul (hk.block_residual_bm G.weight y x j)
  have col (z : X) : BM (fun x => rowDensity μ k h x z) := Replica.bm_comp
    (G.row_joint_bm hk) (measurable_id.prodMk measurable_const)
  have step (i : I) {f : X → ℝ} (hf : BM f) (f0 : ∀ z, 0 ≤ f z) (z : X) :
      α * chartWeight μ accept (advanceWilsonDensity μ k h f (depth i)) i *
          rowDensity μ k h (ref i) z ≤
        advanceWilsonDensity μ k h f (depth i+1) z := by
    let A := advanceWilsonDensity μ k h f (depth i)
    have Ab := hk.advanceWilsonDensity_bm G hf (depth i)
    have A0 (v : X) : 0 ≤ A v := integral_nonneg fun u => mul_nonneg (f0 u)
      ((hk.kpow_bounds (μ := μ) (depth i)).rowDensity_nonneg (G.kpow_ground hk (depth i)).weight u v)
    have t := integral_mono (μ := μ) (((ab i).mul Ab).int.const_mul (α * rowDensity μ k h (ref i) z))
      ((Ab.mul (col z)).int) (fun v => by
        change (α*rowDensity μ k h (ref i) z)*(accept i v*A v) ≤ A v*rowDensity μ k h v z
        by_cases zero : accept i v = 0
        · simpa only [zero,zero_mul,mul_zero] using mul_nonneg (A0 v)
            (hk.rowDensity_nonneg (μ := μ) G.weight v z)
        · have pos : 0 < accept i v := lt_of_le_of_ne (a0 i v) (Ne.symm zero)
          have h := gauge_leaf_reference_child_minorization hβ v (ref i) z (near i v pos)
          have m := mul_le_mul_of_nonneg_right (a1 i v)
            (mul_nonneg (A0 v) (hk.rowDensity_nonneg (μ := μ) G.weight v z))
          nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (a0 i v) (A0 v)),m])
    rw [integral_const_mul] at t
    change (α*rowDensity μ k h (ref i) z)*chartWeight μ accept A i ≤ _ at t
    change _ ≤ advanceWilsonDensity μ k h A 0 z at t
    rw [G.advance_recut_then_child hk hf] at t
    linarith only [t]
  have one (i : I) :
      α * min (chartWeight μ accept (left i) i) (chartWeight μ accept (right i) i) ≤
        ∫ z, min (advanceWilsonDensity μ k h (leftBranch i) (depth i+1) z)
          (advanceWilsonDensity μ k h (rightBranch i) (depth i+1) z) ∂μ := by
    let w := α*min (chartWeight μ accept (left i) i) (chartWeight μ accept (right i) i)
    have t := integral_mono (μ := μ) (((hk.rowDensity_bm G.bm (ref i)).int (μ := μ)).const_mul w)
      ((hk.advanceWilsonDensity_bm G (ha i) (depth i+1)).int.inf
        (hk.advanceWilsonDensity_bm G (hb i) (depth i+1)).int) (fun z => by
        refine le_min ?_ ?_
        · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) α0)
            (hk.rowDensity_nonneg (μ := μ) G.weight _ _)) ?_
          exact step i (ha i) (fun _ => mul_nonneg (c0 i _) (sub_nonneg.mpr (min_le_left _ _))) z
        · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) α0)
            (hk.rowDensity_nonneg (μ := μ) G.weight _ _)) ?_
          exact step i (hb i) (fun _ => mul_nonneg (c0 i _) (sub_nonneg.mpr (min_le_left _ _))) z)
    rw [integral_const_mul,hk.rowDensity_one G.weight,mul_one] at t
    exact t
  have result := G.block_gain_of_owned_matches_at_depths hk leftBranch rightBranch ha hb j x y
    (fun i => depth i+1) (K+1) (fun i => Nat.succ_le_succ (depth_le i))
    (fun z => by simp only [leftBranch,← Finset.sum_mul,sums,one_mul]; exact le_rfl)
    (fun z => by simp only [rightBranch,← Finset.sum_mul,sums,one_mul]; exact le_rfl)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => one i).trans result

/-- A frame supplied by return alignment only needs to be paid on
its actual disagreement collar. The rest of the slab does not enter
the child minorization. -/
theorem gauge_leaf_child_from_aligned_collar {β ε : ℝ} (hβ : 0 ≤ β)
    (x ref : Leaf SUtwo a n) (s : Thread SUtwo a n) (C : Finset (Tile a n))
    (off : ∀ e ∉ C, repaint a x s e = ref e)
    (near : ∀ e ∈ C, ‖(lift (repaint a x s e) : ℍ[ℝ]) - (lift (ref e) : ℍ[ℝ])‖ ≤ ε)
    (z : GaugeLeaf a n) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    Real.exp (-2 * (β * ((C.card : ℝ) * ε))) * rowDensity μ k h (gaugeLeaf ref) z ≤
      rowDensity μ k h (gaugeLeaf x) z := by
  classical
  have d := orbit_source_discrepancy_le ref x s
  have local_bound : sourceDiscrepancy ref (repaint a x s) ≤ (C.card : ℝ) * ε := by
    unfold sourceDiscrepancy
    rw [← Finset.sum_subset (Finset.subset_univ C) (fun e _ he => by simp [off e he])]
    calc
      _ ≤ ∑ _ ∈ C, ε := Finset.sum_le_sum fun e he => by
        rw [norm_sub_rev]
        exact near e he
      _ = _ := by simp
  have dist : gaugeLeafDistance (gaugeLeaf x) (gaugeLeaf ref) ≤ (C.card : ℝ) * ε := by
    rw [gauge_leaf_distance_lift,orbit_source_discrepancy_symm]
    exact d.trans local_bound
  exact gauge_leaf_reference_child_minorization hβ _ _ z (mul_le_mul_of_nonneg_left dist hβ)

private theorem gauge_leaf_eq_of_lattice_gauge {U V : Config SUtwo n}
    (s : Site n → SUtwo.El) (same : Lattice.gauge s U = V) (z : Per n) :
    gaugeLeaf ((leaves a U z).1) = gaugeLeaf ((leaves a V z).1) := by
  have hleaf : repaint a (leaves a U z).1 (fun x => s (plane a z x)) = (leaves a V z).1 := by
    funext e
    rw [← same]
    change s (plane a z e.1) * U (plane a z e.1,e.2.val) *
      (s (plane a z (forward a e.1 e.2)))⁻¹ =
      s (plane a z e.1) * U (plane a z e.1,e.2.val) *
        (s (plane a z e.1 + Lattice.step e.2.val))⁻¹
    rw [Slice.shift]
  have hq : gaugeLeaf ((leaves a V z).1) = gaugeLeaf ((leaves a U z).1) :=
    Quotient.sound (show (gaugeLeafSetoid a n).r ((leaves a V z).1) ((leaves a U z).1)
      from ⟨_,hleaf⟩)
  exact hq.symm

/-- Exact extension of the anchored return family forces the same
physical child law on every time slice of the candidate field. -/
theorem gauge_leaf_eq_of_anchored_returns
    (U : Config SUtwo n) (b : Site n) :
    ∃ J : Finset (Edge (Site n)), J.card ≤ 2 ∧ ∀ V : Config SUtwo n,
      (∀ e, SUtwo.price (travel U b (SU2.basedLinkWalk b e)) =
        SUtwo.price (travel V b (SU2.basedLinkWalk b e))) →
      (∀ i ∈ J, ∀ e,
        SUtwo.price (travel U b (SU2.basedLinkWalk b i ++ SU2.basedLinkWalk b e)) =
          SUtwo.price (travel V b (SU2.basedLinkWalk b i ++ SU2.basedLinkWalk b e))) →
      (∀ i ∈ J, ∀ j ∈ J, ∀ e,
        SUtwo.price (travel U b (SU2.basedLinkWalk b i ++ SU2.basedLinkWalk b j ++ SU2.basedLinkWalk b e)) =
          SUtwo.price (travel V b (SU2.basedLinkWalk b i ++ SU2.basedLinkWalk b j ++ SU2.basedLinkWalk b e))) →
      ∀ z : Per n, gaugeLeaf ((leaves a U z).1) = gaugeLeaf ((leaves a V z).1) := by
  obtain ⟨J,hJ,extend⟩ := SU2.gauge_select_based_return_anchors U b
  refine ⟨J,hJ,fun V hs hp ht z => ?_⟩
  obtain ⟨s,same⟩ := extend V hs hp ht
  exact gauge_leaf_eq_of_lattice_gauge s same z

/-- Once the actual based plaquette relations and winding transports
agree, their extension to a new return forces the same physical
child law on each time slice. -/
theorem gauge_leaf_eq_of_transported_return_relations (U V : Config SUtwo n)
    (b : Site n) (g : SUtwo.El)
    (squares : ∀ pref i j, g * travel U b (transportedReturnSquare pref i j) * g⁻¹ =
      travel V b (transportedReturnSquare pref i j))
    (winding : ∀ i : Axis, g * travel U b (List.replicate n.val (posDir i)) * g⁻¹ =
      travel V b (List.replicate n.val (posDir i))) (z : Per n) :
    gaugeLeaf ((leaves a U z).1) = gaugeLeaf ((leaves a V z).1) := by
  obtain ⟨s,hs⟩ := gauge_of_aligned_transported_squares_and_windings U V b g squares winding
  exact gauge_leaf_eq_of_lattice_gauge s hs z

/-- Quantitative extension at the common physical base pays only
the plaquette exchanges and winding charges selected by the lattice
return paths. Their sum on the initial slice supplies an actual
common child minorization. -/
theorem gauge_leaf_child_from_return_extension (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      ∀ (U V : Config SUtwo n) (t : Per n) (z : GaugeLeaf a n) {β : ℝ} (hβ : 0 ≤ β),
      let μ := gaugeLeafHaar a n
      let k := gaugeLeafHeat (a := a) (n := n) β
      let h := gaugeLeafGround (a := a) (n := n) hβ
      let D := ∑ e : Tile a n, returnLinkBudget b cells U V (plane a t e.1,e.2.val)
      Real.exp (-2*(β*D)) * rowDensity μ k h (gaugeLeaf ((leaves a V t).1)) z ≤
        rowDensity μ k h (gaugeLeaf ((leaves a U t).1)) z := by
  obtain ⟨cells,extend⟩ := gauge_extension_budget b
  refine ⟨cells,fun U V t z β hβ => ?_⟩
  obtain ⟨s,hs⟩ := extend U V
  let x := (leaves a U t).1
  let y := (leaves a V t).1
  let frame : Thread SUtwo a n := fun v => s (plane a t v)
  let D := ∑ e : Tile a n, returnLinkBudget b cells U V (plane a t e.1,e.2.val)
  have bound : sourceDiscrepancy y (repaint a x frame) ≤ D := by
    unfold sourceDiscrepancy D
    apply Finset.sum_le_sum
    intro e _
    have r : repaint a x frame e = Lattice.gauge s U (plane a t e.1,e.2.val) := by
      unfold frame x repaint leaves Lattice.gauge
      change s (plane a t e.1) * U (plane a t e.1,e.2.val) *
        (s (plane a t (forward a e.1 e.2)))⁻¹ =
        s (plane a t e.1) * U (plane a t e.1,e.2.val) *
        (s (plane a t e.1 + Lattice.step e.2.val))⁻¹
      rw [Slice.shift]
    rw [norm_sub_rev,r]
    exact hs (plane a t e.1,e.2.val)
  have close : gaugeLeafDistance (gaugeLeaf x) (gaugeLeaf y) ≤ D := by
    rw [gauge_leaf_distance_lift,orbit_source_discrepancy_symm]
    exact (orbit_source_discrepancy_le y x frame).trans bound
  exact gauge_leaf_reference_child_minorization hβ _ _ z (mul_le_mul_of_nonneg_left close hβ)

/-- A re-cut that retains mass t from each original residual law
cannot bring the two resulting parent branches into the same thermal
chart without paying t times the native chart matching fraction.
Both branches may be distributions of parents. -/
theorem gauge_leaf_recut_chart_gain {β R t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (j : ℕ) (x y ref : GaugeLeaf a n) (f g : GaugeLeaf a n → ℝ)
    (hf : BM f) (hg : BM g)
    (f0 : ∀ p, 0 ≤ f p) (g0 : ∀ p, 0 ≤ g p)
    (fnorm : ∫ p, f p ∂gaugeLeafHaar a n = 1) (gnorm : ∫ p, g p ∂gaugeLeafHaar a n = 1)
    (nearF : ∀ p, 0 < f p → β * gaugeLeafDistance p ref ≤ R)
    (nearG : ∀ p, 0 < g p → β * gaugeLeafDistance p ref ≤ R) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let L := kpow μ k j
    (∀ p, t * f p ≤ rowRemainder μ L h x y p) →
    (∀ p, t * g p ≤ rowRemainder μ L h y x p) →
    t * Real.exp (-2*R) ≤ rowCommon μ (kpow μ k (j+1)) h (x,y) - rowCommon μ L h (x,y) := by
  intro μ k h L left right
  let T := rowDensity μ k h
  let α := Real.exp (-2*R)
  have hk := gauge_leaf_heat_bounds (a := a) (n := n) hβ
  have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
  have col (z : GaugeLeaf a n) : BM (T · z) :=
    Replica.bm_comp (G.row_joint_bm hk) (measurable_id.prodMk measurable_const)
  have advance (u : GaugeLeaf a n → ℝ) (hu : BM u) (u0 : ∀ p, 0 ≤ u p)
      (mass : (∫ p, u p ∂μ) = 1)
      (near : ∀ p, 0 < u p → β * gaugeLeafDistance p ref ≤ R) (z : GaugeLeaf a n) :
      α * T ref z ≤ advanceWilsonDensity μ k h u 0 z := by
    have H := integral_mono (μ := μ) (hu.int.mul_const (α*T ref z)) ((hu.mul (col z)).int)
      (fun p => by
        rcases (u0 p).eq_or_lt with eq | pos
        · simp [← eq]
        · exact mul_le_mul_of_nonneg_left
            (gauge_leaf_reference_child_minorization hβ p ref z (near p pos)) (u0 p))
    rw [integral_mul_const, mass, one_mul] at H
    exact H
  have lo (z : GaugeLeaf a n) :
      α * T ref z ≤ min (advanceWilsonDensity μ k h f 0 z) (advanceWilsonDensity μ k h g 0 z) :=
    le_min (advance f hf f0 fnorm nearF z) (advance g hg g0 gnorm nearG z)
  have joint (u : GaugeLeaf a n → ℝ) (hu : BM u) :
      Integrable (fun z => advanceWilsonDensity μ k h u 0 z) μ := by
    have i : Integrable (fun p : GaugeLeaf a n × GaugeLeaf a n => u p.1 * T p.1 p.2) (μ.prod μ) :=
      ((Replica.bm_comp hu measurable_fst).mul (G.row_joint_bm hk)).int
    exact i.integral_prod_right
  have H := integral_mono (μ := μ) ((hk.rowDensity_bm G.bm ref).int.const_mul α)
    ((joint f hf).inf (joint g hg)) lo
  rw [integral_const_mul, hk.rowDensity_one G.weight ref, mul_one] at H
  change α ≤ ∫ z, min (advanceWilsonDensity μ k h f 0 z) (advanceWilsonDensity μ k h g 0 z) ∂μ at H
  have gain := G.block_common_gain_of_recut_branches hk j 0 x y hf hg ht left right
  simp only [Nat.zero_add] at gain
  exact (mul_le_mul_of_nonneg_left H ht).trans gain


private def returnSliceConfig (X : Leaf SUtwo a n) : Config SUtwo n :=
  chain a (fun _ => (X,1))

private theorem return_slice_config_continuous :
    Continuous (returnSliceConfig (a := a) (n := n)) := by
  apply continuous_pi
  intro e
  by_cases h : e.2 = a
  · simpa only [returnSliceConfig,chain,dif_pos h,Pi.one_apply] using
      (continuous_const (X := Leaf SUtwo a n) (y := (1 : SUtwo.El)))
  · simpa only [returnSliceConfig,chain,dif_neg h] using
      (continuous_apply (drop a e.1,(⟨e.2,h⟩ : Flat a)) :
        Continuous (fun X : Leaf SUtwo a n => X (drop a e.1,⟨e.2,h⟩)))

/-- Read the near alignment from the two ordered Wilson transports
starting at the same lattice base. -/
def returnSliceFrame (b : Site n) (P : WilsonSlicePair a n) : Thread SUtwo a n :=
  fun x => orderedReturnFrame b (returnSliceConfig P.1) (returnSliceConfig P.2) (plane a 0 x)

/-- The spatial links actually read by the ordered return frame at a
row vertex. Time links in the constant slice lift always equal one. -/
def returnSliceFrameLinks (b : Site n) (x : Row a n) : Finset (Tile a n) :=
  ((orderedReturnLinks b (plane a 0 x)).filterMap (fun e =>
    if h : e.2 = a then none else some (drop a e.1,(⟨e.2,h⟩ : Flat a)))).toFinset

theorem return_slice_frame_congr_links (b : Site n) (x : Row a n)
    (P Q : WilsonSlicePair a n)
    (same : ∀ e ∈ returnSliceFrameLinks b x, P.1 e = Q.1 e ∧ P.2 e = Q.2 e) :
    returnSliceFrame b P x = returnSliceFrame b Q x := by
  classical
  have mem (e : Edge (Site n)) (he : e ∈ orderedReturnLinks b (plane a 0 x)) (h : e.2 ≠ a) :
      (drop a e.1,(⟨e.2,h⟩ : Flat a)) ∈ returnSliceFrameLinks b x := by
    unfold returnSliceFrameLinks
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨e,he,dif_neg h⟩
  unfold returnSliceFrame
  apply ordered_return_frame_congr_links
  · intro e he
    by_cases h : e.2 = a
    · simp [returnSliceConfig,chain,h]
    · simpa only [returnSliceConfig,chain,dif_neg h] using (same _ (mem e he h)).1
  · intro e he
    by_cases h : e.2 = a
    · simp [returnSliceConfig,chain,h]
    · simpa only [returnSliceConfig,chain,dif_neg h] using (same _ (mem e he h)).2

theorem return_slice_frame_continuous (b : Site n) :
    Continuous (returnSliceFrame (a := a) b) := by
  let P := WilsonSlicePair a n
  let Q := Config SUtwo n × Config SUtwo n
  let pair (p : P) : Q := (returnSliceConfig p.1,returnSliceConfig p.2)
  have c₁ : Continuous (fun p : P => returnSliceConfig p.1) :=
    return_slice_config_continuous.comp continuous_fst
  have c₂ : Continuous (fun p : P => returnSliceConfig p.2) :=
    return_slice_config_continuous.comp continuous_snd
  have pc : Continuous pair := c₁.prodMk c₂
  let F := fun q : Q => orderedReturnFrame b q.1 q.2
  have fc : Continuous F := ordered_return_frame_continuous b
  have frames : Continuous (F ∘ pair) := fc.comp pc
  apply continuous_pi
  intro x
  change Continuous (fun p : P => (F ∘ pair) p (plane a 0 x))
  exact (continuous_apply (plane a 0 x)).comp frames

private theorem return_slice_frame_link (b : Site n) (P Q : WilsonSlicePair a n) (e : Tile a n) :
    repaint a Q.1 (returnSliceFrame b P) e =
      Lattice.gauge (orderedReturnFrame b (returnSliceConfig P.1) (returnSliceConfig P.2))
        (returnSliceConfig Q.1) (plane a 0 e.1,e.2.val) := by
  unfold repaint returnSliceFrame Lattice.gauge
  dsimp only
  rw [Slice.shift]
  simp [returnSliceConfig]

/-- The two actual square receipts and the discrepancy between their
based transports, counted at both endpoints of each spatial edge. -/
def returnSliceReceiptCost (b : Site n)
    (cells : Edge (Site n) → List (List Axis × Axis × Axis)) (P Q : WilsonSlicePair a n) : ℝ :=
  let u := returnSliceFrame b P
  let v := returnSliceFrame b Q
  let eAt (e : Tile a n) : Edge (Site n) := (plane a 0 e.1,e.2.val)
  let cost (R : WilsonSlicePair a n) := fun e : Tile a n =>
    returnLinkBudget b cells (returnSliceConfig R.1) (returnSliceConfig R.2) (eAt e)
  ∑ e : Tile a n, (cost P e + cost Q e +
    ‖(lift (u e.1) : ℍ[ℝ]) - lift (v e.1)‖ +
    ‖(lift (u (forward a e.1 e.2)) : ℍ[ℝ]) - lift (v (forward a e.1 e.2))‖)


theorem return_slice_receipt_cost_continuous (b : Site n)
    (cells : Edge (Site n) → List (List Axis × Axis × Axis)) :
    Continuous (fun p : WilsonSlicePair a n × WilsonSlicePair a n =>
      returnSliceReceiptCost b cells p.1 p.2) := by
  let Y := WilsonSlicePair a n × WilsonSlicePair a n
  have cell (e : Tile a n) (f : Y → WilsonSlicePair a n) (fc : Continuous f) :
      Continuous (fun p => returnLinkBudget b cells (returnSliceConfig (f p).1)
        (returnSliceConfig (f p).2) (plane a 0 e.1,e.2.val)) := by
    let pair := fun p => (returnSliceConfig (f p).1,returnSliceConfig (f p).2)
    have pc : Continuous pair :=
      (return_slice_config_continuous.comp fc.fst).prodMk
        (return_slice_config_continuous.comp fc.snd)
    let G := fun p : Config SUtwo n × Config SUtwo n =>
      returnLinkBudget b cells p.1 p.2 (plane a 0 e.1,e.2.val)
    have gc : Continuous G := return_link_budget_continuous b cells _
    change Continuous (G ∘ pair)
    exact gc.comp pc
  have frame (x : Row a n) : Continuous (fun p : WilsonSlicePair a n =>
      (lift (returnSliceFrame b p x) : ℍ[ℝ])) := by
    let F := fun p : WilsonSlicePair a n => returnSliceFrame b p x
    have f : Continuous F :=
      (continuous_apply x).comp (return_slice_frame_continuous b)
    let L := fun q : SUtwo.El => (lift q : ℍ[ℝ])
    have l : Continuous L := continuous_subtype_val.comp lift_cont
    change Continuous (L ∘ F)
    exact l.comp f
  have sync (x : Row a n) : Continuous (fun p : Y =>
      ‖(lift (returnSliceFrame b p.1 x) : ℍ[ℝ]) - lift (returnSliceFrame b p.2 x)‖) :=
    (((frame x).comp continuous_fst).sub ((frame x).comp continuous_snd)).norm
  unfold returnSliceReceiptCost
  exact continuous_finsetSum _ fun e _ =>
    ((((cell e _ continuous_fst).add (cell e _ continuous_snd)).add (sync e.1)).add
      (sync (forward a e.1 e.2)))


/-- A lifted spatial field uses the actual spatial plaquette at the
held slice. Squares involving the frozen time direction have zero
price in the lift. -/
private theorem lifted_slice_square_price_le (W : Config SUtwo n) (τ : Per n)
    (x : Site n) (i j : Axis) :
    SUtwo.price (travel (returnSliceConfig ((leaves a W τ).1)) x (square i j)) ≤
      SUtwo.price (travel W (plane a τ (drop a x)) (square i j)) := by
  let X := (leaves a W τ).1
  let V := returnSliceConfig X
  let u := drop a x
  let z := x a
  have v (l : Flat a) (t : Per n) (y : Row a n) :
      V (plane a t y,l.val) = W (plane a τ y,l.val) := by
    change chain a (fun _ => (X,1)) (plane a t y,l.val) = _
    rw [chain_space]
    rfl
  have time (t : Per n) (y : Row a n) : V (plane a t y,a) = 1 := by
    change chain a (fun _ => (X,1)) (plane a t y,a) = _
    rw [chain_time]
    rfl
  have b (k : Site n) (l h : Axis) : 0 ≤ SUtwo.price (travel W k (square l h)) := by
    have s := sq_nonneg (SUtwo.chord (travel W k (square l h)))
    rw [SUtwo.chord_price] at s
    linarith
  have xeq : x = plane a z u := (plane_from a x).symm
  change SUtwo.price (travel V x (square i j)) ≤ SUtwo.price (travel W (plane a τ u) (square i j))
  conv_lhs => rw [xeq,square_val]
  rcases eq_or_ne i a with hi | hi <;> rcases eq_or_ne j a with hj | hj
  · subst i j
    have e : V (plane a z u,a) * V (plane a z u+step a,a) *
        (V (plane a z u+step a,a))⁻¹ * (V (plane a z u,a))⁻¹ = 1 := by group
    rw [e,SUtwo.price_one]
    exact b _ _ _
  · subst i
    let l : Flat a := ⟨j,hj⟩
    change SUtwo.price (V (plane a z u,a) * V (plane a z u+step a,l.val) *
      (V (plane a z u+step l.val,a))⁻¹ * (V (plane a z u,l.val))⁻¹) ≤ _
    rw [lift_time,Slice.shift,time,time,v,v,one_mul,inv_one,mul_one,mul_inv_cancel,SUtwo.price_one]
    exact b _ _ _
  · subst j
    let l : Flat a := ⟨i,hi⟩
    change SUtwo.price (V (plane a z u,l.val) * V (plane a z u+step l.val,a) *
      (V (plane a z u+step a,l.val))⁻¹ * (V (plane a z u,a))⁻¹) ≤ _
    rw [lift_time,Slice.shift,time,time,v,v,mul_one,inv_one,mul_one,mul_inv_cancel,SUtwo.price_one]
    exact b _ _ _
  · let l : Flat a := ⟨i,hi⟩
    let h : Flat a := ⟨j,hj⟩
    change SUtwo.price (V (plane a z u,l.val) * V (plane a z u+step l.val,h.val) *
      (V (plane a z u+step h.val,l.val))⁻¹ * (V (plane a z u,h.val))⁻¹) ≤
      SUtwo.price (travel W (plane a τ u) (square l.val h.val))
    rw [square_val,Slice.shift,Slice.shift,Slice.shift,Slice.shift,v,v,v,v]

/-- The link receipt at the held slice includes the primitive winding
term when the ordered path crosses the periodic seam. -/
theorem return_slice_link_receipts (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ (P : WilsonSlicePair a n) (e : Tile a n),
      ‖(lift (repaint a P.1 (returnSliceFrame b P) e) : ℍ[ℝ]) - lift (P.2 e)‖ ≤
        returnLinkBudget b cells (chain a fun _ => (P.1,1))
          (chain a fun _ => (P.2,1)) (plane a 0 e.1,e.2.val) := by
  obtain ⟨cells,count,pay⟩ := gauge_extension_ordered_frame_budget b
  refine ⟨cells,count,fun P e => ?_⟩
  have receipt := pay (returnSliceConfig P.1) (returnSliceConfig P.2) (plane a 0 e.1,e.2.val)
  rw [← return_slice_frame_link b P P e] at receipt
  have eq : returnSliceConfig P.2 (plane a 0 e.1,e.2.val) = P.2 e :=
    chain_space a _ 0 e.1 e.2
  rwa [eq] at receipt

/-- The selected frame at a held slice has a squared disagreement
budget paid by actual Wilson plaquettes in that slice. The receipt
indices are fixed by the ordered return geometry. -/
theorem return_slice_canonical_thermal_receipts (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ (U V : Config SUtwo n) (τ : Per n) (e : Tile a n),
      let P := ((leaves a U τ).1,(leaves a V τ).1)
      let edge : Edge (Site n) := (plane a 0 e.1,e.2.val)
      let F := cells edge
      ((edge.1 edge.2-b edge.2).val + 1 < n.val) →
      ‖(lift (repaint a P.1 (returnSliceFrame b P) e) : ℍ[ℝ]) - lift (P.2 e)‖^2 ≤
        4 * (F.length : ℝ) * ∑ k : Fin F.length,
          let cell := F[k]
          let x := plane a τ (drop a (stop b (positiveWalk cell.1)))
          SUtwo.price (travel U x (square cell.2.1 cell.2.2)) +
          SUtwo.price (travel V x (square cell.2.1 cell.2.2)) := by
  obtain ⟨cells, count, h⟩ := gauge_extension_ordered_thermal_plaquette_budget b
  refine ⟨cells,count,fun U V τ e => ?_⟩
  intro P edge F wrap
  have estimate := h (returnSliceConfig P.1) (returnSliceConfig P.2) edge wrap
  have eq₁ : repaint a P.1 (returnSliceFrame b P) e =
      Lattice.gauge (orderedReturnFrame b (returnSliceConfig P.1) (returnSliceConfig P.2))
        (returnSliceConfig P.1) edge := return_slice_frame_link b P P e
  have eq₂ : returnSliceConfig P.2 edge = P.2 e := by
    unfold edge returnSliceConfig
    rw [chain_space]
  rw [eq₁,← eq₂]
  refine estimate.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
    (by positivity : 0 ≤ (4:ℝ)*(F.length:ℝ)))
  let cell := F[k]
  let x := stop b (positiveWalk cell.1)
  exact add_le_add (lifted_slice_square_price_le (a := a) U τ x cell.2.1 cell.2.2)
    (lifted_slice_square_price_le (a := a) V τ x cell.2.1 cell.2.2)

/-- One and the same frame is used on both outer cuts. The two
receipts account for the links inherited from their own returns.
The last two summands compare those returns at the two vertices. -/
theorem return_slice_two_cut_receipts (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      ∀ (P Q : WilsonSlicePair a n),
      let u := returnSliceFrame b P
      sourceDiscrepancy (repaint a P.1 u) P.2 + sourceDiscrepancy (repaint a Q.1 u) Q.2 ≤
        returnSliceReceiptCost b cells P Q := by
  obtain ⟨cells, count, far⟩ := ordered_return_synchronizes_cut b
  refine ⟨cells,fun P Q => ?_⟩
  intro u
  let v := returnSliceFrame b Q
  let eAt (e : Tile a n) : Edge (Site n) := (plane a 0 e.1,e.2.val)
  let cost (R : WilsonSlicePair a n) := fun e : Tile a n =>
    returnLinkBudget b cells (returnSliceConfig R.1) (returnSliceConfig R.2) (eAt e)
  change _ ≤ ∑ e : Tile a n, (cost P e + cost Q e +
    ‖(lift (u e.1) : ℍ[ℝ]) - lift (v e.1)‖ +
    ‖(lift (u (forward a e.1 e.2)) : ℍ[ℝ]) - lift (v (forward a e.1 e.2))‖)
  unfold sourceDiscrepancy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  let sync (x : Row a n) := ‖(lift (u x) : ℍ[ℝ]) - lift (v x)‖
  have nb : ‖(lift (repaint a P.1 u e) : ℍ[ℝ]) - lift (P.2 e)‖ ≤ cost P e := by
    have h := far (returnSliceConfig P.1) (returnSliceConfig P.2)
      (returnSliceConfig P.1) (returnSliceConfig P.2) (eAt e)
    simp only [sub_self,norm_zero,add_zero] at h
    rw [return_slice_frame_link b P P e]
    simpa only [cost,eAt,returnSliceConfig,chain_space] using h
  have fb : ‖(lift (repaint a Q.1 u e) : ℍ[ℝ]) - lift (Q.2 e)‖ ≤
      cost Q e + sync e.1 + sync (forward a e.1 e.2) := by
    have h := far (returnSliceConfig P.1) (returnSliceConfig P.2)
      (returnSliceConfig Q.1) (returnSliceConfig Q.2) (eAt e)
    dsimp only [eAt] at h
    rw [Slice.shift] at h
    rw [return_slice_frame_link b P Q e]
    simpa only [cost,sync,u,v,eAt,returnSliceFrame,returnSliceConfig,chain_space,Prod.mk.eta] using h
  exact (add_le_add nb fb).trans_eq (by unfold sync; ring)

set_option maxHeartbeats 900000 in
/-- The raw path price is controlled by the two unchanged outer
boundaries. The interior links enter only through their unit norm. -/
theorem transported_strip_action_outer_bound {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (u : Thread SUtwo a n) (p : WilsonSlicePair a n) (q : Fin N → WilsonSlicePair a n)
    (s t : Fin N) :
    let v := Fin.cons (α := fun _ => WilsonSlicePair a n) p q
    let D := fun X : WilsonSlicePair a n => sourceDiscrepancy (repaint a X.1 u) X.2
    |pinnedTimeStripAction β (pinnedStripRepaintPair u⁻¹ p) (pinnedStripRepaint u⁻¹ q) s t| ≤
      2 * β * (D (v s.castSucc) + D (v t.succ)) := by
  intro v D
  let z := Fin.cons (α := fun _ => WilsonSlicePair a n)
    (pinnedStripRepaintPair u⁻¹ p) (pinnedStripRepaint u⁻¹ q)
  have frame (i : Fin (N+1)) : z i = pinnedStripRepaintPair u⁻¹ (v i) := by
    induction i using Fin.cases <;> rfl
  have ds (i : Fin (N+1)) : sourceDiscrepancy (z i).1 (z i).2 = D (v i) := by
    rw [frame i]
    change sourceDiscrepancy (v i).1 (repaint a (v i).2 u⁻¹) = _
    rw [← source_discrepancy_repaint _ _ u, repaint_split, mul_inv_cancel, repaint_one]
  have chord (A B : SUtwo.El) : ‖(lift A : ℍ[ℝ]) - lift B‖ ≤ 2 := by
    have h := norm_sub_le (lift A : ℍ[ℝ]) (lift B)
    simpa only [lift_norm,one_add_one_eq_two] using h
  have bound (X W Y Z : Leaf SUtwo a n) :
      |stripContact X W Y Z| ≤ 2 * sourceDiscrepancy X W := by
    refine (strip_contact_bound X W Y Z).trans ?_
    unfold sourceDiscrepancy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ =>
      (mul_le_mul_of_nonneg_left (chord (Y e) (Z e)) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have sb := bound (z s.castSucc).1 (z s.castSucc).2 (z s.succ).1 (z s.succ).2
  have tb := bound (z t.succ).1 (z t.succ).2 (z t.castSucc).1 (z t.castSucc).2
  have comm : stripContact (z t.castSucc).1 (z t.castSucc).2 (z t.succ).1 (z t.succ).2 =
      stripContact (z t.succ).1 (z t.succ).2 (z t.castSucc).1 (z t.castSucc).2 := by
    unfold stripContact
    exact Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)
  rw [ds] at sb tb
  unfold pinnedTimeStripAction
  change |β * (stripContact (z s.castSucc).1 (z s.castSucc).2 (z s.succ).1 (z s.succ).2 +
    stripContact (z t.castSucc).1 (z t.castSucc).2 (z t.succ).1 (z t.succ).2)| ≤ _
  rw [comm,abs_mul,abs_of_nonneg hβ]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add sb tb)) hβ).trans_eq ?_
  ring


set_option maxHeartbeats 1500000 in
/-- The near return map supplies the history-dependent exchange frame.
The weighted square and winding receipts, together with their
synchronization charge, fund the exchange on the physical path law. -/
theorem gauge_leaf_exterior_exchange_from_ordered_receipts (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      ∀ {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
      {r : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ}
      {W : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} →
        GaugeLeaf a n × GaugeLeaf a n) → ℝ}
      (rb : BM r) (WB : BM W) (r0 : ∀ q, 0 ≤ r q) (W0 : ∀ x, 0 ≤ W x)
      (sub : ∀ q, r q ≤ wilsonHistoryDensity (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p) q),
      let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
      let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
      let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
        Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
      let v := fun q i => Fin.cons (α := fun _ => WilsonSlicePair a n) p q i
      let pp := Prod.map gaugeLeaf gaugeLeaf p
      let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
      let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) pp
      let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
      let w := W ∘ physicalStripExterior pp s t
      let D := fun q => 2 * β * returnSliceReceiptCost b cells (v q s.castSucc) (v q t.succ)
      let m := ∫ q, w q * g q ∂ν
      ∀ C : ℝ, 0 < m → (∫ q, d q * (w (π q) * D q) ∂μ) ≤ m * C →
        m * Real.exp (-(C + Real.exp (-1))) ≤
          (∫ q, w q * min (r q) (r (S q)) ∂ν) + 2 * ∫ q, w q * (g q - r q) ∂ν := by
  obtain ⟨cells,receipt⟩ := return_slice_two_cut_receipts (a := a) b
  refine ⟨cells,?_⟩
  intro β hβ N p s t hst r W rb WB r0 W0 sub
  intro μ ν π v pp d g S w D m C hm cap
  let near : {i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} := ⟨s.castSucc,by simp⟩
  let U := fun ext : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) =>
    returnSliceFrame b (ext near)
  have Um : Measurable U := (return_slice_frame_continuous b).measurable.comp (measurable_pi_apply near)
  let u := fun q => U (pinnedTimeStripExterior p s t q)
  let A := fun q => pinnedTimeStripAction β (pinnedStripRepaintPair (u q)⁻¹ p)
    (pinnedStripRepaint (u q)⁻¹ q) s t
  have ab (q) : A q ≤ D q := by
    have h := transported_strip_action_outer_bound hβ (u q) p q s t
    have h' := receipt (v q s.castSucc) (v q t.succ)
    have uf : u q = returnSliceFrame b (v q s.castSucc) := rfl
    rw [← uf] at h'
    exact ((le_abs_self (A q)).trans h).trans
      (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*β))
  have wb : BM w := Replica.bm_comp WB (physical_strip_exterior_measurable pp s t)
  have pm := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have pmb : Measurable π := measurable_pi_lambda _ fun j =>
    ((pm.comp measurable_fst).prodMk (pm.comp measurable_snd)).comp (measurable_pi_apply j)
  have db : BM d := by
    have h := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using h
  have Bounded (F : (Fin N → WilsonSlicePair a n) → ℝ) (fc : Continuous F) : BM F := by
    obtain ⟨B,hB⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable,B,fun y => hB ⟨y,Set.mem_univ _,rfl⟩⟩
  have Ac : Continuous A := by
    let Y := Fin N → WilsonSlicePair a n
    let P := fun q : Y => (u q,q)
    let F := fun z : Thread SUtwo a n × Y =>
      pinnedTimeStripAction β (pinnedStripRepaintPair z.1⁻¹ p) (pinnedStripRepaint z.1⁻¹ z.2) s t
    have fC : Continuous F := transported_strip_action_continuous β p s t
    have ic : Continuous (fun q => v q s.castSucc) := by
      generalize s.castSucc = i
      induction i using Fin.cases with
      | zero => exact continuous_const
      | succ j => exact continuous_apply j
    have uc : Continuous u := (return_slice_frame_continuous b).comp ic
    have pC : Continuous P := uc.prodMk continuous_id
    change Continuous (F ∘ P)
    exact fC.comp pC
  have budget : (∫ q, d q * (w (π q) * A q) ∂μ) ≤ m*C := by
    have point (q) : d q * (w (π q) * A q) ≤ d q * (w (π q) * D q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ab q) (W0 _))
        (direct_path_nonneg hβ p q)
    have aI : Integrable (fun q => d q * (w (π q) * A q)) μ :=
      (db.mul ((Replica.bm_comp wb pmb).mul (Bounded A Ac))).int
    have vc (i : Fin (N+1)) : Continuous (fun q => v q i) := by
      induction i using Fin.cases with
      | zero => exact continuous_const
      | succ j => exact continuous_apply j
    let P := fun q => (v q s.castSucc,v q t.succ)
    let F := fun z : WilsonSlicePair a n × WilsonSlicePair a n =>
      returnSliceReceiptCost b cells z.1 z.2
    have pC : Continuous P := (vc s.castSucc).prodMk (vc t.succ)
    have fC : Continuous F := return_slice_receipt_cost_continuous b cells
    have Dc : Continuous D := by
      change Continuous (fun q => 2*β * (F ∘ P) q)
      exact continuous_const.mul (fC.comp pC)
    have DA : Integrable (fun q => d q * (w (π q) * D q)) μ :=
      (db.mul ((Replica.bm_comp wb pmb).mul (Bounded D Dc))).int
    exact (integral_mono aI DA point).trans cap
  exact gauge_leaf_exterior_exchange_from_aligned_cost hβ p hst U Um rb WB r0 W0 sub C hm budget


end
end Foundations.Substitutions.WilsonTick
