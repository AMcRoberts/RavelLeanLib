import Foundations.Substitutions.WilsonTick.TemporalResidual
import Foundations.Substitutions.WilsonTick.UnifiedGap
import Foundations.Substitutions.WilsonTick.BridgeFrontier
import Foundations.Substitutions.WilsonTick.FrontierMatch
import Foundations.Substitutions.WilsonTick.TorusPlaquetteOrder

/-! Common child mass for the physical Wilson transfer. Gauge frames
are averaged before matching. A common child detects variation of
the two row means even when the whole rows are far apart. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

def rowCommon (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ) (p : X × X) : ℝ :=
  ∫ y, min (rowDensity μ k h p.1 y) (rowDensity μ k h p.2 y) ∂μ

/-- The overlap of the two assignments is at most the common one-child
mass. Marginalizing one child before the match removes the extra draw. -/
theorem Bounds.product_match_le_row_common (hk : Bounds k δ) {h : X → ℝ}
    (hh : Weight h) (p : X × X) :
    1 - pairStep μ k h (fun _ => 1) p ≤ rowCommon μ k h p := by
  let a := rowDensity μ k h p.1
  let b := rowDensity μ k h p.2
  let direct := fun q : X × X => a q.1 * b q.2
  let cross := fun q : X × X => a q.2 * b q.1
  let core := fun q : X × X => min (direct q) (cross q)
  have aa := (hk.rowDensity_bm (μ := μ) hh.bm p.1).int (μ := μ)
  have bb := (hk.rowDensity_bm (μ := μ) hh.bm p.2).int (μ := μ)
  have ha : ∫ y, a y ∂μ = 1 := hk.rowDensity_one hh p.1
  have hb : ∫ y, b y ∂μ = 1 := hk.rowDensity_one hh p.2
  have id : Integrable direct (μ.prod μ) := aa.mul_prod bb
  have ic : Integrable cross (μ.prod μ) := by
    simpa only [cross,mul_comm] using bb.mul_prod aa
  have ii : Integrable core (μ.prod μ) := id.inf ic
  have hnorm : ∫ q, direct q ∂(μ.prod μ) = 1 := by
    unfold direct
    rw [integral_prod_mul,ha,hb,mul_one]
  have hstep : pairStep μ k h (fun _ => 1) p = 1 - ∫ q, core q ∂(μ.prod μ) := by
    unfold pairStep unmatchedPair
    simp only [mul_one]
    change (∫ q, direct q - core q ∂(μ.prod μ)) = _
    rw [integral_sub id ii,hnorm]
  rw [hstep,sub_sub_cancel,integral_prod _ ii]
  apply integral_mono (ii.integral_prod_left) (aa.inf bb)
  intro y
  change (∫ z, core (y,z) ∂μ) ≤ min (a y) (b y)
  have avg := Foundations.Spectral.MatchedTransport.mix_child_match
    (fun z => a y * b z) (fun z => b y * a z) (bb.const_mul _) (aa.const_mul _)
  rw [integral_const_mul,integral_const_mul,hb,ha,mul_one,mul_one] at avg
  simpa only [core,direct,cross,mul_comm (a _) (b y)] using avg

/-- One child sampled from the common part controls the difference
between the two parent readouts. Its cost is paid by the two actual
conditional variances. -/
theorem Bounds.row_common_controls_variation (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (p : X × X) :
    rowCommon μ k h p * replicaDifference (ratio μ k h f) p ^ 2 ≤
      replicaLoss μ k h f p.1 + replicaLoss μ k h f p.2 := by
  let a := rowDensity μ k h p.1
  let b := rowDensity μ k h p.2
  let u := ratio μ k h f p.1
  let v := ratio μ k h f p.2
  let c := fun y => min (a y) (b y)
  have ha := hk.rowDensity_bm (μ := μ) hh.bm p.1
  have hb := hk.rowDensity_bm (μ := μ) hh.bm p.2
  have hc : Integrable c μ := ha.int.inf hb.int
  have expand (x : X) (m : ℝ) :
      (∫ y, rowDensity μ k h x y * (f y - m) ^ 2 ∂μ) =
        ratio μ k h (fun y => f y * f y) x - 2*m*ratio μ k h f x + m^2 := by
    have hd := hk.rowDensity_bm (μ := μ) hh.bm x
    have e (y : X) : rowDensity μ k h x y * (f y - m) ^ 2 =
        (rowDensity μ k h x y * (f y * f y) - (2*m) * (rowDensity μ k h x y * f y)) +
          m^2 * rowDensity μ k h x y := by ring
    simp_rw [e]
    rw [integral_add
      (f := fun y => rowDensity μ k h x y * (f y * f y) - (2*m)*(rowDensity μ k h x y*f y))
      (g := fun y => m^2 * rowDensity μ k h x y)
      (((hd.mul (hf.mul hf)).int (μ := μ)).sub ((hd.mul hf).int.const_mul _))
        (hd.int.const_mul _),
      integral_sub (f := fun y => rowDensity μ k h x y * (f y * f y))
        (g := fun y => (2*m)*(rowDensity μ k h x y*f y))
        ((hd.mul (hf.mul hf)).int (μ := μ)) ((hd.mul hf).int.const_mul _),
      integral_const_mul,integral_const_mul,integral_rowDensity_mul,integral_rowDensity_mul,
      hk.rowDensity_one hh,mul_one]
  have va : 2 * (∫ y, a y * (f y-u)^2 ∂μ) = replicaLoss μ k h f p.1 := by
    unfold a u
    rw [expand,hk.replicaLoss_eq hh hf]
    ring
  have vb : 2 * (∫ y, b y * (f y-v)^2 ∂μ) = replicaLoss μ k h f p.2 := by
    unfold b v
    rw [expand,hk.replicaLoss_eq hh hf]
    ring
  have ia : Integrable (fun y => a y * (f y-u)^2) μ := by
    simpa only [pow_two] using (ha.mul ((hf.sub (BM.const u)).mul (hf.sub (BM.const u)))).int
  have ib : Integrable (fun y => b y * (f y-v)^2) μ := by
    simpa only [pow_two] using (hb.mul ((hf.sub (BM.const v)).mul (hf.sub (BM.const v)))).int
  have pt (y : X) : c y * (u-v)^2 ≤ 2*(a y * (f y-u)^2) + 2*(b y * (f y-v)^2) := by
    have c0 : 0 ≤ c y := le_min (hk.rowDensity_nonneg hh _ _) (hk.rowDensity_nonneg hh _ _)
    have split : (u-v)^2 ≤ 2*(f y-u)^2 + 2*(f y-v)^2 := by
      nlinarith only [sq_nonneg (2*f y-u-v)]
    calc
      _ ≤ c y * (2*(f y-u)^2 + 2*(f y-v)^2) := mul_le_mul_of_nonneg_left split c0
      _ ≤ _ := by
        have ca : c y ≤ a y := min_le_left _ _
        have cb : c y ≤ b y := min_le_right _ _
        nlinarith only [mul_le_mul_of_nonneg_right ca (sq_nonneg (f y-u)),
          mul_le_mul_of_nonneg_right cb (sq_nonneg (f y-v))]
  have hi := integral_mono (hc.mul_const ((u-v)^2)) ((ia.const_mul 2).add (ib.const_mul 2)) pt
  simp only [Pi.add_apply] at hi
  rw [integral_add (ia.const_mul 2) (ib.const_mul 2),
    integral_mul_const,integral_const_mul,integral_const_mul,va,vb] at hi
  exact hi


theorem Ground.row_common_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) : BM (rowCommon μ k h) := by
  let A := fun q : (X × X) × X => rowDensity μ k h q.1.1 q.2
  let B := fun q : (X × X) × X => rowDensity μ k h q.1.2 q.2
  have rwBM := ground.row_joint_bm hk
  have aBM : BM A := Replica.bm_comp rwBM ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have bBM : BM B := Replica.bm_comp rwBM ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine ⟨(aBM.1.min bBM.1).stronglyMeasurable.integral_prod_right'.measurable,1,?_⟩
  intro p
  unfold rowCommon
  rw [abs_of_nonneg (integral_nonneg fun y =>
    le_min (hk.rowDensity_nonneg ground.weight _ _) (hk.rowDensity_nonneg ground.weight _ _))]
  exact (integral_mono
    ((hk.rowDensity_bm (μ := μ) ground.bm p.1).int.inf (hk.rowDensity_bm (μ := μ) ground.bm p.2).int)
    ((hk.rowDensity_bm (μ := μ) ground.bm p.1).int)
    (fun y => min_le_left _ _)).trans_eq (hk.rowDensity_one ground.weight p.1)

def rowCommonEnergy (μ : Measure X) (k : X → X → ℝ) (h f : X → ℝ) : ℝ :=
  (∫ p : X × X, pairVacuumWeight h p * rowCommon μ k h p * replicaDifference f p ^ 2
    ∂(μ.prod μ)) / (2 * (∫ x, h x ^ 2 ∂μ)^2)

/-- The common-child energy of the next cut is paid from the physical
vacuum variance lost across this cut. This comparison is averaged
over the original source law. -/
theorem Ground.row_common_energy_le_deficit (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) :
    rowCommonEnergy μ k h (ratio μ k h f) ≤
      2 * (vac μ h (fun x => f x * f x) -
        vac μ h (fun x => ratio μ k h f x ^ 2)) := by
  let m := μ.prod μ
  let Z := ∫ x, h x ^ 2 ∂μ
  let W := pairVacuumWeight h
  let D := replicaLoss μ k h f
  let r := replicaDifference (ratio μ k h f)
  have wBM : BM W := (Replica.bm_comp ground.sq_bm measurable_fst).mul
    (Replica.bm_comp ground.sq_bm measurable_snd)
  have pBM := hk.ratio_bm (μ := μ) ground.weight hf
  have rBM : BM r := (Replica.bm_comp pBM measurable_fst).sub (Replica.bm_comp pBM measurable_snd)
  have dBM : BM D := by
    have first := hk.ratio_bm (μ := μ) ground.weight (hf.mul hf)
    have eq : D = fun x => 2 * (ratio μ k h (fun u => f u*f u) x -
        ratio μ k h f x * ratio μ k h f x) := by
      funext x
      rw [show D x = _ from hk.replicaLoss_eq ground.weight hf x,pow_two]
    rw [eq]
    exact (BM.const 2).mul (first.sub (pBM.mul pBM))
  have p1 : BM (fun p : X × X => D p.1) := Replica.bm_comp dBM measurable_fst
  have p2 : BM (fun p : X × X => D p.2) := Replica.bm_comp dBM measurable_snd
  have P : BM (fun p : X × X => D p.1 + D p.2) := by
    simpa only [zero_sub,sub_neg_eq_add] using p1.sub ((BM.const 0).sub p2)
  have costA : ∫ p : X × X, W p * (D p.1 + D p.2) ∂m =
      2 * Z * (∫ x, h x ^ 2 * D x ∂μ) := by
    have point (p : X × X) : W p * (D p.1 + D p.2) =
        (h p.1 ^ 2 * D p.1) * h p.2 ^ 2 + h p.1 ^ 2 * (h p.2 ^ 2 * D p.2) := by
      unfold W pairVacuumWeight
      ring
    simp_rw [point]
    rw [integral_add ((ground.sq_bm.mul dBM).int.mul_prod ground.sq_bm.int)
        (ground.sq_bm.int.mul_prod (ground.sq_bm.mul dBM).int),
      integral_prod_mul (fun x => h x ^ 2 * D x) (fun x => h x ^ 2),
      integral_prod_mul (fun x => h x ^ 2) (fun x => h x ^ 2 * D x)]
    unfold Z
    ring
  have hi := integral_mono
    (((wBM.mul (ground.row_common_bm hk)).mul (rBM.mul rBM)).int (μ := m))
    ((wBM.mul P).int (μ := m)) (fun p => by
      change W p * rowCommon μ k h p * (r p * r p) ≤ W p * (D p.1 + D p.2)
      rw [← pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk.row_common_controls_variation ground.weight hf p)
        (show 0 ≤ W p by unfold W pairVacuumWeight; positivity))
  have hi' : (∫ p, W p * rowCommon μ k h p * r p^2 ∂m) ≤
      ∫ p, W p * (D p.1 + D p.2) ∂m := by simpa only [pow_two] using hi
  have pos : 0 < Z := ground.sq_int_pos
  have eq : (2*Z*(∫ x, h x^2 * D x ∂μ)) / (2*Z^2) = vac μ h D := by
    unfold vac
    change _ = _ / Z
    field_simp [pos.ne']
  unfold rowCommonEnergy
  change (∫ p, W p * rowCommon μ k h p * r p^2 ∂m) / (2*Z^2) ≤ _
  calc
    _ ≤ (2*Z*(∫ x, h x^2 * D x ∂μ)) / (2*Z^2) :=
      div_le_div_of_nonneg_right (hi'.trans_eq costA) (by positivity)
    _ = _ := eq.trans (ground.vacuum_replica_loss hk symm hf)

/-- A Poincaré bound for the graph of common physical children gives
a one-block contraction. The comparison may use only local pairs
and their true row overlap. -/
theorem Ground.blocked_system_from_row_common_energy (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (cover : ∀ g : X → ℝ, BM g → vac μ h g = 0 →
      κ * vac μ h (fun x => g x * g x) ≤ rowCommonEnergy μ k h g)
    (hf : BM f) (centered : vac μ h f = 0) :
    let P := ratio μ k h
    Foundations.Spectral.UnifiedCarrierGap.BlockedScaleSystem
      (fun j => vac μ h (fun x => ((P^[j]) f x) * ((P^[j]) f x))) 1 1 (2/(2+κ)) := by
  intro P
  have means (j : ℕ) : BM ((P^[j]) f) ∧ vac μ h ((P^[j]) f) = 0 := by
    induction j with
    | zero => exact ⟨hf,centered⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hk.ratio_bm ground.weight ih.1,?_⟩
      unfold vac at ih ⊢
      rw [ground.stationary hk symm ih.1]
      exact ih.2
  have pos : 0 < 2+κ := by linarith
  apply Foundations.Spectral.UnifiedCarrierGap.BlockedScaleSystem.of_one_step
    (fun _ => div_nonneg
      (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) ground.sq_int_pos.le)
    (div_nonneg (by norm_num) pos.le) ((div_le_one pos).mpr (by linarith))
  intro j
  let w := (P^[j]) f
  have bmNext : BM (P w) := hk.ratio_bm ground.weight (means j).1
  have centeredNext : vac μ h (P w) = 0 := by
    have he := (means (j+1)).2
    rw [Function.iterate_succ_apply'] at he
    exact he
  have loss := (cover (P w) bmNext centeredNext).trans
    (ground.row_common_energy_le_deficit hk symm (means j).1)
  simp only [pow_two] at loss
  rw [Function.iterate_succ_apply']
  change vac μ h (fun x => P w x * P w x) ≤ (2/(2+κ)) * vac μ h (fun x => w x * w x)
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  linarith only [loss]

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Foundations.Spectral.MatchedTransport

noncomputable section

variable {n : Side} {a : Axis}

private theorem temporal_frame_row_integrable {β : ℝ} (hβ : 0 ≤ β) (x y : Leaf SUtwo a n) :
    Integrable (fun s => temporalRow β x (repaint a y s)) (threads n SUtwo a) := by
  simp_rw [temporal_frame_weight hβ]
  exact ((weight_integrable a β x y).mul_const _).div_const _

/-- A common child detected in the same gauge frame
remains available after passing to the physical Wilson transfer. -/
theorem physical_row_common_dominates_frame {β : ℝ} (hβ : 0 ≤ β)
    (x w y : Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    (∫ s, min (temporalRow β x (repaint a y s)) (temporalRow β w (repaint a y s))
      ∂threads n SUtwo a) ≤ min (rowDensity μ k h x y) (rowDensity μ k h w y) := by
  dsimp only
  rw [physical_row_gauge_average hβ x y, physical_row_gauge_average hβ w y]
  exact mix_child_match _ _ (temporal_frame_row_integrable hβ x y) (temporal_frame_row_integrable hβ w y)


open scoped Quaternion
open Orient

/-- Compare the sources in any relative gauge. The physical rows are
unchanged by the choice of representative. -/
theorem physical_row_common_ge_orbit {β : ℝ} (hβ : 0 ≤ β) (x w : Leaf SUtwo a n)
    (s : Thread SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    Real.exp (-2 * (β * sourceDiscrepancy x (repaint a w s))) ≤ rowCommon μ k h (x,w) := by
  intro μ k h
  have hh : Ground μ k (lam μ k) h := heat_ground hβ
  have B := slab_bounds (n := n) (a := a) (G := SUtwo) hβ
  let d := Real.exp (-2 * (β * sourceDiscrepancy x (repaint a w s)))
  have point (y : Leaf SUtwo a n) :
      d * rowDensity μ k h x y ≤ min (rowDensity μ k h x y) (rowDensity μ k h w y) := by
    have h := physical_close_match hβ x (repaint a w s) y
    dsimp only at h
    rw [physical_row_source_orbit β w y s] at h
    exact h
  have ha := (B.rowDensity_bm (μ := μ) hh.bm x).int (μ := μ)
  have hb := (B.rowDensity_bm (μ := μ) hh.bm w).int (μ := μ)
  have hbound := integral_mono (ha.const_mul d) (ha.inf hb) point
  rw [integral_const_mul,B.rowDensity_one hh.weight,mul_one] at hbound
  exact hbound

/-- An edge in the slow comparison is charged by the two row
variances at its endpoints. Its local cost depends on the gauge
orbit discrepancy and has no slice volume factor. -/
theorem physical_orbit_edge_variation {β B : ℝ} (hβ : 0 ≤ β)
    (x w : Leaf SUtwo a n) (s : Thread SUtwo a n) (hd : β * sourceDiscrepancy x (repaint a w s) ≤ B)
    {f : Leaf SUtwo a n → ℝ} (hf : BM f) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    (ratio μ k h f x - ratio μ k h f w)^2 ≤
      Real.exp (2*B) * (replicaLoss μ k h f x + replicaLoss μ k h f w) := by
  intro μ k h
  have hh : Ground μ k (lam μ k) h := heat_ground hβ
  have hk := slab_bounds (n := n) (a := a) (G := SUtwo) hβ
  have hl := hk.row_common_controls_variation (μ := μ) hh.weight hf (x,w)
  have common : Real.exp (-2*B) ≤ rowCommon μ k h (x,w) :=
    (Real.exp_le_exp.mpr (by linarith only [hd])).trans (physical_row_common_ge_orbit hβ x w s)
  have step := (mul_le_mul_of_nonneg_right common (sq_nonneg
    (ratio μ k h f x - ratio μ k h f w))).trans hl
  have hstep := mul_le_mul_of_nonneg_left step (Real.exp_pos (2*B)).le
  rw [← mul_assoc,← Real.exp_add,show 2*B + -2*B = 0 by ring,Real.exp_zero,one_mul] at hstep
  exact hstep


open Sphere (σ)
open Bridge
open Foundations.Spectral.MatchedExchange (normalized)

/-- Normalized one-link law in a two-slab bridge with the other
middle links retained. -/
def physicalBridgeLinkRow (β : ℝ) (F : Circle SUtwo a n) (t : Per n) (e : Tile a n)
    (u : SUtwo.El) : ℝ :=
  let K := threadedMiddle β (F t).1 (F (t + 1 + 1)).1 (F t).2 (F (t + 1)).2
  let update := fun v => Function.update (F (t + 1)).1 e v
  K (update u) / ∫ g, K (update g) ∂SUtwo.probHaar

theorem physical_bridge_link_row_sphere (hn : 2 ≤ n.val) (β : ℝ)
    (F : Circle SUtwo a n) (t : Per n) (e : Tile a n) (x : S3) :
    let edge := (plane a (t+1) e.1,e.2.val)
    physicalBridgeLinkRow β F t e (Φ x) =
      (σ Set.univ).toReal * normalized σ (frontierScore β (chain a F) edge) x := by
  intro edge
  have h1 : (1 : Per n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [TorusPlaquetteOrder.val_one hn,ZMod.val_zero] at hv
    omega
  let W := chain a F
  let score := fun u : SUtwo.El =>
    Real.exp (β * ((SUtwo.mat u * stapleSum W edge).trace.re / SUtwo.repDim))
  have eq (z : S3) : score (Φ z) = Real.exp (frontierScore β W edge z) := by
    unfold score frontierScore
    rw [pairing_Φ z (sq W edge) _ (stapleSum_q W edge)]
  have h := bridge_link_wilson_density F t h1 β e (Φ x)
  change physicalBridgeLinkRow β F t e (Φ x) =
    bare β (Function.update W edge (Φ x)) /
      (∫ u, bare β (Function.update W edge u) ∂SUtwo.probHaar) at h
  rw [h]
  simp_rw [bare_update hn, integral_const_mul]
  change Real.exp _ * score (Φ x) / (Real.exp _ * (∫ u, score u ∂SUtwo.probHaar)) = _
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne',haar_integral]
  simp_rw [eq]
  unfold normalized
  rw [div_mul_eq_div_div_swap,div_inv_eq_mul,mul_comm]

theorem physical_bridge_overlap_eq_sphere
    (hn : 2 ≤ n.val) (β : ℝ) (F F' : Circle SUtwo a n) (t : Per n) (e : Tile a n) :
    let edge := (plane a (t+1) e.1,e.2.val)
    (∫ u, min (physicalBridgeLinkRow β F t e u) (physicalBridgeLinkRow β F' t e u)
      ∂SUtwo.probHaar) =
    ∫ x, min (normalized σ (frontierScore β (chain a F) edge) x)
      (normalized σ (frontierScore β (chain a F') edge) x) ∂σ := by
  intro edge
  rw [haar_integral]
  simp_rw [physical_bridge_link_row_sphere hn]
  have pos : 0 < (σ Set.univ).toReal := σ_univ_pos
  simp_rw [← mul_min_of_nonneg _ _ pos.le,integral_const_mul]
  rw [← mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]

/-- A thermal-size change of the actual staple has a common child in
the conditioned Wilson bridge, with no factor depending on torus size.
The comparison is in the normalized Haar law of the middle link. -/
theorem physical_bridge_thermal_overlap
    (hn : 2 ≤ n.val) {β R : ℝ} (hβ : 0 < β)
    (F F' : Circle SUtwo a n) (t : Per n) (e : Tile a n)
    (strong : 1 ≤ β * ‖sq (chain a F) (plane a (t+1) e.1,e.2.val)‖)
    (close : β * ‖sq (chain a F') (plane a (t+1) e.1,e.2.val) -
      sq (chain a F) (plane a (t+1) e.1,e.2.val)‖^2 ≤
      R * ‖sq (chain a F) (plane a (t+1) e.1,e.2.val)‖) :
    1 / (1 + (Radial.K * Real.exp R)^2) ≤
      ∫ u, min (physicalBridgeLinkRow β F t e u) (physicalBridgeLinkRow β F' t e u)
        ∂SUtwo.probHaar := by
  rw [physical_bridge_overlap_eq_sphere hn]
  exact frontier_thermal_scale hβ (chain a F) (chain a F') _ strong close

/-- Two child draws from a common thermal cap have a fixed common
fraction at the next named link of the actual middle-slice bridge. -/
theorem physical_bridge_overlap_from_parent_cap
    (hn : 2 ≤ n.val) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (F : Circle SUtwo a n) (t : Per n) (e f : Tile a n) (c x y : S3)
    (source : θ ≤ ‖sq (chain a F) (plane a (t+1) f.1,f.2.val)‖)
    (target : 2*θ ≤ ‖sq (Function.update (chain a F) (plane a (t+1) f.1,f.2.val)
      (Φ c)) (plane a (t+1) e.1,e.2.val)‖)
    (scale : 1 ≤ β * θ)
    (scale_bound : 72^2 * (16 * Radial.K / θ) ≤ β * θ^2)
    (capX : β * ‖sq (chain a F) (plane a (t+1) f.1,f.2.val)‖ *
      (1 - inner ℝ (x : ℍ[ℝ]) (c : ℍ[ℝ])) ≤ 8 * Radial.K)
    (capY : β * ‖sq (chain a F) (plane a (t+1) f.1,f.2.val)‖ *
      (1 - inner ℝ (y : ℍ[ℝ]) (c : ℍ[ℝ])) ≤ 8 * Radial.K) :
    let edit := fun v : S3 => replaceLeaf F (t+1) (Function.update (F (t+1)).1 f (Φ v))
    1 / (1 + (Radial.K * Real.exp (72^2 * (64 * Radial.K / θ) / θ))^2) ≤
      ∫ u, min (physicalBridgeLinkRow β (edit x) t e u)
        (physicalBridgeLinkRow β (edit y) t e u) ∂SUtwo.probHaar := by
  dsimp only
  rw [physical_bridge_overlap_eq_sphere hn,chain_replace_one,chain_replace_one]
  exact frontier_match_from_parent_cap hβ hθ (chain a F) _ _ c x y
    source target scale scale_bound capX capY

end
end Foundations.Substitutions.WilsonTick
